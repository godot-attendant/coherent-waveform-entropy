"""Rigorous a posteriori bounds for the two word entropies.

Only NumPy's real symmetric eigensolver is heuristic. Its output supplies
dyadic trial vectors and trial eigenvalues. Every subsequent residual check
uses integer matrix arithmetic and real intervals (FLINT / Arb).
See CERTIFICATE.md for the inequalities and symmetry reduction.
"""
import argparse
import json
import os
from fractions import Fraction
from pathlib import Path
import time

for _key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[_key] = "2"

import flint
from flint import arb, fmpz_mat, ctx
import numpy as np

ctx.prec = 192
ctx.threads = 2
PREC = 69
QSCALE = 1 << 60
SCALE = 1 << PREC
LN2 = arb(2).log()
DIGITS = 15


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def outer(x, upper, digits=DIGITS):
    """Outward decimal rounding, including the conversion from a real ball."""
    z = (x.upper() if upper else x.lower()) * (10 ** digits)
    i = int((z.upper().ceil() if upper else z.lower().floor()).unique_fmpz())
    sign = "-" if i < 0 else ""
    a, b = divmod(abs(i), 10**digits)
    return f"{sign}{a}.{b:0{digits}}"


def interval(x):
    return [outer(x, False), outer(x, True)]


def bounds(a, b):
    return [outer(a, False), outer(b, True)]


def dyadic(x):
    # x is a real interval. The integer may be used only if it is certified.
    i = int((x*SCALE + arb(1)/2).floor().unique_fmpz())
    require(abs(x*SCALE - i) < arb(1), "uncertified entry")
    return i


def trial(B, sign):
    # sign=0 (one marked block), +/-1 (even/odd complement sectors).
    # B is integer, including the normalization 2^-n.
    d = len(B)
    scale = SCALE
    eig, vec = np.linalg.eigh(B.astype(np.float64) / scale)
    require(bool(np.isfinite(vec).all() and np.isfinite(eig).all()), "nonfinite trial")
    lam = [min(scale, max(1, int(round(float(t)*scale)))) for t in eig]
    require(np.max(np.abs(vec)) < 1.5, "trial vectors outside conversion range")
    q = np.rint(vec * QSCALE).astype(np.int64)
    del vec, eig
    Q = fmpz_mat(q.tolist())
    M = fmpz_mat(B.tolist())

    # The sum of squared entries is computed over unbounded integers.
    G = Q.transpose() * Q
    normq2 = sum(int(G[i,i]) for i in range(d))
    orth2 = sum((int(G[i,i]) - QSCALE**2)**2 for i in range(d))
    orth2 += 2 * sum(int(G[i,j])**2 for i in range(d) for j in range(i))
    del G
    R = M * Q
    del M, Q
    resid2 = sum((int(R[i,j]) - int(q[i,j])*lam[j])**2
                 for i in range(d) for j in range(d))
    del R, q
    L = arb(PREC) * LN2
    require(L > 1, "insufficient logarithm cutoff")
    hs = arb(0)
    for v in lam:
        r = arb(v)/scale
        hs -= r*r.log()
    err_orth = arb(orth2).sqrt() / QSCALE**2
    normq = arb(normq2).sqrt() / QSCALE
    # Each unrounded entry error is <= 1/SCALE or <= 2/SCALE in a signed sector.
    err_a = arb(d*(2 if sign else 1))/scale
    err_resid = arb(resid2).sqrt()/(scale*QSCALE) + err_a*normq
    require(err_orth < arb(1)/2, "trial not close enough to orthogonal")
    delta = L * normq * err_resid
    lo = ((1-err_orth)*hs - delta) / ((1+err_orth)*LN2)
    hi = ((1+err_orth)*hs + delta) / ((1-err_orth)*LN2)
    info = dict(size=d, normQ2=str(normq2), orth2=str(orth2), resid2=str(resid2),
                trial_bits=interval(hs/LN2),
                orth_upper=outer(err_orth, True, 22),
                residual_upper=outer(err_resid, True, 22), bits=bounds(lo,hi))
    return lo, hi, info


def certify_length(n, h):
    # At these sizes the integer counts, dot products and signed entry sums
    # are far inside the signed int64 range. Use arbitrary precision if dyadic entry sums require it.
    require(1 <= n <= 14, "choose a block length in 1..14")
    size = 1 << n
    x = np.arange(size, dtype=np.int64)
    w = ((x[:, None] >> np.arange(n-1, -1, -1)) & 1)
    y = w.cumsum(axis=1)
    z = y - w
    # 4*(p^2 + p*q + q^2) = 3*(p+q)^2 + (p-q)^2.
    u = np.column_stack((z+y, w))
    v = u.copy()
    v[:,:n] *= 3
    norm = (u*v).sum(axis=1)
    def powers(i,j):
        d = norm[i,None]+norm[None,j]-2*u[i]@v[j].T
        require(d.min() >= 0 and d.max() <= 16*n**3 and (d%4==0).all(), "invalid word distance")
        return d//4

    h = arb(h.numerator)/h.denominator
    a = 2*h**3/3
    # E <= sum_{i=1..n} 3 i^2.
    lookup = [dyadic((-a*k).exp()/size) for k in range(n*(n+1)*(2*n+1)//2 + 1)]
    dt = np.int64 if max(lookup)*2 < (1<<63) else object
    vals = np.array(lookup,dtype=dt)
    halves = np.arange(size//2)
    A = vals[powers(halves,halves)]
    B = vals[powers(halves,size-1-halves)]
    s_lo=s_hi=t_lo=t_hi=arb(0)
    items={}
    for sign in (1,-1):
        lo,hi,info=trial(A+sign*B,sign)
        s_lo += lo
        s_hi += hi
        items[f"S{sign:+}"] = info
    del A,B
    for p in range(n//2+1):
        ix = np.flatnonzero(y[:,-1]==p)
        multiplicity = 1 if 2*p==n else 2
        lo,hi,info=trial(vals[powers(ix,ix)],0)
        t_lo += multiplicity*lo
        t_hi += multiplicity*hi
        items[f"T{p}"] = {**info, "multiplicity":multiplicity}
    return dict(n=n, S=bounds(s_lo,s_hi), T=bounds(t_lo,t_hi), blocks=items)


def bracket(prev, curr, h):
    # Re-read outward decimal enclosures as intervals.
    def get(t,j,k):
        return arb(t[j][k])
    lower=get(curr,"S",0)-get(prev,"S",1)
    upper=get(curr,"T",1)-get(prev,"T",0)
    ratio=arb(h.numerator)/h.denominator
    require(lower < upper, "inconsistent slope bounds")
    return dict(n=curr["n"], per_step=bounds(lower,upper),
                per_time=bounds(lower/ratio,upper/ratio))


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--h",type=Fraction,default=Fraction(11,20))
    ap.add_argument("--start",type=int,default=7)
    ap.add_argument("--stop",type=int,default=12)
    ap.add_argument("--out",type=Path,default=Path("rerun.json"))
    args=ap.parse_args()
    require(args.h>0 and 1<=args.start<args.stop<=14, "invalid arguments")
    data=dict(step=str(args.h),precision=ctx.prec,scale=str(SCALE),qscale=str(QSCALE),
              flint=flint.__version__, numpy=np.__version__, records=[], rates=[])
    prev=None
    for n in range(args.start,args.stop+1):
        start=time.perf_counter()
        curr=certify_length(n,args.h)
        data["records"].append(curr)
        if prev is not None:
            result=bracket(prev,curr,args.h)
            data["rates"].append(result)
            print(result,flush=True)
        prev=curr
        args.out.write_text(json.dumps(data,indent=2)+"\n",encoding="utf8")
        print(n, curr["S"], curr["T"], f"{time.perf_counter()-start:.2f}s",flush=True)

if __name__=="__main__":
    main()
