"""Independent check of small full matrices and exact bookkeeping for all sizes.

No imports from certify.py. No symmetry reductions or floating point eigensolver
in the direct test. Uses the primitive of (p + t*d)^2/2 with signs -1 and +1.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from flint import arb,arb_mat,ctx
import argparse,json,math

ctx.prec=320
ctx.threads=2

def require(v,why):
    if not v:
        raise ArithmeticError(why)

def small(n,h):
    h=arb(h.numerator)/h.denominator
    words=list(product((-1,1),repeat=n))
    size=len(words)
    def entry(u,v):
        p=g=0
        for s,t in zip(u,v,strict=True):
            d=s-t
            g+=3*p*p+3*p*d+d*d
            p+=d
        return (-h**3*g/6).exp()/size
    full=arb_mat([[entry(u,v) for v in words] for u in words])
    marked=arb_mat([[full[i,j] if sum(u)==sum(v) else 0
                     for j,v in enumerate(words)] for i,u in enumerate(words)])
    def entropy(A):
        # Break exact multiplicities by a deterministic positive diagonal.
        # Weyl: every ordered eigenvalue changes by at most 2^-110.
        # Inflate each ball by that amount, so no group or symmetry is assumed.
        eps=arb(2)**(-110)
        C=arb_mat(A)
        for i in range(size):
            C[i,i]+=eps*arb(i+1)/size
        roots=C.eig()
        require(len(roots)==size and all(z.imag.contains(0) for z in roots),"invalid spectrum")
        eig=[z.real+arb(0,eps) for z in roots]
        require(all(x>0 for x in eig),"nonpositive spectrum")
        require(sum(eig).contains(1),"invalid trace")
        return -sum(x*x.log() for x in eig)/arb(2).log()
    return entropy(full),entropy(marked)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("json",nargs="?",type=Path,default=Path(__file__).with_name("intervals.json"))
    ap.add_argument("--direct",type=int,default=7,help="largest full direct eigenproblem, 0 to suppress")
    opts=ap.parse_args()
    data=json.loads(opts.json.read_text(encoding="utf8"))
    records,rates=data["records"],data["rates"]
    h=F(data["step"])
    require(h>0 and len(records)==len(rates)+1 and len(records)>1,"coverage")
    print(f"Checking h={h} with {ctx.prec}-bit balls. Full matrices through n={opts.direct}.",flush=True)
    last_lower,last_upper=F(0),F(1)
    for i,row in enumerate(records):
        n=row["n"]
        blocks=row["blocks"]
        expected={"S+1","S-1"}|{f"T{k}" for k in range(n//2+1)}
        require(set(blocks)==expected,"missing or extra sectors")
        for k in ["S","T"]:
            require(F(row[k][0])<F(row[k][1]),"reversed or empty enclosure")
            require(sum(B["size"]*B.get("multiplicity",1)
                        for name,B in blocks.items() if name[0]==k)==1<<n,"wrong total dimension")
            require(all(B["size"]==(math.comb(n,int(name[1:])) if k=="T" else 2**(n-1))
                        for name,B in blocks.items() if name[0]==k),"sector dimension")
        if n<=opts.direct:
            S,T=small(n,h)
            for key,val in zip(("S","T"),(S,T),strict=True):
                require(arb(row[key][0])<val<arb(row[key][1]),f"{key}_{n} outside interval")
            print(f"  n={n:2d}  S={S.str(23)}  T={T.str(23)}  PASS",flush=True)
        if i:
            prev=records[i-1]
            rr=rates[i-1]
            lo=F(row["S"][0])-F(prev["S"][1])
            hi=F(row["T"][1])-F(prev["T"][0])
            require(n==prev["n"]+1==rr["n"],"nonconsecutive lengths")
            require(lo<=hi,"inconsistent slopes")
            for k,scale in [("per_step",F(1)),("per_time",h)]:
                p,q=map(F,rr[k])
                require(p*scale<=lo<=hi<=q*scale,"rounding is not outward")
            p,q=map(F,rr["per_step"])
            require(last_lower<=p<=q<=last_upper,"reported intervals are not nested")
            last_lower,last_upper=p,q
    print(f"PASS  {len(records)} sets of sector sizes, {len(rates)} slope and unit conversions.")
    print("Last enclosure",rates[-1])
    print("The full-matrix test does not replay the large integer residuals.")

if __name__=="__main__":
    main()
