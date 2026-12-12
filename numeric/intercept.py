"""Supplementary upper bounds for the intercepts at h=11/20.

Uses the Fourier bound proved in FOURIER.md. That supplementary argument
is an ordinary proof, not part of the Lean verification. The small trial
matrix enclosure is the same as in certify.py.
"""
import argparse, json, time
from pathlib import Path
from fractions import Fraction as F
from certify import arb,ctx,np,trial,bounds,interval,require,SCALE

H=arb(11)/20
A=2*H**3/3
BETA=3*A/4
STRIP=3*BETA/4
GRID=448
HERE=Path(__file__).parent

def parameters(n):
    require(n in (8,9,10),"supported sizes are n=8, 9, 10")
    dim=1<<n
    cutoff=n+7
    p=np.arange(dim,dtype=np.int64)
    w=(p[:,None]>>np.arange(n-1,-1,-1))&1
    b=2*w.cumsum(axis=1)-w
    f=3*(b*b).sum(axis=1)+w.sum(axis=1)
    E=(f[:,None]+f[None,:]-6*b@b.T-2*w@w.T)//4
    m=b.sum(axis=1)[:,None]-b.sum(axis=1)[None,:]
    require(np.max(E)<=n**3 and np.min(E)>=0 and np.max(abs(m))<=n*n,"integer ranges")
    keys=E*(n*n+1)+abs(m)
    code,ix=np.unique(keys,return_inverse=True)
    ix=ix.reshape(E.shape)
    # Grouping by the pair (E_0, |sum(p+q)|) introduces no approximation.
    maxE=n**3+3*n*cutoff**2+3*cutoff*n*n
    exp=[(-A*k).exp()/(2*dim) for k in range(maxE+1)]
    weights=[]
    for k in code:
        e,s=divmod(int(k),n*n+1)
        pc=[exp[e]]
        ps=[]
        for d in range(1,cutoff+1):
            l=e+3*n*d*d-3*d*s
            r=e+3*n*d*d+3*d*s
            require(0<=l<=r<=maxE,"quadratic bound")
            pc.append(exp[l]+exp[r])
            ps.append(exp[r]-exp[l])
        weights.append((pc,ps))
    # At |d|>=n+8, E_d >= 3 n (|d|-n)^2. The two tails of Z/2
    # are bounded together by this geometric majorant.
    err=(-3*A*n*64).exp()/((1-(-3*A*n).exp())*dim)
    require(err<arb(2)**(-210),"tail bound")
    require(SCALE < (1<<70),"unexpected scale")
    require((arb(9)*BETA/64).exp()*(1+2/((3*A*n).exp()-1))<2,"complex strip norm")
    def encode(v):
        x=v*SCALE
        k=int((x+arb(1)/2).floor().unique_fmpz())
        require(abs(x-k)+err*SCALE < 1,"entry rounding")
        require(abs(k)<(1<<61),"entry outside int64 safety range")
        return k
    def make(j):
        t=arb.pi()*(2*j)/GRID
        vs,vc=zip(*[(t*d).sin_cos() for d in range(1,cutoff+1)])
        R=[]; I=[]
        for co,si in weights:
            R.append(encode(co[0]+sum(c*v for c,v in zip(co[1:],vc,strict=True))))
            I.append(encode(sum(s*v for s,v in zip(si,vs,strict=True))))
        # Y = Z/2. In paired complement order Y=[P Q; conj Q conj P].
        # Use its real orthonormal coordinates. Each entry is rounded twice at most.
        re=np.array(R,dtype=np.int64)[ix]
        im=np.array(I,dtype=np.int64)[ix]*np.sign(m)
        require((re==re.T).all() and (im==-im.T).all(),"Hermitian symmetry")
        require((re==re[::-1,::-1]).all() and (im==-im[::-1,::-1]).all(),"complement symmetry")
        k=dim//2
        P,Q=re[:k,:k],re[:k,:k-1:-1]
        U,V=im[:k,:k],im[:k,:k-1:-1]
        out=np.block([[P+Q,V-U],[U+V,P-Q]])
        require((out==out.T).all(),"real reduction")
        return out
    return make

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--n",type=int,default=8)
    ap.add_argument("--blocks",type=Path,default=HERE/"intervals.json")
    ap.add_argument("--out",type=Path)
    args=ap.parse_args()
    n=args.n
    if args.out is None:args.out=Path(f"rerun-b{n}.json")
    data=json.loads(args.blocks.read_text(encoding="utf8"))
    rec={r["n"]:r for r in data["records"]}
    require(F(data["step"])==F(11,20) and 12 in rec,"requires the h=11/20 block table")
    make=parameters(n)
    start=time.perf_counter()
    lo=hi=arb(0)
    blocks=[]
    for j in range(GRID//2+1):
        M=make(j)
        l,u,info=trial(M,1)
        mult=1 if j in (0,GRID//2) else 2
        lo+=mult*l
        hi+=mult*u
        blocks.append(dict(j=j,**info))
        if j%32==0:
            print("n",n,"node",j,"of",GRID//2,"elapsed",round(time.perf_counter()-start,1),flush=True)
    # Trapezoidal error for the averaged bits of the subnormalized Z/2.
    # On the closed strip a single eigenvalue contributes < 4 bits in modulus.
    quad=8*arb(2)**n/((GRID*STRIP).exp()-1)
    meanLo=lo/GRID-quad
    meanHi=hi/GRID+quad
    upper=1+arb(rec[n]["S"][1])-2*meanLo
    lower=arb(rec[12]["T"][0])-arb(rec[12]["S"][1])
    r=next(x["per_step"] for x in data["rates"] if x["n"]==12)
    b0=12*arb(r[0])-arb(rec[12]["S"][1])
    c0=arb(rec[12]["T"][0])-12*arb(r[1])
    require(upper>lower and lower>=b0+c0,"inconsistent intercept bounds")
    report=dict(n=n,grid=GRID,precision=ctx.prec,truncation=n+7,step="11/20",
                quad_error=interval(quad),mean_half_symbol_bits=bounds(meanLo,meanHi),
                b_plus_c=bounds(lower,upper), b=bounds(b0,upper-c0), c=bounds(c0,upper-b0))
    print(json.dumps(report,indent=2),flush=True)
    args.out.write_text(json.dumps(dict(**report,blocks=blocks),indent=2)+"\n",encoding="utf8")

if __name__=="__main__":
    main()
