"""Exact arithmetic cross-checks using only the Python standard library.

The transcript check takes as input the recorded integer norms and the
outward-rounded trial entropies. It cannot recreate a missing trial basis.
Recompute the full integer products using numeric/certify.py and intercept.py.
"""
from fractions import Fraction as F
from itertools import product
from math import isqrt, comb
from pathlib import Path
import json
import argparse

DATA = Path(__file__).resolve().parents[1]/"numeric"
H = F(11,20)
P = 69
SCALE = 2**P
Q = 2**60
OUT = 10**25
UNIT = F(1,10**15)

def need(v, msg):
    if not v:
        raise AssertionError(msg)

def floor_grid(x):
    return F(x*OUT//1, OUT)

def ceil_grid(x):
    return -floor_grid(-x)

def sqrt_up(num, den):
    """A rational upper bound with error at most 10^-33."""
    scale=10**33
    k=isqrt(num*scale**2//den**2)
    if (k*den)**2 < num*scale**2:
        k+=1
    need((k*den)**2 >= num*scale**2,"sqrt direction")
    return F(k,scale)

def out(x,upper=False,digits=10):
    i=-((-x)*10**digits//1) if upper else x*10**digits//1
    integer,fraction=divmod(i,10**digits)
    return f"{integer}.{fraction:0{digits}}"

def show(pair):
    return f"[{out(pair[0])}, {out(pair[1],True)}]"

def check_enclosure(record,exact,label,margin=1):
    # Arb's operations on decimal inputs can widen by one final-place unit.
    l,u=map(F,record)
    a,b=exact
    need(0<=a-l<=margin*UNIT and 0<=u-b<=margin*UNIT and a<=b,label)

def distance_check():
    pairs=0
    for n in range(1,8):
        words=list(product((-1,1),repeat=n))
        for x,y in product(words,repeat=2):
            # Integrate (z+d*t)^2/2 independently at each step. All
            # coefficients are integers in units h^3/6. No Gram code is used.
            z=energy6=prefix=cost=mid=pulse=0
            for u,v in zip(x,y):
                d=u-v
                energy6+=3*z*z+3*z*d+d*d
                z+=d
                old=prefix
                prefix+=(u==1)-(v==1)
                cost+=old*old+old*prefix+prefix*prefix
                mid+=3*(old+prefix)**2
                pulse+=(old-prefix)**2
            need(z==2*prefix and energy6==4*cost==mid+pulse,"single-step distance")
            need((sum(x)==sum(y))==(prefix==0),"endpoint record")
            pairs+=1
    print(f"Exact geometry: {pairs} ordered word pairs at lengths 1 through 7.")

def residual(block,two):
    d=block["size"]
    q=sqrt_up(int(block["normQ2"]),Q)
    eps=sqrt_up(int(block["orth2"]),Q*Q)
    rho=sqrt_up(int(block["resid2"]),Q*SCALE)
    rho+=F(d*(2 if two else 1),SCALE)*q
    need(0<=eps<F(1,2),"orthogonality")
    need(0<=F(block["orth_upper"])-eps<=F(1,10**22),"orthogonality display")
    need(0<=F(block["residual_upper"])-rho<=F(1,10**22),"residual display")
    # The factor ln 2 cancels on conversion to bits.
    delta=P*q*rho
    a,b=map(F,block["trial_bits"])
    need(0<=a<=b and b-a<=2*UNIT,"trial entropy")
    lo=floor_grid(((1-eps)*a-delta)/(1+eps))
    hi=ceil_grid(((1+eps)*b+delta)/(1-eps))
    u,v=map(F,block["bits"])
    # Original computation has extra digits before final decimal rounding.
    need(abs(u-lo)<3*UNIT and abs(v-hi)<3*UNIT and u<=v,"block transcript")
    return lo,hi

def table(folder):
    data=json.loads((folder/"intervals.json").read_text(encoding="utf8"))
    need(data["precision"]==192,"block precision")
    need(F(data["step"])==H and int(data["qscale"])==Q and int(data["scale"])==SCALE,"scales")
    need([x["n"] for x in data["records"]]==list(range(1,13)),"coverage")
    obs={}
    recorded={}
    total=0
    for row in data["records"]:
        n=row["n"]
        blocks=row["blocks"]
        expected={"S+1","S-1"}|{f"T{k}" for k in range(n//2+1)}
        need(set(blocks)==expected,"sectors")
        total+=len(blocks)
        for typ in ("S","T"):
            lo=hi=F(0)
            dim=0
            for name,b in blocks.items():
                if name[0]!=typ:
                    continue
                mult=b.get("multiplicity",1)
                size=b["size"]
                if typ=="T":
                    k=int(name[1:])
                    need(mult==(1 if 2*k==n else 2) and size==comb(n,k),"terminal count")
                else:
                    need(size==2**(n-1) and mult==1,"complement parity")
                x,y=residual(b,typ=="S")
                lo+=mult*x
                hi+=mult*y
                dim+=mult*size
            a,b=map(F,row[typ])
            tol=(2*n+5)*UNIT
            need(0<=a<=b and dim==2**n and abs(a-lo)<tol and abs(b-hi)<tol,"block sum")
            recorded[n,typ]=a,b
            obs[n,typ]=min(a,lo),max(b,hi)
    print(f"Rational reconstruction: {total} integer residual summaries, 24 entropies.")
    last=(F(0),F(1))
    need(len(data["rates"])==11,"rate rows")
    for n,item in enumerate(data["rates"],start=2):
        lr=(obs[n,"S"][0]-obs[n-1,"S"][1],obs[n,"T"][1]-obs[n-1,"T"][0])
        need(item["n"]==n and last[0]<=lr[0]<lr[1]<=last[1],"bracket structure")
        for key,mul in [("per_step",1),("per_time",1/H)]:
            l=recorded[n,"S"][0]-recorded[n-1,"S"][1]
            u=recorded[n,"T"][1]-recorded[n-1,"T"][0]
            check_enclosure(item[key],(mul*l,mul*u),"displayed bounds")
        if n==8:
            need(F("1.23826426")<lr[0]/H<lr[1]/H<F("1.23832504"),"short check")
        last=lr
    print("Per sign, reconstructed:",show(last))
    print("Per unit time:",show((last[0]/H,last[1]/H)))
    b0=12*last[0]-obs[12,"S"][1]
    c0=obs[12,"T"][0]-12*last[1]
    need(F("1.23829899")<last[0]/H<last[1]/H<F("1.23829943"),"published rate")
    rl,ru=map(F,data["rates"][-1]["per_step"])
    return obs,b0,c0,recorded,12*rl-recorded[12,"S"][1],recorded[12,"T"][0]-12*ru

def exp_interval(x):
    need(0<x<122,"exponential tail")
    term=total=F(1)
    for k in range(1,121):
        term*=x/k
        total+=term
    # First omitted term times a geometric tail bound.
    return total, total+term*x/121/(1-x/122)

def symbols(folder,n,obs,b0,c0,recorded,rb,rc):
    data=json.loads((folder/f"intercept{n}.json").read_text(encoding="utf8"))
    m=data["grid"]
    need(F(data["step"])==H and data["n"]==n and m==448 and len(data["blocks"])==225,"grid")
    width=3*H**3/8
    need(data["truncation"]==n+7 and data["precision"]==192,"numerical parameters")
    x,y=exp_interval(width*m)
    erange=(F(8*2**n)/(y-1),F(8*2**n)/(x-1))
    check_enclosure(data["quad_error"],erange,"displayed trapezoidal error")
    error=ceil_grid(erange[1])
    lo=hi=F(0)
    for j,b in enumerate(data["blocks"]):
        need(j==b["j"] and b["size"]==2**n,"node")
        x,y=residual(b,True)
        mult=1 if j in (0,m//2) else 2
        lo+=mult*x
        hi+=mult*y
    mean=(lo/m-error, hi/m+error)
    mlo,mhi=map(F,data["mean_half_symbol_bits"])
    need(mlo<=mhi and abs(mlo-mean[0])<10*UNIT and abs(mhi-mean[1])<10*UNIT,"quadrature")
    gap=1+obs[n,"S"][1]-2*mean[0]
    need(gap>=obs[12,"T"][0]-obs[12,"S"][1],"finite gap")
    bs=(b0,gap-c0)
    cs=(c0,gap-b0)
    # Check final decimal rounding directly against the input row of
    # intervals.json. The mean is printed to 15 places after the computation,
    # so propagation through -2*mean can cost two more last-place units.
    up=1+recorded[n,"S"][1]-2*mlo
    low=recorded[12,"T"][0]-recorded[12,"S"][1]
    for name,x,y in [("b",rb,up-rc),("c",rc,up-rb),("b_plus_c",low,up)]:
        l,u=map(F,data[name])
        need(0<=x-l<=UNIT and -UNIT<=y-u<=2*UNIT and x<=u,"intercept transcript")
    # The independent reconstruction uses the less precise rounded trial
    # entropies and propagates their errors before multiplying rates by 12.
    need(F("0.47465")<b0<bs[1]<F("0.47475"),"intercept rounding")
    print(f"Fourier n={n}, {len(data['blocks'])} nodes after reflection: b in {show(bs)}, c in {show(cs)}.")
    return gap

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--folder", type=Path, default=DATA,
                        help="folder containing the three numerical transcripts")
    folder=parser.parse_args().folder
    distance_check()
    args=table(folder)
    _,b,c,*_=args
    g8=symbols(folder,8,*args)
    g9=symbols(folder,9,*args)
    need(g9<g8 and F("0.47472362")<b<g9-c<F("0.47473202"),"reported interval")
    need(F("0.38706065")<c<g9-b<F("0.38706905"),"recorded intercept")
    print("PASS: geometry, dimension counts, residual arithmetic, outward bounds and rounding.")
    print("Conditional on the stored integer norm data and trial entropies. Fourier analysis is a paper proof.")

if __name__=="__main__":
    main()
