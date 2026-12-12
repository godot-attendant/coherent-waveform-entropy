"""Independent floating-point diagnostic for all Fourier nodes.

This script starts with +/-1 slopes, builds the complex matrices without a
change of basis, and compares each entropy with the ball calculation.
It is a cross-check of conventions and indexing, not an interval proof.
"""
import argparse
from itertools import product
import json
import math
import os
from pathlib import Path

for key in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[key] = "1"
import numpy as np

HERE=Path(__file__).resolve().parent
H=11/20
TOL=2e-11

def need(test,why):
    if not test:
        raise AssertionError(why)

def half_exponent(words,offset):
    # z and d are the initial difference in units h and the local slope difference.
    # (h^3/6) * (3*z*z+3*z*d+d*d) is the integrated half squared distance.
    z=2*offset
    energy=0
    for slope in words.T:
        d=slope[:,None]-slope[None,:]
        energy=energy+3*z*z+3*z*d+d*d
        z=z+d
    need(energy.min()>=0,"negative distance")
    return energy

def check(n,path):
    report=json.loads(path.read_text(encoding="utf8"))
    need(report["n"]==n and report["step"]=="11/20","model")
    grid=report["grid"]
    need(grid==448 and len(report["blocks"])==grid//2+1,"coverage")
    size=2**n
    words=np.array(list(product((-1,1),repeat=n)),dtype=np.int64)
    sums=words.sum(axis=1)
    E=half_exponent(words,0)
    # Word order is binary lexicographic. Reverse time and reverse the slope.
    inverse=((-words[:,::-1]+1)//2) @ (2**np.arange(n-1,-1,-1))
    d=(sums[None,:]-sums[:,None])//2
    W=half_exponent(words,d)
    need(np.array_equal(E[np.ix_(inverse,inverse)],W),"reversed word matrix")
    # Sum both positive and negative offsets independently, using two more
    # terms on each side than the certified real calculation.
    cutoff=n+9
    offsets=np.arange(-cutoff,cutoff+1)
    mats=np.empty((len(offsets),size,size))
    for j,d in enumerate(offsets):
        mats[j]=np.exp(-H**3*half_exponent(words,d)/6)/(2*size)
    need(np.array_equal(mats,mats[::-1].transpose(0,2,1)),"transpose pairing")
    mats=mats.reshape(len(offsets),-1)
    worst=0.
    mean=0.
    for j,item in enumerate(report["blocks"]):
        need(j==item["j"],"node index")
        phase=offsets*(math.tau*j/grid)
        A=((np.cos(phase)@mats)+1j*(np.sin(phase)@mats)).reshape(size,size)
        need(np.max(abs(A-A.T.conjugate()))<1e-13,"Hermitian condition")
        eig=np.linalg.eigvalsh(A)
        need(eig.min()>-1e-12 and eig.max()<1,"spectral range")
        x=eig[eig>0]
        entropy=-x@np.log2(x)
        lo,hi=map(float,item["bits"])
        need(lo-TOL<=entropy<=hi+TOL,"entropy at node "+str(j))
        worst=max(worst,abs(entropy-(lo+hi)/2))
        mean+=(1 if j in (0,grid//2) else 2)*entropy/grid
    l,u=map(float,report["mean_half_symbol_bits"])
    need(l<=mean<=u,"mean entropy")
    print(f"n={n}: {grid//2+1} complex matrices, max deviation from interval "
          f"midpoints {worst:.3g}, weighted mean {mean:.12f} bits.",flush=True)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--folder",type=Path,default=HERE)
    args=parser.parse_args()
    for n in (8,9):
        check(n,args.folder/f"intercept{n}.json")
    print("PASS: numerical diagnostic only. No error bound is inferred from this agreement.")

if __name__=="__main__":
    main()
