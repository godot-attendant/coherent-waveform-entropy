"""Rebuild the numerical tables from scratch, then compare them to the release.

The paper gives the independent mathematical error arguments. This driver
uses the external interval and exact integer libraries installed by the user.
No checked-in files are overwritten.
"""
import argparse
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys

ROOT=Path(__file__).resolve().parents[1]
DATA=ROOT/"numeric"

def run(*args):
    print("+ python"," ".join(map(str,args)),flush=True)
    subprocess.run([sys.executable,"-u",*args],cwd=ROOT,check=True)

def read(path):
    return json.loads(path.read_text(encoding="utf8"))

def overlap(x,y,label):
    lo,hi=map(Fraction,x)
    a,b=map(Fraction,y)
    if max(lo,a)>min(hi,b):
        raise ValueError(f"disjoint {label}: {x} and {y}")

def compare(folder):
    a=read(DATA/"intervals.json")
    b=read(folder/"intervals.json")
    count=0
    for v,w in zip(a["records"],b["records"],strict=True):
        if v["n"]!=w["n"] or set(v["blocks"])!=set(w["blocks"]):
            raise ValueError("inconsistent word lengths or sectors")
        for key in ("S","T"):
            overlap(v[key],w[key],f"{key} at n={v['n']}")
            count+=1
        for key in v["blocks"]:
            overlap(v["blocks"][key]["bits"],w["blocks"][key]["bits"],f"n={v['n']}, {key}")
            count+=1
    for v,w in zip(a["rates"],b["rates"],strict=True):
        for key in ("per_step","per_time"):
            overlap(v[key],w[key],key)
            count+=1
    for n in (8,9):
        file=f"intercept{n}.json"
        a=read(DATA/file)
        b=read(folder/file)
        for key in ("mean_half_symbol_bits","b_plus_c","b","c"):
            overlap(a[key],b[key],f"Fourier {n}, {key}")
            count+=1
        for x,y in zip(a["blocks"],b["blocks"],strict=True):
            if x["j"]!=y["j"]:
                raise ValueError("node mismatch")
            overlap(x["bits"],y["bits"],f"Fourier {n}, node {x['j']}")
            count+=1
    print(f"PASS: {count} matching interval pairs have nonempty intersections.")
    for name in ("intervals.json","intercept8.json","intercept9.json"):
        same=read(DATA/name)==read(folder/name)
        print(name,"identical records" if same else "records differ, e.g. trial eigensystems")

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out",type=Path,default=ROOT/"build"/"regenerated")
    parser.add_argument("--check-only",action="store_true",
                        help="compare an existing complete set of results without regenerating")
    args=parser.parse_args()
    out=args.out.resolve()
    if out==DATA.resolve():
        raise ValueError("use a different directory from the release data")
    if not args.check_only:
        out.mkdir(exist_ok=True,parents=True)
        for name in ("intervals.json","intercept8.json","intercept9.json"):
            if (out/name).exists() or (out/name).is_symlink():
                raise FileExistsError("choose an empty output directory with --out")
        table=out/"intervals.json"
        run("numeric/certify.py","--h","11/20","--start","1","--stop","12","--out",table)
        run("numeric/crosscheck.py",table,"--direct","8")
        for n in (8,9):
            run("numeric/intercept.py","--n",str(n),"--blocks",table,
                "--out",out/f"intercept{n}.json")
    run("scripts/check_examples.py","--folder",out)
    compare(out)

if __name__=="__main__":
    main()
