"""Build, audit all public theorems and optionally replay project declarations."""
import argparse
import json
import os
import re
import subprocess
import sys
from inventory import ROOT, check_inventory, module_order, need

ALLOW={"propext","Classical.choice","Quot.sound"}

def cmd(args,capture=False):
    print("+", " ".join(map(str,args)),flush=True)
    env={**os.environ}
    env.setdefault("LEAN_NUM_THREADS","2")
    result=subprocess.run(args,cwd=ROOT,env=env,
                          stdout=subprocess.PIPE if capture else None,
                          stderr=subprocess.STDOUT if capture else None)
    out=(result.stdout or b"").decode("utf8",errors="replace").replace("\r\n","\n")
    if result.returncode:
        print(out,end="")
        raise SystemExit(f"failed with exit status {result.returncode}")
    return out

def compare(name,actual,write):
    target=ROOT/"docs"/name
    if write:
        target.write_bytes(actual.encode("utf8"))
    else:
        need(actual==target.read_text(encoding="utf8"),f"unexpected transcript {name}")

def audit(names,write):
    out=cmd(["lake","env","lean","Audit.lean"],True)
    lines=out.splitlines()
    seen={}
    for line in lines:
        m=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]",line)
        z=re.fullmatch(r"'([^']+)' does not depend on any axioms",line)
        if not m and not z:
            raise ValueError("unexpected audit output: "+line)
        key=(m or z).group(1)
        deps=set(m.group(2).split(", ")) if m else set()
        need(not deps-ALLOW, f"unexpected axiom(s) {deps-ALLOW} in {key}")
        need(key not in seen,f"repeat {key}")
        seen[key]=deps
    need(set(seen)==names,"audit mismatch: "+repr(set(seen)^names))
    compare("axioms.txt",out,write)
    print(f"PASS: {len(names)} declarations, {sorted(set().union(*seen.values()))}",flush=True)

def locked_packages():
    tc=(ROOT/"lean-toolchain").read_text(encoding="utf8").strip()
    need(tc=="leanprover/lean4:v4.36.0","toolchain file changed")
    manifest=json.loads((ROOT/"lake-manifest.json").read_text(encoding="utf8"))
    deps=manifest["packages"]
    need(len(deps)==len({entry["name"] for entry in deps})==9,"expected nine locked packages")
    need(manifest["packagesDir"]==".lake/packages","unexpected package directory")
    for entry in deps:
        need(entry["type"]=="git" and re.fullmatch(r"[0-9a-f]{40}",entry["rev"]),"unpinned package")
        need(re.fullmatch(r"[a-zA-Z0-9_]+",entry["name"]),"unexpected package name")
    ml=next(entry for entry in deps if entry["name"]=="mathlib")
    need(ml["rev"]=="fc4f59e577feb1a4956671bc04ac18aaaf8cd842" and
         ml["inputRev"]=="v4.36.0" and
         ml["url"]=="https://github.com/leanprover-community/mathlib4.git","unexpected Mathlib revision")
    return {entry["name"]:entry["rev"] for entry in deps}

def check_dependencies(expected):
    need(expected==locked_packages(),"dependency lock changed during build")
    for name,sha in expected.items():
        path=ROOT/".lake"/"packages"/name
        need((path/".git").exists(),f"expected a git checkout for {name}")
        head=cmd(["git","-C",path.relative_to(ROOT),"rev-parse","HEAD"],True).strip()
        need(head==sha,f"revision mismatch in {name}")
        dirty=cmd(["git","--no-optional-locks","-C",path.relative_to(ROOT),
                   "status","--porcelain","--untracked-files=no"],True)
        need(not dirty.strip(),f"modified tracked files in {name}")
    print("PASS: all nine checkout HEADs match the lock and tracked files are clean.",flush=True)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--replay",action="store_true",help="use Lean's kernel replay API on Wave only")
    p.add_argument("--balls",action="store_true",help="also run the full small-matrix ball checks, requires python-flint")
    p.add_argument("--record",action="store_true",help="maintainer option to save new transcripts after internal checks")
    args=p.parse_args()
    names=check_inventory()
    expected=locked_packages()
    version=cmd(["lean","--version"],True).strip()
    print(version,flush=True)
    need("version 4.36.0," in version,"use the compiler in lean-toolchain")
    cmd(["lake","build"])
    used=cmd(["lake","env","lean","--version"],True).strip()
    need(version==used,"Lake and shell selected different compilers")
    check_dependencies(expected)
    audit(names,args.record)
    if args.replay:
        out=cmd(["lake","env","lean","--run","scripts/Replay.lean",*module_order()],True)
        need("PASS  Lean.Kernel.Environment.replay accepted" in out,"incomplete kernel replay")
        compare("replay.txt",out,args.record)
        print(out,end="",flush=True)
    checks=cmd([sys.executable,"scripts/check_examples.py"],True)
    compare("examples.txt",checks,args.record)
    print(checks,end="",flush=True)
    if args.balls:
        cmd([sys.executable,"numeric/crosscheck.py","--direct","7"])
    print("PASS: all requested checks completed.")

if __name__=="__main__":
    main()
