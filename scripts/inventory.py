"""Index every public theorem/lemma and maintain the axiom-audit input."""
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
SOURCES = sorted((ROOT / "Wave").glob("*.lean"))
PUBLIC = re.compile(r"^(?:@\[[^]]+\]\s+)*(theorem|lemma)\s+([^\s(:]+)")
BANNED = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe|partial|extern|implemented_by|sorryAx|run_tac|elab|macro|syntax)\b")
SECTION = re.compile(r"^(namespace|end) ([A-Za-z]\w*)\s*$")

def need(ok,message):
    if not ok:
        raise AssertionError(message)

def normalized(s):
    return re.sub(r"/-.*?-/|--[^\n]*",lambda m: "\n"*m.group(0).count("\n"),s,flags=re.S)

def declarations():
    records = []
    for p in SOURCES + [ROOT / "Wave.lean"]:
        src = normalized(p.read_text(encoding="utf8"))
        need(src.startswith("module\n"),f"expected module header for {p.name}")
        bad = BANNED.search(src)
        need(not bad,f"review prohibited proof construct in {p.name}: {bad}")
        need(not re.search(r"^\s*(?:#|set_option)",src,flags=re.M),f"unexpected directive {p.name}")
        ns = []
        for i,line in enumerate(src.splitlines(),start=1):
            decl=PUBLIC.match(line)
            section=SECTION.fullmatch(line)
            if section:
                op,n=section.groups()
                if op=="namespace":
                    ns.append(n)
                else:
                    need(ns and ns.pop()==n,"unmatched namespace")
            elif decl:
                kind,n = decl.groups()
                records.append((".".join(ns+[n]),kind,p.relative_to(ROOT).as_posix(),i))
            elif re.search(r"\b(lemma|theorem)\s",line) and not line.startswith("private "):
                raise ValueError(f"unindexed declaration candidate {p.name}:{i}")
        need(not ns, "unclosed namespace")
    need(len({r[0] for r in records})==len(records),"duplicate declarations")
    return records

def module_order():
    ordered=[]
    visiting=set()
    def visit(m):
        if m in ordered:
            return
        need(m not in visiting,"cyclic import")
        visiting.add(m)
        p=ROOT/Path(*m.split(".")).with_suffix(".lean")
        s=p.read_text(encoding="utf8")
        for dep in re.findall(r"^public import (Wave(?:\.\w+)*)\s*$",s,re.M):
            visit(dep)
        ordered.append(m)
    visit("Wave")
    need(set(ordered)=={"Wave"}|{"Wave."+p.stem for p in SOURCES},"incomplete import closure")
    return ordered

def check_inventory(write=False):
    ds=declarations()
    idx="declaration\tkind\tfile\tline\n"+"".join(
        "\t".join(map(str,row))+"\n" for row in ds)
    old=None
    audit="import Wave\n\n/- Generated from the public theorem inventory by scripts/inventory.py. -/\n"
    for name,_,p,_ in ds:
        if p!=old:
            audit+=f"\n-- {p}\n"
            old=p
        audit+=f"#print axioms {name}\n"
    for p,target in [(ROOT/"docs/declarations.tsv",idx),(ROOT/"Audit.lean",audit)]:
        if write:
            p.write_bytes(target.encode("utf8"))
        else:
            need(p.read_text(encoding="utf8")==target,f"outdated {p.name}")
    print(f"Inventory: {len(module_order())} modules incl. Wave, {len(ds)} public theorems and lemmas.",flush=True)
    return {row[0] for row in ds}

if __name__=="__main__":
    check_inventory(write="--write" in sys.argv)
