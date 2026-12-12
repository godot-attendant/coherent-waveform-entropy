"""Reproduce the arXiv daily listing screen. No abstracts are redistributed."""
import argparse, collections, csv, hashlib, json, re, time
from pathlib import Path
from urllib.request import Request, urlopen
from lxml import html

CATS = """quant-ph math-ph cond-mat.stat-mech hep-th gr-qc cond-mat.str-el
          cond-mat.quant-gas hep-ph nlin.SI math.CO""".split()
SCREEN = re.compile(r"conjectur|open (?:question|problem)|remains (?:open|unknown)|"
                    r"numerical (?:evidence|support)|unproven|empirical formula",re.I)

def extract(b):
    h=html.fromstring(b.decode("utf-8"))
    def content(el):
        return " ".join(el.text_content().split())
    date=content(h.xpath('//h3')[0])
    entries=[]
    for dt in h.xpath('//dt'):
        dd=dt.getnext()
        ids=dt.xpath('.//a[starts-with(@href,"/abs/")]/@href')
        if not ids:
            continue
        uid=ids[0][5:]
        title=content(dd.xpath('.//*[contains(@class,"list-title")]')[0]).removeprefix("Title: ")
        abstract=" ".join(map(content,dd.xpath('.//p')))
        entries.append((uid,title,abstract))
    return date,entries

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--cache",type=Path,default=Path("listing-cache"))
    ap.add_argument("--out",type=Path,default=Path("new-screen"))
    opts=ap.parse_args()
    opts.cache.mkdir(parents=True,exist_ok=True)
    opts.out.mkdir(parents=True,exist_ok=True)
    allrows=collections.defaultdict(list)
    summary={}
    for cat in CATS:
        f=opts.cache/f"new_{cat}.html"
        url=f"https://arxiv.org/list/{cat}/new"
        if not f.exists():
            with urlopen(Request(url, headers={"User-Agent":"AcademicLiteratureReview/1.0"}),timeout=25) as r:
                f.write_bytes(r.read())
            time.sleep(3.5)
        b=f.read_bytes()
        date,entries=extract(b)
        summary[cat]=dict(url=url,date=date,sha256=hashlib.sha256(b).hexdigest(),
                          count=len(entries),with_abstract=sum(bool(a) for _,_,a in entries))
        for uid,t,a in entries:
            allrows[uid].append((cat,t,bool(a),bool(SCREEN.search(a))))
    with (opts.out/"listing_index.tsv").open("w",encoding="utf-8",newline="") as f:
        w=csv.writer(f,delimiter="\t",lineterminator="\n")
        w.writerow(["arxiv_id","categories","abstract_available","keyword_hit","title"])
        for uid,rows in sorted(allrows.items()):
            w.writerow([uid,",".join(r[0] for r in rows),int(any(r[2] for r in rows)),
                        int(any(r[3] for r in rows)),rows[0][1]])
    info=dict(entries=sum(x["count"] for x in summary.values()), unique=len(allrows),
              excluding_math_CO_only=sum(any(r[0]!="math.CO" for r in rows) for rows in allrows.values()),
              unique_with_abstract=sum(any(r[2] for r in rows) for rows in allrows.values()),
              unique_hits=sum(any(r[3] for r in rows) for rows in allrows.values()),
              query=SCREEN.pattern, listings=summary)
    (opts.out/"listing_counts.json").write_text(json.dumps(info,indent=2)+"\n",encoding="utf8")
    print({k:v for k,v in info.items() if k!="listings"})
    print({k:(v["date"],v["count"],v["with_abstract"]) for k,v in summary.items()})

if __name__=="__main__":
    main()
