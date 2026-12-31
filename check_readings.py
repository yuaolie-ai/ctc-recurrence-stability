"""Check the publication bundle and the 32 display-to-declaration links.
For proof checking run the Lean commands in README.md. This script only
checks file integrity and locations. It does not parse mathematical meaning.
"""
from pathlib import Path
import csv, re, hashlib
root=Path(__file__).resolve().parent
def check(ok,msg):
    if not ok:
        raise SystemExit(msg)
def read(name):
    return (root/name).read_text(encoding="utf-8-sig")
for line in read("SHA256SUMS").splitlines():
    h,n=line.split("  ",1)
    path=(root/n).resolve()
    check(path.is_relative_to(root),n)
    check(h==hashlib.sha256(path.read_bytes()).hexdigest(),n)
with open(root/"Reading32.csv",encoding="utf-8-sig",newline="") as f:
    rows=list(csv.reader(f))[1:]
check([int(r[0]) for r in rows]==list(range(1,33)),"Index must contain displays 01..32")
for lang,k in [("zh",3),("en",4)]:
    src=read("Yu_CTC_Physical_Review_"+lang+".tex").splitlines()
    for r in rows:
        i=int(r[k])-1
        math=r[8].splitlines()
        check(math==src[i:i+len(math)],"TeX location "+lang+" "+r[0])
report=read("lean/ReadingAudit.txt")
index=set()
for r in rows:
    names=r[5].split(" / ")
    paths=r[6].split(" / ")
    check(len(names)==len(paths)>0,"Lean index "+r[0])
    for n,p in zip(names,paths):
        file,no=p.split(":")
        src=read("lean/"+file)
        expected="theorem "+n.split(".")[-1]
        check(src.splitlines()[int(no)-1].split()[:2]==expected.split(),p)
        check("#print axioms "+n+"\n" in src,p)
        check("'"+n+"' depends on axioms:" in report,n)
        index.add(n)
print(f"Checksums and 32 bilingual displays checked. {len(index)} distinct theorem links verified.")
