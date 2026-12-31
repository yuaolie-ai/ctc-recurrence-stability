"""Check package integrity, target order, declaration locations and archived reports.
This checker does not replace compilation or Lean kernel replay.
"""
import csv, hashlib, json, re, tomllib
from pathlib import Path
r=Path(__file__).resolve().parent
d=r/"lean"
def check(ok,message):
    if not ok:raise SystemExit(message)
def read(f):return f.read_text(encoding="utf-8-sig")
for line in read(r/"SHA256SUMS").splitlines():
    h,n=line.split('  ',1)
    p=(r/n).resolve()
    check(p.is_relative_to(r) and h==hashlib.sha256(p.read_bytes()).hexdigest(),n)
mods=read(d/'modules.txt').split()
lake=tomllib.loads(read(d/'lakefile.toml'))
check(len(mods)==len(set(mods))==337 and mods==lake['defaultTargets']==[k['name'] for k in lake['lean_lib']],"target list")
ix=json.loads(read(d/'OrbitIndex.json'))
check(list(ix)==mods[311:322],"module index")
audit=read(d/'OrbitAudit.txt')
csv_index=list(csv.reader(read(r/'OrbitIndex.csv').splitlines()))[1:]
rows=[]
for i,n in enumerate(mods):
    src=read(d/(n+'.lean'))
    for m in re.findall(r'^import\s+(\w+)\b',src,re.M):
        if m in mods:check(mods.index(m)<i,'import order '+n+' '+m)
    if n not in ix:continue
    for name,ln in ix[n].items():
        rows.append((n+'.lean',str(ln),name))
        check(src.splitlines()[ln-1].split()[:2]==['theorem',name.split('.')[-1]],name+' location')
        check(src.count('#print axioms '+name+'\n')==1,name+' axiom request')
        check("'"+name+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in audit,name+' axiom result')
    check(not re.search(r'\b(sorry|admit|native_decide|axiom|partial|unsafe|sorryAx)\b',src),n+' keywords')
check(len(rows)==94 and rows==[tuple(x[1:4]) for x in csv_index],'CSV')
links=re.findall(r'\[\x60(\w+)\x60\]\(lean/(\w+\.lean)#L(\d+)\)',read(r/'Geometry_zh.md'))
for sym,src,i in links:
    check(any(a==src and i==b and c.endswith('.'+sym) for a,b,c in rows),sym)
log=read(d/'OrbitReplay.txt')
check('Kernel replay passed for 5064 project declarations.' in log and 'Replayed 322 modules' in log,'replay log')
print(f'Checksums and 337 module targets verified, {len(rows)} theorem locations, {len(links)} report links checked.')
