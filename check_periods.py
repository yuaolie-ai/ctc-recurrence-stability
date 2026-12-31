"""Check integrity, the bilingual Figure 1 data, the theorem index and the archived Lean logs.
Run the separate Lean commands in README.md to rebuild and replay the project.
"""
from pathlib import Path
import csv, hashlib, json, re, tomllib
r=Path(__file__).resolve().parent
d=r/'lean'
def read(file):
    return file.read_text(encoding='utf-8-sig')
def check(ok,msg):
    if not ok:raise SystemExit(msg)
for manifest in [r/'SHA256SUMS',d/'SHA256SUMS']:
    for line in read(manifest).splitlines():
        h,n=line.split("  ",1)
        p=(manifest.parent/n).resolve()
        check(p.is_relative_to(manifest.parent) and hashlib.sha256(p.read_bytes()).hexdigest()==h,n)
ix=json.loads(read(d/'PeriodIndex.json'))
mods=read(d/'modules.txt').split()
cfg=tomllib.loads(read(d/'lakefile.toml'))
check(len(mods)==len(set(mods))==337 and list(ix)==mods[322:] and
      mods==cfg['defaultTargets']==[k['name'] for k in cfg['lean_lib']],'module order')
reports=read(d/'PeriodAudit.txt')
want=[]
for m,items in ix.items():
    s=read(d/(m+'.lean'))
    check(not re.search(r'\b(sorry|admit|unsafe|native_decide|axiom|partial|sorryAx)\b',s),m)
    for dep in re.findall(r'^import\s+(\w+)',s,re.M):
        if dep in mods:check(mods.index(dep)<mods.index(m),m+' import '+dep)
    check([sym.split('.')[-1] for sym in items]==re.findall(r'^theorem\s+(\w+)',s,re.M),m+' index')
    for name,ln in items.items():
        check(s.splitlines()[ln-1].split()[:2]==['theorem',name.split('.')[-1]],name+' location')
        check(s.count('#print axioms '+name+'\n')==1,name+' request')
        check(reports.count("'"+name+"' depends on axioms: [propext, Classical.choice, Quot.sound]")==1,name+' axioms')
        want.append([m+'.lean',str(ln),name])
rows=list(csv.reader(read(r/'PeriodIndex.csv').splitlines()))[1:]
check([row[-3:] for row in rows]==want and len(want)==109,'theorem list')
links=re.findall(r'\[.([A-Za-z_0-9]+).\]\(lean/(Period\w+\.lean)#L(\d+)\)',read(r/'Periods_zh.md'))
for name,fn,n in links:
    check(any([fn,n]==item[:2] and item[2].endswith('.'+name) for item in want),name+' report link')
check(len(links)>=15,'too few theorem links')
for lang in ('zh','en'):
    s=read(r/('Yu_CTC_Physical_Review_'+lang+'.tex'))
    fig=s.split(r'\label{fig:periods}')[0].rsplit(r'\begin{tikzpicture}',1)[1].split(r'\end{tikzpicture}')[0]
    check(r'\tau/\pi' in fig,lang+' axis')
    ticks=re.findall(r'\\foreach \\i in \{([0-9,.]+)\}',fig)
    def expand(t):
        return list(range(7)) if t=='0,...,6' else [int(i) for i in t.split(',')]
    check([expand(t) for t in ticks]==[list(range(7))]+[list(range(0,7,q)) for q in (1,2,3)],lang+' ticks')
    check(all(t in fig for t in [r'\fill[accent] (\i,2) circle',r'\i,1) rectangle',r'shift={(\i,0)}',r'\fill[warm]']),lang+' markers')
    check(all(r'\label{'+key+'}' in s for key in ['sec:clock','sec:rotation','sec:frames','sec:qperiod','sec:gavassino']),lang+' section')
log=read(d/'PeriodReplay.txt')
check("No project module or declaration in the starting environment." in log and
      "Replayed 337 modules (through PeriodCommutant)." in log and
      "Kernel replay passed for " in log and "sorryAx" not in log,"replay log")
print(f"Verified {len(mods)} targets, {len(want)} named theorems, {len(links)} report links and both Figure 1 tick lists.")
