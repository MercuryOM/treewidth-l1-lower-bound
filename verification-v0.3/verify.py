"""Run with Python 3.11+, pinned Lean binaries on PATH, and a built Mathlib package cache."""
import argparse,hashlib,json,os,re,shutil,subprocess as sp,tempfile
from pathlib import Path
from graphlib import TopologicalSorter
root=Path(__file__).resolve().parent
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def require(v,msg):
    if not v: raise RuntimeError(msg)
def run(*args,**kw): return sp.check_output(args,**kw).decode('utf8').strip()
ap=argparse.ArgumentParser()
ap.add_argument('packages',type=Path,help='Path to a populated .lake/packages directory')
ap.add_argument('--check-only',action='store_true',help='Only check inputs, dependencies and import order')
a=ap.parse_args()
for line in (root/'SHA256SUMS').read_text().splitlines():
    h,n=line.split('  ',1)
    require(sha(root/n)==h,n)
lock=json.loads((root/'lock.json').read_text())
require(lock['commit'] in run('lean','--version'),'Lean version mismatch')
libs=[]
for n,h in lock['pkgs'].items():
    p=a.packages.resolve()/n
    require(run('git','-C',p,'rev-parse','HEAD')==h,n)
    libs.append(p/'.lake/build/lib/lean')
    if n=='mathlib': require(libs[-1].is_dir(),'missing Mathlib build')
files={p.stem:p for p in root.glob('*.lean')}
graph={n:[i for i in re.findall(r'^\s*import[ \t]+(\S+)',p.read_text('utf-8-sig'),re.M) if i in files] for n,p in files.items()}
order=list(TopologicalSorter(graph).static_order())
roots=re.findall(r'^#print axioms (\S+)',files[lock['audit']].read_text('utf-8-sig'),re.M)
require(len(set(roots))==lock['count'],'target count mismatch')
print(len(order),'modules;',len(roots),'main targets')
if a.check_only: raise SystemExit
with tempfile.TemporaryDirectory(prefix='lean-recheck-') as tmp:
    w=Path(tmp)
    os.environ.update(LEAN_PATH=os.pathsep.join(map(str,[w]+libs)),LEAN_NUM_THREADS='1')
    for n in order:
        shutil.copyfile(files[n],w/files[n].name)
        print(n,flush=True)
        log=run('lean','-j1','-s65536','-DmaxRecDepth=16384','-DautoImplicit=false',*lock['flags'],'-o',n+'.olean',n+'.lean',cwd=w)
        if n==lock['audit']:
            found=dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",log))
            for label in re.findall(r"'([^']+)' does not depend on any axioms",log): found[label]=''
            require(set(found)==set(roots),'target names')
            require(all(set(v.split(', '))<={'','propext','Classical.choice','Quot.sound'} for v in found.values()),'axioms')
    for module,names in [(lock['main'],roots),(lock['extra'],lock['extraNames'])]:
        out=w/'proof.jsonl'
        with out.open('wb') as stream: sp.check_call(['leanexport',module,'--',*names],cwd=w,stdout=stream)
        print(module,'export SHA256',sha(out),flush=True)
        for tool in ['leanchecker','leanchecker-paranoid']: sp.check_call([tool,'--silent','--from-export',out.name],cwd=w)

