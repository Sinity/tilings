"""Build once in a temporary directory, run the exact row bound and validate drawings."""
from pathlib import Path
import tempfile,subprocess,sys,os
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
from stack import A,witness,search
if not __debug__:
    raise SystemExit("Run without -O so that verification is enabled")
assert len(A)==62
with tempfile.TemporaryDirectory(dir=here) as d:
    env=dict(os.environ,TMPDIR=d)
    exe=d+'/check'
    subprocess.run(['c++','-std=c++17','-O3','-Wall','-Wextra',str(here/'stack.cc'),'-o',exe],check=True,env=env)
    p=subprocess.run([exe,'125000000'],input=' '.join(map(str,A[1:])),check=True,text=True,capture_output=True,timeout=42,env=env)
lines=p.stdout.splitlines()
states=0
for i,line in enumerate(lines,1):
    w,h,c,state,*coords=line.split()
    assert int(w)==i
    states+=int(c)
    pairs=[tuple(map(int,x.split(','))) for x in coords]
    assert pairs and witness(i,pairs)==int(h)
    assert (state!='exact' or int(h)==A[i]) and (state!='higher' or int(h)>A[i])
    if i<=17:
        _,reference,_,complete=search(i,A,200000)
        assert complete and reference==int(h)
    if i%10==0 or i==len(lines):print(line[:230])
print('Nodes',states)
assert len(lines)==61
assert (here/'stacks.txt').read_text()==p.stdout

