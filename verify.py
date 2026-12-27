"""Run the finite and numerical checks in the Shared Records supplement."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import math
import os
from pathlib import Path
import subprocess
import sys
from zipfile import ZipFile

root=Path(__file__).resolve().parent
runs=("turnover_run","bounds_pair","time_bonds","critical_rank","records",
      "turnover","selection","group_loads","twins","majority_memory",
      "prediction","simultaneous","contexts","probe","history_check","interpolation")


def expect(a,b,key):
    if isinstance(a,dict):
        assert type(b) is dict and set(a)==set(b),key
        for k in a:
            expect(a[k],b[k],key+'.'+k)
    elif isinstance(a,list):
        assert type(b) is list and len(a)==len(b),key
        for i,(x,y) in enumerate(zip(a,b)):
            expect(x,y,f"{key}[{i}]")
    elif isinstance(a,float):
        # Exact inequalities are asserted in the corresponding scripts.
        # Allow for small platform variation in displayed floating-point data.
        assert math.isclose(a,b,abs_tol=2e-9,rel_tol=3e-7),(key,a,b)
    else:
        assert a==b and type(a) is type(b),(key,a,b)


def run(name):
    path=root/'tests'/(name+'.py')
    command=[sys.executable,'-B',str(path)]
    if name=='twins':
        command.append('--lp')
    env=dict(os.environ,OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',
             MKL_NUM_THREADS='1',PYTHONHASHSEED='0')
    data=subprocess.check_output(command,cwd=root,env=env)
    actual=json.loads(data)
    expected=json.loads((root/'results'/(name+'.json')).read_text())
    expect(expected,actual,name)
    print(f"  PASS  {name}",flush=True)


def integrity():
    path=root/'SHA256SUMS'
    members=set()
    for line in path.read_text(encoding='utf-8').splitlines():
        digest,rel=line.split('  ',1)
        if rel in members or Path(rel).is_absolute() or '..' in Path(rel).parts:
            raise ValueError(f"Invalid or repeated filename in manifest: {rel}")
        members.add(rel)
        if sha256((root/rel).read_bytes()).hexdigest()!=digest:
            raise ValueError(f"Checksum mismatch in {rel}")
    required={'README.md','EXPLAINED.md','RESEARCH-NOTES.md','VERIFICATION.md',
              'Shared-Records.pdf','Shared-Records-Preprint.pdf','Shared-Records-source.zip',
              'verify.py','requirements.txt','Makefile','lean/Audit.lean',
              'lean/lean-toolchain','lean/lake-manifest.json','lean/lakefile.toml',
              'paper/project.tex','paper/records.tex','results/lean-axioms.txt'}
    required.update('tests/'+name+'.py' for name in runs)
    required.update('results/'+name+'.json' for name in runs)
    if not required <= members:
        raise ValueError(f"Incomplete manifest: {sorted(required-members)}")
    papers={Path(f).name for f in members if f.startswith('paper/') and f.endswith('.tex')}
    papers.remove('project.tex')
    with ZipFile(root/'Shared-Records-source.zip') as zf:
        if sorted(zf.namelist())!=sorted(papers):
            raise ValueError("Unexpected source archive contents")
        for name in papers:
            if zf.read(name)!=(root/'paper'/name).read_bytes():
                raise ValueError(f"Source differs from paper/{name}")
    print("  PASS  distributed file checksums and matching LaTeX archive",flush=True)


def main():
    if not __debug__ or os.environ.get('PYTHONOPTIMIZE'):
        raise RuntimeError("Run with Python assertions enabled.")
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--jobs',type=int,default=1)
    ap.add_argument('--skip-integrity',action='store_true',
                    help='Allow local edits after extraction')
    ap.add_argument('--only',choices=runs,nargs='+')
    ap.add_argument('--integrity-only',action='store_true')
    args=ap.parse_args()
    if not args.skip_integrity:
        integrity()
    if not args.integrity_only:
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            list(pool.map(run,args.only or runs))
        print('All requested computational checks passed.')
        print('Lean and LaTeX have separate build commands in VERIFICATION.md.')


if __name__=="__main__":
    main()
