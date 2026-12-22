"""Recreate generated Lean sources in a temporary folder and compare bytes.

The compiler and cost estimator only choose subdivisions. They are optional
for checking the proof, which already contains all generated sources.
"""
import hashlib
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
INPUTS = ['tools/'+name for name in ('assemble.py','cost.py','generate_cases.py','parts.py',
                                      'pick_tables.py','seven.py','split_cost.cpp')] + [
    'sieve/lifts.cpp','formal/Nine/Data/Compact.lean','formal/Nine/Data/Reduced.lean']


def main():
    with tempfile.TemporaryDirectory() as tmp:
        tree=Path(tmp)
        for f in INPUTS:
            (tree/f).parent.mkdir(parents=True,exist_ok=True)
            shutil.copy2(ROOT/f,tree/f)
        for d in ['formal/.lake','formal/Nine/Certificates','formal/Nine/Compute','formal/Nine/Proof']:
            (tree/d).mkdir(parents=True)
        for args in [('pick_tables.py',),('generate_cases.py',),('seven.py',),
                     ('cost.py',),('cost.py','--nine'),('parts.py','8'),('parts.py','9'),
                     ('assemble.py',)]:
            subprocess.run([sys.executable,'-B','tools/'+args[0],*args[1:]],cwd=tree,check=True)
        outputs=sorted(p.relative_to(tree) for p in (tree/'formal/Nine').rglob('*.lean')
                       if str(p.relative_to(tree)) not in INPUTS)
        differences = [str(p) for p in outputs if (tree/p).read_bytes()!=(ROOT/p).read_bytes()]
        if differences or len(outputs)!=66:
            raise ValueError(f'Output count {len(outputs)}. Differences {differences}')
        h=hashlib.sha256()
        for p in outputs:
            h.update(str(p).encode('utf-8')+b'\0'+hashlib.sha256((tree/p).read_bytes()).digest())
        print(f'Matched {len(outputs)} generated Lean files. Digest {h.hexdigest()}')


if __name__=='__main__':
    main()
