"""Check the small Lean examples independently of the theorem search.

Pass --full after building the main Nine library to verify the unconditional
connection of the rational solver to the nine-speed theorem as well.
"""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
FORMAL = ROOT / 'formal'
EXAMPLES = ROOT / 'examples'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full', action='store_true')
    args = parser.parse_args()
    subprocess.run(['lake', 'build', 'Nine.Applications.FirstTime', 'Nine.Compute.Fast'],
                   cwd=FORMAL, check=True)
    paths = subprocess.check_output(['lake','env','printenv','LEAN_PATH'],
                                    cwd=FORMAL,text=True).strip()
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_PATH=tmp+os.pathsep+paths)

        def lean(*cmd, capture=False):
            completed = subprocess.run(['lean',*map(str,cmd)], cwd=FORMAL, env=env,
                                       text=True, capture_output=True)
            if completed.returncode or 'sorryAx' in completed.stdout or 'sorry' in completed.stderr:
                raise RuntimeError(completed.stdout+completed.stderr)
            if capture:
                return completed.stdout.strip()
            print(completed.stdout, end='', flush=True)

        lean('-R',EXAMPLES,'-o',Path(tmp)/'Example.olean',EXAMPLES/'Example.lean')
        lean(EXAMPLES/'PairPruning.lean')
        lean(EXAMPLES/'FirstTimeSample.lean')
        if args.full:
            lean(EXAMPLES/'FirstNine.lean')
        for inputs, expected in [
                ([5,9,10,20,24,26,27,38,41],'5/171'),
                ([2**i for i in range(9)],'1/9'),
                (list(range(1,10)), 'Notimegivessimultaneousclearanceof1/9.')]:
            got = lean('--run',EXAMPLES/'RunTime.lean',*inputs,capture=True)
            print(inputs,got,flush=True)
            if got.replace(' ','') != expected:
                raise ValueError('unexpected output '+got)
    print('Lean example checks passed.')


if __name__ == '__main__':
    main()
