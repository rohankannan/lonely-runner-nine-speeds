"""Build the proof in bounded batches and audit the exact conclusion."""
import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
FORMAL = ROOT / 'formal'
PYTHON = [sys.executable, '-B']
STANDARD = {'propext','Classical.choice','Quot.sound'}
TARGETS = {'verified_question','verified_integer_form','Nine.answer','Nine.nine_runners',
           'Nine.nine_speeds','Nine.rational_witness','Nine.arithmetic','Nine.earliest_time'}
LTS_TARGETS = {'Nine.LeftToSolve.' + name for name in
               ('eight_modular', 'reduction_one', 'reduction_two')}


def run(*args, cwd=ROOT, capture=False):
    print('+', ' '.join(map(str,args)),flush=True)
    return subprocess.run([str(arg) for arg in args],cwd=cwd,check=True,text=True,
                          stdout=subprocess.PIPE if capture else None).stdout


def verify_audit(output, targets=TARGETS):
    found = {}
    for line in output.splitlines():
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]",line)
        if not m or m[1] in found:
            raise ValueError('unexpected Lean output '+line)
        found[m[1]] = sorted(s.strip() for s in m[2].split(','))
    if set(found) != targets or any(set(used)-STANDARD for used in found.values()):
        raise ValueError(f'axiom audit failed {found}')
    return found


def tests():
    bounds = json.loads(run(*PYTHON, 'tools/check_bounds.py',capture=True))
    if bounds != json.loads((ROOT/'audit/bounds.json').read_text()):
        raise ValueError('bounds or baseline counts changed')
    run(*PYTHON, '-m', 'unittest','discover','-s','tests','-v')


def records():
    """Match the packaged source, statement, receipt and replay without running Lean."""
    import base64
    import lzma
    from bundle import collect, targets
    from project_replay import hash_bytes, hash_file, object_name

    folder = ROOT / 'audit'
    receipt_id = 'f79ed4be94f98369c015731d99b70ae1be046bcc46095f31e01d5c032ab565a4'

    def require(ok, message):
        if not ok:
            raise ValueError(message)

    def read_object(name, digest):
        raw = (folder / (name + '.json')).read_bytes()
        require(hash_bytes(raw) == digest, 'wrong digest for ' + name)
        return json.loads(raw)

    receipt = read_object('receipt', receipt_id)
    claim = read_object('claim', receipt['claim'])
    result = read_object('result', receipt['result'])
    replay = json.loads((folder / 'replay.json').read_bytes())
    evidence = receipt['evidence']
    require(receipt['verdict'] == 'accepted' and not receipt['premises']
            and evidence['valid'] is True and evidence['status'] == 'verified'
            and claim['checker_sha256'] == receipt['actor'] == evidence['sha256'],
            'unverified receipt')
    require(replay['receipt'] == receipt_id and replay['matched'] is True
            and replay['recheck'] == evidence and not replay['changes']
            and replay['claim'] == claim['id'] == 'nine-proof',
            'clean replay does not match the receipt')

    entry, _, goal, _, description = targets['nine-proof']
    require(claim['statement'] == description + '\n\nLean 4.34.1 proposition\n' + goal
            and result['summary'] == description and result['kind'] == 'proof',
            'claim differs from the local question or Lean target')
    artifact = result['artifact']
    raw = lzma.decompress(base64.b85decode(artifact['source_xz_b85']))
    digest = hash_bytes(raw)
    files = collect(entry)
    canonical = json.dumps(files, sort_keys=True, ensure_ascii=False, separators=(',', ':')).encode()
    require(artifact['entry'] == entry and digest == artifact['source_sha256']
            and raw == canonical and len(files) == 152
            and 'Source tree SHA-256 ' + digest + '.' in evidence['detail'],
            'different source archive')
    for name, text in files.items():
        path = FORMAL / object_name(name).with_suffix('.lean')
        require(path.read_bytes() == text.encode(), 'changed source bytes in ' + str(path))

    manifest = FORMAL / 'lake-manifest.json'
    require(hash_file(manifest) == '8324b5849d0525495efb0b0565eae7db9e974b319d092ce2c2328dfca26d23bf'
            and (FORMAL / 'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.34.1',
            'different dependency manifest or Lean version')
    mathlib = next(p['rev'] for p in json.loads(manifest.read_bytes())['packages']
                   if p['name'] == 'mathlib')
    require('Mathlib ' + mathlib + '.' in evidence['detail'], 'different Mathlib revision')
    axioms = verify_audit((folder / 'axioms.txt').read_text())
    axioms['NineHarnessCertificate'] = axioms.pop('verified_question')
    axioms['NineHarnessArithmetic'] = axioms.pop('verified_integer_form')
    require(json.dumps(axioms, sort_keys=True) in evidence['detail'], 'different axiom report')
    print(f'{len(files)} Lean modules match the verified archive byte for byte.')
    print('Source SHA-256', digest)
    print('Statement, receipt, replay, pinned dependencies and axiom report agree.')
    print('Use ./check --fresh --workers 3 to recheck the mathematical proof in Lean.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--quick',action='store_true',help='check examples and arithmetic only')
    group.add_argument('--records',action='store_true',help='compare the sources with the saved verification records')
    group.add_argument('--fresh',action='store_true',help='check the original nine-speed proof with no project object cache')
    group.add_argument('--left-to-solve',action='store_true',
                       help='build the eight-speed proofs and check both Left to Solve corollaries')
    group.add_argument('--audit',action='store_true',help='check the statement and axiom set against an existing build')
    group.add_argument('--file',type=Path,help='check one file against an existing build')
    parser.add_argument('--workers', type=int, default=3, choices=range(1,11))
    args = parser.parse_args()
    question = (ROOT/'question.md').read_text(encoding='utf-8').strip()
    if question not in (FORMAL/'Nine.lean').read_text(encoding='utf-8'):
        raise ValueError("The statement in the entry point differs from question.md")
    if args.file:
        run('lake','env','lean',args.file.resolve(),cwd=FORMAL)
        return
    if args.records:
        records()
        return
    if args.fresh:
        run(*PYTHON,'tools/bundle.py','--workers',args.workers)
        return
    if args.quick:
        tests()
        run(*PYTHON,'tools/check_examples.py')
        return
    if not args.audit:
        # Prepare shared dependencies before concurrent Lake invocations.
        shared = ['Nine.Proof.Seven', 'Nine.Search.Parts']
        if not args.left_to_solve:
            shared.extend(['Nine.Search.NineLift', 'Nine.Proof.Conclusion'])
        run('lake','build',*shared,cwd=FORMAL)
        run(*PYTHON,'tools/build_parts.py','8','--workers',args.workers)
        if args.left_to_solve:
            run('lake','build','Nine.Applications.LeftToSolve',cwd=FORMAL)
            out = run('lake','env','lean','LeftToSolveAudit.lean',cwd=FORMAL,capture=True)
            print(out,end='',flush=True)
            actual = verify_audit(out, LTS_TARGETS)
            saved = verify_audit((ROOT/'audit/left-to-solve.txt').read_text(), LTS_TARGETS)
            if actual != saved:
                raise ValueError('Left to Solve axiom report changed')
            print('Lean checked both eight-speed corollaries and their transitive axioms.')
            return
        run('lake','build','Nine.Proof.Eight',cwd=FORMAL)
        run(*PYTHON,'tools/build_parts.py','9','--workers',args.workers)
        run('lake','build','Nine',cwd=FORMAL)
    out = run('lake','env','lean','Audit.lean',cwd=FORMAL,capture=True)
    print(out,end='',flush=True)
    verify_audit(out)
    if not args.audit:
        tests()
        run(*PYTHON,'tools/check_examples.py','--full')
    print('Verified the statement and checked the transitive axiom lists.')


if __name__ == '__main__':
    main()
