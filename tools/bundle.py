"""Prepare the complete Lean replay, including the exact declaration to check."""
import argparse,base64,hashlib,json,lzma,os,re,subprocess,sys,time
from pathlib import Path
from project_replay import hash_file,hash_bytes,object_name,dependencies,verify,library_snapshot
base=Path(__file__).resolve().parents[1]
formal=base/'formal'
integer_goal='''∀ (v : Fin 9 → ℕ), (∀ i, 0 < v i) → Function.Injective v →
  (∀ i j k, i ≠ j → i ≠ k → j ≠ k → v i + v j ≠ v k) →
  ∃ i, ∃ j : ℕ, j < v i ∧ ∀ h,
    let q := 9 * v i
    let r := (v h * (9*j+1)) % q
    q ≤ min r (q - r) * 9'''
targets={
 'nine-proof': ('Nine','@Nine.nine_runners',
    '''∀ (v : Fin 9 → ℕ), (∀ i, 0 < v i) → Function.Injective v →
  (∀ i j k, i ≠ j → i ≠ k → j ≠ k → v i + v j ≠ v k) →
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ i,
    (1 : ℝ) / 9 ≤ dist ((((v i : ℝ) * t) : UnitAddCircle)) 0''',
    ['Nine.answer','Nine.nine_runners','Nine.nine_speeds','Nine.rational_witness','Nine.arithmetic','Nine.earliest_time'],
    (base/'question.md').read_text(encoding='utf-8')+'\n\nAffirmative, with a strictly positive time less than one.')
}
def cmd(*args,stdin=None):
    return subprocess.check_output(args,cwd=formal,input=stdin,text=True,encoding='utf-8').strip()
def collect(entry):
    files={}
    def go(mod):
        if mod.startswith(('Mathlib.','Std.')) or mod in files:return
        file=formal/object_name(mod).with_suffix('.lean')
        data=file.read_text(encoding='utf-8')
        deny=r'\b(sorry|admit|axiom|native_decide|ofReduceBool|unsafe|extern|opaque|run_tac|implemented_by|elab_rules|syntax|macro_rules)\b'
        if re.search(deny,data):raise ValueError(f'Inspect {file} for excluded declarations')
        files[mod]=data
        for dep in sorted(dependencies(data)):go(dep)
    go(entry)
    return files
def prepare(name,workers,*,pin_libraries=False):
    entry,term,goal,extra,description=targets[name]
    files=collect(entry)
    raw=json.dumps(files,separators=(',',':'),sort_keys=True,ensure_ascii=False).encode()
    archive=base64.b85encode(lzma.compress(raw,preset=6)).decode()
    artifact=dict(format='Canonical UTF-8 JSON mapping module names to sources, compressed with XZ and encoded with Base85',
                  source_sha256=hash_bytes(raw),entry=entry,source_xz_b85=archive)
    pin=hash_bytes(json.dumps(artifact,separators=(',',':'),sort_keys=True).encode())
    lean=Path(cmd('elan','which','lean')).resolve()
    package_root=(formal/'.lake/packages').resolve()
    roots=[str((formal/p).resolve()) for p in cmd('lake','env','printenv','LEAN_PATH').split(os.pathsep)
           if package_root in (formal/p).resolve().parents]
    if not roots:raise ValueError('Missing dependency search path')
    mathlib=formal/'.lake/packages/mathlib'
    rev=cmd('git','-C',mathlib,'rev-parse','HEAD')
    if rev!='d13f23b723b8a846827a245b89c10fc7d3f11612':raise ValueError('Unexpected library revision')
    manifest=json.loads((formal/'lake-manifest.json').read_bytes())
    if [p['rev'] for p in manifest['packages'] if p['name']=='mathlib']!=[rev]:
        raise ValueError('Mathlib version differs from the manifest')
    version=cmd(lean,'--version')
    if not version.startswith('Lean (version 4.34.1,'):raise ValueError('Unexpected Lean version')
    identity={str(p):hash_file(p) for p in [lean,formal/'lake-manifest.json',
        *sorted((lean.parent.parent/'lib/lean').glob('libleanshared*.dylib')),
        *sorted((lean.parent.parent/'lib/lean').glob('libleanshared*.so'))]}
    cfg=dict(id=name,entry=entry,version=version,mathlib=rev,identities=identity,
       goal=goal,term=term,statement=description+'\n\nLean 4.34.1 proposition\n'+goal,extra=extra,
       lean=str(lean),deps=roots,count=len(files),pin=pin,src=hash_bytes(raw),workers=workers)
    if name=='nine-proof':
        cfg['additional']=[('NineHarnessArithmetic',integer_goal,'fun v hp hd hs => Nine.arithmetic v ⟨hp,hd,hs⟩')]
    if pin_libraries:cfg['libraries']=library_snapshot(lean,roots)
    claim=dict(id=name,mode='external',parent='root',statement=cfg['statement'],parameters={})
    result=dict(kind='proof',summary=description,artifact=artifact)
    req=dict(claim=claim,result=result)
    print(f'{name} has {len(files)} modules, {len(raw)} bytes, {len(archive)} encoded. SHA-256 {hash_bytes(raw)}',flush=True)
    return req,cfg


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--workers', type=int, default=3, choices=range(1, 11))
    args = parser.parse_args()
    req, cfg = prepare('nine-proof', args.workers, pin_libraries=True)
    start = time.monotonic()
    def progress(name):
        print(round(time.monotonic() - start, 1), name, flush=True)
    ok, detail = verify(req, cfg, progress)
    print(detail, flush=True)
    if not ok:
        sys.exit(1)


if __name__ == '__main__':
    main()
