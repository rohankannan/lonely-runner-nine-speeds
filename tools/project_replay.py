"""Pinned, fail-closed checker for a compressed Lean source tree.
The driver supplies the compiler, library paths and hashes for the local run.
No project object files are imported from an earlier build.
"""
from pathlib import Path
import base64, concurrent.futures as futures, hashlib, json, lzma, os, re, subprocess, sys, tempfile

def hash_bytes(x):
    return hashlib.sha256(x).hexdigest()

def hash_file(path):
    digest=hashlib.sha256()
    with open(path,'rb') as file:
        for block in iter(lambda:file.read(1024*1024),b''):
            digest.update(block)
    return digest.hexdigest()

def object_snapshot(roots):
    """Commit to object bytes and their positions in the ordered search path."""
    suffixes=('.olean','.olean.private','.olean.server','.ir')
    rows=[]
    size=0
    for idx,directory in enumerate(roots):
        root=Path(directory)
        # Lake can include the empty output directory of an unused package.
        if not root.exists():continue
        for directory,_,files in os.walk(root,onerror=raise_walk_error):
            for name in files:
                if name.endswith(suffixes):
                    p=Path(directory)/name
                    size+=p.stat().st_size
                    rows.append((idx,p.relative_to(root).as_posix(),hash_file(p)))
    if not rows:raise ValueError('No compiled objects in the search path')
    digest=hash_bytes(json.dumps(sorted(rows),separators=(',',':')).encode())
    return dict(roots=len(roots),files=len(rows),bytes=size,sha256=digest)

def raise_walk_error(error):
    raise error

def library_snapshot(lean,deps):
    return object_snapshot([*deps,Path(lean).parent.parent/'lib/lean'])

def dependencies(source):
    return set(re.findall(r'^import ([A-Za-z0-9_.]+)\s*$',source,flags=re.M))

def object_name(m):
    if not re.fullmatch(r'Nine(?:\.[A-Za-z0-9_]+)*',m):
        raise ValueError('Unexpected module name')
    return Path(*m.split('.'))

def dispatch(todo,run,weight,workers):
    # Favor long-running arithmetic certificates when prerequisites are ready.
    # At most two simultaneous processes loading analytical dependencies.
    active,done={},set()
    with futures.ThreadPoolExecutor(max_workers=workers) as pool:
        while todo or active:
            ready=[m for m,deps in todo.items() if deps.issubset(done)]
            big=sum(1 for m in active.values() if weight[m][0])
            for m in sorted(ready,key=lambda m:weight[m][1],reverse=True):
                if len(active)>=workers:break
                if weight[m][0] and big>=2:continue
                big+=int(weight[m][0])
                del todo[m]
                active[pool.submit(run,m)]=m
            if not active:raise ValueError('Cyclic or missing module dependency')
            for job in futures.wait(active,return_when=futures.FIRST_COMPLETED).done:
                m=active.pop(job)
                job.result()
                done.add(m)
    return done

def rebuild(files,cfg,base,progress=None):
    arch=cfg['entry']
    todo={}
    weights={}
    for mod,source in files.items():
        path=base/object_name(mod).with_suffix('.lean')
        path.parent.mkdir(parents=True,exist_ok=True)
        path.write_text(source,encoding='utf-8')
        imports=dependencies(source)
        todo[mod]={m for m in imports if not m.startswith(('Mathlib.','Std.'))}
        if todo[mod]-files.keys():raise ValueError('Missing input to '+mod)
        core=mod.startswith(('Nine.Compute.','Nine.Certificates.Row','Nine.Certificates.Eight.','Nine.Certificates.Ninth.'))
        weights[mod]=(not core,100_000_000 if mod.startswith('Nine.Compute.') else len(source))
    if arch not in todo:raise ValueError('Missing target')
    if any((Path(p)/'Nine.olean').exists() or (Path(p)/'Nine').exists() for p in cfg['deps']):
        raise ValueError('A dependency directory contains project objects')
    env={'LEAN_PATH':os.pathsep.join([str(base)]+cfg['deps']),'HOME':str(base),'TMPDIR':str(base),'PATH':os.defpath}
    def invoke(args,src=None):
        proc=subprocess.run([cfg['lean'],'-j1','--json',*map(str,args)],cwd=base,env=env,
                            capture_output=True,text=True,input=src)
        if proc.returncode!=0:
            raise RuntimeError(f'{args}: Lean exited with code {proc.returncode} '+(proc.stdout+proc.stderr)[-1040:])
        infos=[]
        for line in proc.stdout.splitlines():
            msg=json.loads(line)
            severity=msg.get('severity')
            if severity=='error' or (severity=='warning' and 'sorry' in msg.get('data','')):
                raise ValueError(str(msg)[:850])
            if severity=='information':infos.append(msg['data'])
        return infos
    def run(m):
        stem=object_name(m)
        dest=stem.with_suffix('.olean')
        if (base/dest).exists():raise ValueError('Unexpected prior object')
        invoke(['-o',dest,stem.with_suffix('.lean')])
        if not (base/dest).is_file():raise ValueError('Missing object')
        if progress:progress(m)
    done=dispatch(todo,run,weights,cfg['workers'])
    if done!=files.keys():raise ValueError('Incomplete rebuild')
    probes=[('NineHarnessCertificate',cfg['goal'],cfg['term']),*cfg.get('additional',[])]
    names=[name for name,_,_ in probes]+cfg['extra']
    probe=('import '+arch+'\nset_option autoImplicit false\n'+
           ''.join('theorem '+name+' : (\n'+goal+'\n) := '+term+'\n' for name,goal,term in probes)+
           ''.join('#print axioms '+n+'\n' for n in names))
    info=invoke(['--stdin'],probe)
    found={}
    for s in info:
        mo=re.fullmatch(r"'([A-Za-z0-9_.]+)' depends on axioms: \[([^\[\]]+)\]",s)
        if not mo:raise ValueError('Unrecognized diagnostic '+s[:200])
        n=mo.group(1)
        if n in found:raise ValueError('Ambiguous axiom report')
        found[n]=sorted(z.strip() for z in mo.group(2).split(','))
    if set(found)!=set(names):raise ValueError('Axiom report missing')
    for name,used in found.items():
        if set(used)-{'Classical.choice','Quot.sound','propext'}:
            raise ValueError('Unexpected axiom dependency of '+name+': '+str(used))
    return found

def verify(req,cfg,progress=None):
    c,r=req['claim'],req['result']
    if (c.get('mode'),c.get('id'),c.get('parent'),c.get('statement'))!=('external',cfg['id'],'root',cfg['statement']):
        return False,'Claim mismatch'
    if any(c.get(x) for x in ('parameters','context','witnesses')) or req.get('premises') or r.get('premises') or r.get('bindings'):
        return False,'Unexpected assumptions'
    if r.get('kind')!='proof':return False,'Expected a proof'
    a=r.get('artifact')
    if not isinstance(a,dict) or hash_bytes(json.dumps(a,sort_keys=True,separators=(',',':')).encode())!=cfg['pin']:
        return False,'Candidate differs from the pinned source archive'
    raw=lzma.decompress(base64.b85decode(a['source_xz_b85']))
    if hash_bytes(raw)!=cfg['src']:return False,'Source tree hash mismatch'
    files=json.loads(raw)
    if len(files)!=cfg['count']:return False,'Source module count mismatch'
    for p,digest in cfg['identities'].items():
        if hash_file(p)!=digest:raise RuntimeError('Compiler or library changed: '+p)
    def check_libraries():
        if 'libraries' in cfg and library_snapshot(cfg['lean'],cfg['deps'])!=cfg['libraries']:
            raise RuntimeError('External library objects changed')
    check_libraries()
    with tempfile.TemporaryDirectory() as tmp:
        found=rebuild(files,cfg,Path(tmp),progress)
    check_libraries()
    libraries=('External object snapshot SHA-256 '+cfg['libraries']['sha256']+'. ') if 'libraries' in cfg else ''
    return True,(f"Clean compilation of {len(files)} project modules from the supplied archive. No project object cache. "
       f"{cfg['version']}, Mathlib {cfg['mathlib']}. Source tree SHA-256 {cfg['src']}. "
       f"{libraries}Checked terms and transitive axioms {json.dumps(found,sort_keys=True)}.")
