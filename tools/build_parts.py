"""Build a bounded number of independent certificate modules at once.
A missing module, a failed build or a process failure fails the batch.
"""
from pathlib import Path
import subprocess,sys,time,concurrent.futures,argparse,hashlib,json
from parts import base,module,moduli
def build(k,p):
    m=module(k,p);src=base/(m.replace('.','/')+'.lean')
    sha=hashlib.sha256(src.read_bytes()).hexdigest()
    start=time.monotonic()
    log=base/f'.lake/parts/{k}_{p:03}.log'
    with log.open('w') as out:
        r=subprocess.run(['lake','build',m],cwd=base,stdout=out,stderr=subprocess.STDOUT)
    if r.returncode or 'Build completed successfully' not in log.read_text() or sha!=hashlib.sha256(src.read_bytes()).hexdigest():
        raise RuntimeError(str(log)+'\n'+log.read_text()[-1200:])
    return dict(module=m,seconds=round(time.monotonic()-start,2),sha256=sha)
def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('k',type=int,choices=[8,9]);a.add_argument('ps',nargs='*',type=int)
    a.add_argument('--workers',type=int,default=3)
    args=a.parse_args()
    (base/'.lake/parts').mkdir(exist_ok=True)
    ps=args.ps or [p for p in moduli(args.k) if p>10]
    failures=[]
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as pool:
        jobs={pool.submit(build,args.k,p):p for p in ps}
        for j in concurrent.futures.as_completed(jobs):
            try:print(json.dumps(j.result(),sort_keys=True),flush=True)
            except Exception as e:print('FAIL',jobs[j],e,flush=True);failures.append(jobs[j])
    if failures:sys.exit('Failed jobs: '+str(failures))
    print('Completed',len(ps),'modules.',flush=True)
if __name__=='__main__':main()
