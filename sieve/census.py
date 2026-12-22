#!/usr/bin/env python3
"""Recompile and rerun all jobs in a NEW directory, with no cache.

Usage: python3 census.py 4 --output /a/new/directory
Without --output a fresh directory named rerun-* is used next to this script.
The computation here is external to the Lean kernel.
"""
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
import argparse, hashlib, json, math, os, subprocess, tempfile, time
BASE = Path(__file__).resolve().parent


def params(k):
    if k == 9:
        return 1, 9, 77
    if k == 8:
        return 2, 17, 68
    if 3 <= k <= 7:
        return 1, k+1, k*(k+1)//2
    raise ValueError(k)


def primes(k):
    _, _, scale = params(k)
    goal = scale**(k*(k-1))
    out, prod = [], 1
    for p in range(11, 601):
        if any(p % i == 0 for i in range(2, math.isqrt(p)+1)):
            continue
        out.append(p)
        prod *= p
        if prod > goal:
            return out
    raise RuntimeError("insufficient primes")


def build(path):
    sources = {}
    for name in ('roots', 'lifts'):
        source = BASE/(name+'.cpp')
        sources[source.name] = hashlib.sha256(source.read_bytes()).hexdigest()
        subprocess.run([os.getenv('CXX', 'clang++'), '-O3', '-std=c++20',
                        source, '-o', path/name], check=True)
    return sources


def run(path, k, p):
    a, b, scale = params(k)
    started = time.monotonic()
    r = subprocess.run([path/'roots', str(p), str(k), str(a), str(b)],
                       capture_output=True, check=True)
    s = subprocess.run([path/'lifts', str(k), str(a), str(b), str(scale), '16', '2'],
                       input=r.stdout, capture_output=True)
    if (s.returncode or s.stdout or not r.stdout or
            not r.stderr.startswith(f'{p} # '.encode()) or
            not s.stderr.startswith(f'{p} K={k} odd=2 '.encode()) or
            b' leaves=0 t=' not in s.stderr):
        raise RuntimeError((k, p, r.stderr, s.stderr, s.stdout[:4096]))
    stats = dict(k=k, p=p, count=r.stdout.count(b'\n'), sha=hashlib.sha256(r.stdout).hexdigest(),
                 roots=r.stderr.decode().strip(), lifts=s.stderr.decode().strip(),
                 seconds=round(time.monotonic()-started, 4))
    (path/('%d_%03d.json' % (k, p))).write_text(json.dumps(stats, indent=2)+'\n')
    return stats


def stable(record):
    """All job details except wall times. Preserve every count and support digest."""
    return [record['k'], record['p'], record['count'], record['sha'],
            record['roots'].rsplit(' ', 1)[0], record['lifts'].rsplit(' t=', 1)[0]]


def reference(path):
    return [stable(json.loads((path/('%d_%03d.json' % (k, p))).read_text()))
            for k in range(3, 10) for p in primes(k)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('workers', type=int, nargs='?', default=3)
    parser.add_argument('--output', type=Path)
    options = parser.parse_args()
    if options.output is None:
        path = Path(tempfile.mkdtemp(prefix='rerun-', dir=BASE))
    else:
        path = options.output.resolve()
        path.mkdir(parents=True, exist_ok=False)
    print('Output', path, flush=True)
    sources = build(path)
    jobs = [(k, p) for k in range(3, 10) for p in primes(k)]
    meta = {'sources':sources, 'primes':{k:primes(k) for k in range(3, 10)}}
    (path/'config.json').write_text(json.dumps(meta, indent=2)+'\n')
    with ThreadPoolExecutor(max_workers=options.workers) as pool:
        futures = [pool.submit(run, path, k, p)
                   for k,p in sorted(jobs, key=lambda z:-z[1]**(z[0]-2))]
        results = []
        for f in as_completed(futures):
            row = f.result()
            results.append(stable(row))
            print(row['k'], row['p'], row['count'], row['seconds'], flush=True)
    if sorted(results) != reference(path) or len(results) != 206:
        raise RuntimeError('incomplete or inconsistent results')
    if (BASE/'census').is_dir() and sorted(results) != reference(BASE/'census'):
        raise RuntimeError('results differ from the recorded run')
    print('Complete', len(jobs))


if __name__ == '__main__':
    main()
