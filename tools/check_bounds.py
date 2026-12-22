"""Recompute the bounds and tabulate the independent census with exact integers.

Run with Python 3.9 or later. The Lean files prove the same inequalities
without depending on this script. No new sieve jobs are started here.
"""
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from math import ceil, gcd, isqrt, prod
import hashlib, json, re

ROOT = Path(__file__).resolve().parents[1]
CENSUS = ROOT / 'sieve/census'


def goal(k):
    return Fraction(2, 17) if k == 8 else Fraction(1, 9 if k == 9 else k+1)


def moduli(k):
    stem = 'Compact' if k >= 7 else 'Reduced'
    file = ROOT / f'formal/Nine/Data/{stem}.lean'
    row = re.search(r'\| ' + str(k) + r' => \[([^\]]+)\]', file.read_text())
    if not row:
        raise ValueError(f'Missing row {k}')
    return list(map(int, row[1].split(',')))


def check(flag, message):
    if not flag:
        raise ValueError(message)


def table(k):
    R = ceil(1 / (2 * (goal(k-1) - goal(k))))
    gaps = [4 * (goal(k-r) - goal(k))**2 for r in range(k)]
    increments = [b-a for a,b in zip(gaps,gaps[1:])]
    check(all(b>a and 3*b>=7*a for a,b in zip(gaps,gaps[1:])), 'invalid gap ratio')
    A = 1 / prod(increments)
    ps = moduli(k)
    check(all(p > 1 for p in ps) and all(gcd(a,b) == 1 for a,b in combinations(ps,2)),
          'invalid or overlapping moduli')
    check(all(p * goal(k) <= 1 or all(p%d for d in range(2,isqrt(p)+1)) for p in ps),
          'nondirect composite modulus')
    height = R**(k-1)
    if k <= 6:
        limit_sq = Fraction(height**k, k)**2
    else:
        limit_sq = (A / k)**k
    check(limit_sq < prod(ps)**2, 'insufficient product of moduli')

    # Reconstruct the separate prime list for the C++ calculation.
    primes = []
    for p in range(11,601):
        if all(p%d for d in range(2,isqrt(p)+1)):
            primes.append(p)
            if prod(primes)>height**k:
                break
    check(prod(primes) > height**k, 'insufficient prime list')
    nrows = visits = depth = 0
    for p in primes:
        r = json.loads((CENSUS / f'{k}_{p:03d}.json').read_text())
        check(r['k']==k and r['p']==p and ' leaves=0 ' in r['lifts'], 'incomplete census')
        counts = list(map(int, re.findall(r' (\d+)/', r['lifts'])))
        check(len(counts)>0 and len(counts)<=17, 'bad depth')
        nrows += r['count']
        visits += sum(counts)
        depth = max(depth, len(counts)-1)
    return dict(k=k, goal=str(goal(k)), R=R, energy=str(A), max_speed=isqrt(int(A)),
                moduli=ps, product=prod(ps), squared_limit=str(limit_sq),
                direct=[p for p in ps if p*goal(k)<=1],
                independent_census=dict(prime_count=len(primes), largest=primes[-1],
                                         supports=nrows, lift_visits=visits, max_depth=depth))


def main():
    metadata = json.loads((CENSUS/'config.json').read_text())
    for path, digest in metadata['sources'].items():
        check(hashlib.sha256((CENSUS.parent/path).read_bytes()).hexdigest()==digest,
              'census source digest mismatch')
    rows = [table(k) for k in range(3,10)]
    check(sum(r['independent_census']['prime_count'] for r in rows)==206, 'job count')
    print(json.dumps(rows, indent=2))


if __name__ == '__main__':
    main()
