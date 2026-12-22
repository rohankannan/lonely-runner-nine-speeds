#!/usr/bin/env python3
"""Find the earliest simultaneous clearance, using integer comparisons only.

Example:
    python3 tools/witness.py 1 2 4 8 16 32 64 128 256
    python3 tools/witness.py --lean 1 2 4 8 16 32 64 128 256
The second command prints a Lean certificate for this instance to stdout.
"""
import argparse
import math
from fractions import Fraction
from itertools import combinations


def validate(speeds):
    if len(speeds) != 9 or any(type(v) is not int or v <= 0 for v in speeds):
        raise ValueError("give exactly nine positive integer speeds")
    if len(set(speeds)) != 9:
        raise ValueError("the speeds must be distinct")
    for x, y in combinations(speeds, 2):
        if x + y in speeds:
            raise ValueError(f"{x} + {y} = {x + y} violates the hypothesis")


def search(speeds):
    """For any nonempty tuple of positive speeds, return the first time, or None.

    Every jump goes to the end of an open forbidden interval containing
    the current time. Until that endpoint at least one runner is too close.
    There are at most sum(speeds) different entering endpoints before 1.
    """
    a, q = 0, 1
    while a < q:
        b, r = a, q
        for v in speeds:
            lap, residue = divmod(v * a, q)
            if q <= 9 * residue <= 8 * q:
                continue
            if 9 * residue > 8 * q:
                lap += 1
            new_b, new_r = 9 * lap + 1, 9 * v
            if new_b * r > b * new_r:
                b, r = new_b, new_r
        if a == b and q == r:
            return Fraction(a, q)
        a, q = b, r
    return None


def earliest(speeds):
    speeds = tuple(speeds)
    validate(speeds)
    # A common divisor only rescales the first time.
    d = math.gcd(*speeds)
    result = search(tuple(v // d for v in speeds))
    if result is None:
        raise RuntimeError("No witness for an admissible tuple. Check the implementation.")
    t = result / d
    if not (0 < t < 1 and all(1 <= 9 * ((t * v) % 1) <= 8 for v in speeds)):
        raise RuntimeError("Internal error in the integer witness check")
    return t


def lean_certificate(speeds, time):
    """Check just the assumptions and the stated time, independently of the sieve."""
    cases = "\n".join(f"  | {i} => {v}" for i, v in enumerate(speeds[:-1]))
    a, q = time.numerator, time.denominator
    return f"""import Nine.Helpers.Endpoints

namespace NineExample

def speeds (i : Fin 9) : ℕ :=
  match i.val with
{cases}
  | _ => {speeds[-1]}

theorem admissible : Nine.Admissible speeds := by
  unfold Nine.Admissible Function.Injective
  decide +kernel

theorem clearance : Nine.Good speeds (({a} : ℝ) / {q}) := by
  have h : Nine.Grid speeds {a} {q} := by
    unfold Nine.Grid
    decide +kernel
  simpa only [Nat.cast_ofNat, Nat.cast_one] using (Nine.good_div_iff (by decide : 0 < {q})).mpr h

#print axioms NineExample.admissible
#print axioms NineExample.clearance

end NineExample
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("speeds", type=int, nargs=9)
    parser.add_argument("--lean", action="store_true", help="emit Lean source for a single instance")
    args = parser.parse_args()
    try:
        time = earliest(args.speeds)
    except ValueError as exc:
        parser.error(str(exc))
    if args.lean:
        print(lean_certificate(args.speeds, time), end="")
        return
    print(f"Earliest time  {time}")
    print("Speed   Fraction of lap   Distance to start")
    for v in args.speeds:
        pos = (v * time) % 1
        print(f"{v:5}   {str(pos):>15}   {str(min(pos, 1-pos)):>17}")


if __name__ == "__main__":
    main()
