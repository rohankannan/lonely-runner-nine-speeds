"""Cross-check the fast endpoint search against brute force on small tuples."""
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from random import Random
import unittest

from tools.witness import search, earliest, lean_certificate


def brute(speeds):
    times = (Fraction(9*k+1, 9*x) for x in speeds for k in range(x))
    return min((t for t in times if all(
        t.denominator <= 9*((v*t.numerator) % t.denominator) <= 8*t.denominator
        for v in speeds)), default=None)


class TestWitness(unittest.TestCase):
    def test_repeated_speeds_and_closed_endpoints(self):
        # Repeats are legal in the general solver. At the first success
        # these three runners occupy both endpoints of the allowed arc.
        self.assertEqual(search((1,8,8)), Fraction(1,9))
        self.assertEqual(search((5,5)), Fraction(1,45))

    def test_small_tuples(self):
        for v in combinations(range(1, 15), 9):
            self.assertEqual(search(v), brute(v))

    def test_example(self):
        speeds = [5, 9, 10, 20, 24, 26, 27, 38, 41]
        self.assertEqual(earliest(speeds), Fraction(5, 171))
        sample = Path(__file__).resolve().parents[1]/'examples/Example.lean'
        self.assertEqual(sample.read_text(), lean_certificate(speeds, Fraction(5, 171)))
        self.assertEqual(earliest(reversed(speeds)), Fraction(5, 171))
        for scale in (2, 17, 10**70+19):
            self.assertEqual(earliest([v*scale for v in speeds]), Fraction(5, 171*scale))

    def test_accepted_inputs(self):
        self.assertEqual(earliest([2**i for i in range(9)]), Fraction(1, 9))
        self.assertEqual(earliest(range(10,19)), Fraction(1, 90))
        rng = Random(610)
        for _ in range(200):
            # Every sum of two in this interval exceeds its greatest member.
            speeds = rng.sample(range(30,60), 9)
            self.assertEqual(earliest(speeds), brute(speeds))

    def test_rejections(self):
        self.assertIsNone(search(tuple(range(1, 10))))
        for bad in (range(1,10), range(10,18), (10,)*9, range(0,9),
                    range(-9,0), [1.25]+list(range(10,18))):
            with self.assertRaises(ValueError):
                earliest(bad)


if __name__ == "__main__":
    unittest.main()
