"""Prove the two normalized minors at the first spectral resonance."""

from fractions import Fraction
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "spectral"))
from verify_first import choose, first_difference_column, jets


def first_minor():
    assert Fraction(15, 4)**2 > Fraction(3, 2) * (8 + Fraction(29, 36))
    assert 49 * 48 + 1 >= 24 * (49 + 49)
    assert 8 * 7**2 >= 16 * 2**2 * (7 - 1)
    for m in range(3, 6):
        assert jets(3, 0, m)[0] >= 16 * m**2 * (3 - 1)
    boundary = [(2, a) for a in range(2, 7)] + [(m, 2) for m in range(3, 6)]
    slacks = []
    for m, a in boundary:
        for r in range(1, a):
            b, g1, _ = jets(a, a * (m - 1) + r, m)
            slacks.append((2 * m + 1) * b**2 - 16 * m * (a - r) * (2 * m * b + g1))
    assert min(slacks) > 0
    print(f"First resonance, normalized n=1: {len(slacks)} finite boundary "
          f"certificates, minimum {min(slacks)}; general inequality elsewhere.")


def second_minor():
    count = positive = 0
    for fixed_a in (True, False):
        for fixed in range(2, 49):
            degree = 4 * fixed + 5 if fixed_a else 2 * fixed

            def value(x, y):
                a, m = (fixed, 2 + x) if fixed_a else (2 + x, fixed)
                b, g1, g2 = jets(a, a * (m - 1) + 1 + y, m)
                v = 2 * m
                s1 = v * b + g1
                s2 = v * (v + 1) // 2 * b + v * g1 + g2
                return 2 * (v + 2) * s1**2 - 3 * (v + 1) * b * s2

            data = [tuple(first_difference_column([value(x, y) for y in range(3)]))
                    for x in range(degree + 1)]
            columns = [tuple(first_difference_column([row[j] for row in data]))
                       for j in range(3)]
            assert columns[0][0] > 0
            for column in columns:
                assert min(column) >= 0, (fixed_a, fixed)
                count += len(column)
                positive += sum(c > 0 for c in column)
            x, y = degree + 1, 5
            assert value(x, y) == sum(c * choose(x, i) * choose(y, j)
                                     for j, column in enumerate(columns)
                                     for i, c in enumerate(column))
    print(f"First resonance, normalized n=2: {positive}/{count} positive Newton "
          "coefficients, all nonnegative, all constants positive.")


if __name__ == "__main__":
    first_minor()
    second_minor()
