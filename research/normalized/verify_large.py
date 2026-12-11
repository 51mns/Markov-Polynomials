"""Certify the factorially weighted numerator for all sufficiently large D."""

from fractions import Fraction
from math import comb, factorial
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "spectral"))
from verify_height_bound import first_positive_bound, monomial_coefficients, positive_after_shift
from verify_spectral import dominant_channel_mod_u


def highest(coefficients):
    return next((j, coefficients[j]) for j in reversed(range(len(coefficients)))
                if coefficients[j])


def leading(a, m, j):
    if j <= m:
        index = m - j
        t = sum(comb(m - 1, r) * comb(2 * a, index - r) * 2**(index - r)
                for r in range(min(index, m - 1) + 1))
        return j, Fraction(4**j * t, factorial(j))
    k = 2 * m - j
    return k, Fraction(4**k * comb(m - 1, k - 1), factorial(k))


def certify(a, m):
    rows = []
    for d in range(2 * m + 1):
        polynomial = dominant_channel_mod_u(d, a, m)[m]
        assert all(0 <= j < 2 * m for j in polynomial)
        row = [polynomial.get(j, 0) for j in range(2 * m)]
        minors = [j * row[j]**2 - (j + 1) * row[j - 1] * row[j + 1]
                  for j in range(1, 2 * m - 1)]
        rows.append(row + minors)

    polys = [monomial_coefficients(col) for col in zip(*rows)]
    assert all(highest(p) == leading(a, m, j) for j, p in enumerate(polys[:2 * m]))
    low = a * m
    high = max(low + 1, *(first_positive_bound(p) for p in polys))
    assert all(positive_after_shift(p, high) for p in polys)
    while high - low > 1:
        mid = (low + high) // 2
        if all(positive_after_shift(p, mid) for p in polys):
            high = mid
        else:
            low = mid
    print(f"All factorial minors for A={a}, m={m}: D >= {high} "
          f"({len(polys)} exact polynomial certificates).")


if __name__ == "__main__":
    pairs = [(2, 1), (2, 2), (3, 3), (4, 5), (2, 10), (10, 10)]
    if len(sys.argv) > 1:
        if len(sys.argv) != 3 or min(map(int, sys.argv[1:])) < 1:
            sys.exit("Usage: verify_large.py [positive A positive m]")
        pairs = [tuple(map(int, sys.argv[1:]))]
    for a, m in pairs:
        certify(a, m)
