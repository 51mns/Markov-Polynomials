#!/usr/bin/env python3
"""Exact checks of the two-variable slanted-face factorization."""

from collections import defaultdict
from math import gcd
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from verify_markov import add, christoffel, direct_numerator, shift


def slanted_gauge(a, b, word, cap=None):
    # State factorization in (tangent exponent, integral height).
    left = right = {(0, 0): 1}
    residue = b-a
    seen_a, seen_d = [], []
    number_d = 0

    def move(polynomial, tangent, height):
        moved = shift(polynomial, u=tangent, w=height)
        if cap is None:
            return moved
        return {key: val for key, val in moved.items() if key[1] <= cap}

    for letter in word[1:-1]:
        if letter == "A":
            assert 1 <= residue < b
            seen_a.append(residue)
            left = add(left, move(right, number_d+1, residue))
            right = add(right, move(left, -number_d, b-residue))
            residue -= a
        else:
            assert 1-a <= residue <= -1
            seen_d.append(residue)
            right = add(right, move(left, -number_d-1, -residue))
            left = add(left, move(right, number_d+1, a+residue))
            number_d += 1
            residue += b
    assert residue == 0 and number_d == a-1
    assert sorted(seen_a) == list(range(1, b))
    assert sorted(seen_d) == list(range(1-a, 0))
    return add(left, shift(right, u=a))


def check(a, b):
    word = christoffel(a, b)
    numerator = direct_numerator(word)
    expected = {(i, (b-a)*i-a*k+a*(a-1)): c for (i, k), c in numerator.items()}
    assert all(h >= 0 for i, h in expected)
    assert slanted_gauge(a, b, word) == expected
    assert slanted_gauge(a, b, word, cap=5) == {
        (i, h): c for (i, h), c in expected.items() if h <= 5}
    assert sorted((i, c) for (i, h), c in expected.items() if h == 0) == [(0, 1), (a, 1)]
    if a == 1:
        return None

    expected_i = pow(b, -1, a)
    expected_j = (a*b+1-b*expected_i)//a
    assert [(i, c) for (i, h), c in expected.items() if h == 1] == [(expected_i, 4)]
    assert numerator[(expected_i, a+b-1-expected_i-expected_j)] == 4

    tiers = defaultdict(list)
    for (i, height), coefficient in expected.items():
        if 0 < height < a:
            tiers[height].append(coefficient)
    assert set(tiers) == set(range(1, a))
    assert all(len(tier) == 1 and tier[0] >= 4 for tier in tiers.values())
    return expected_i, expected_j


if __name__ == "__main__":
    fixtures = ((1, 2), (1, 17), (2, 3), (2, 11), (3, 5), (5, 7),
                (7, 17), (8, 13), (13, 18), (13, 34), (21, 34), (34, 55))
    for a, b in fixtures:
        assert gcd(a, b) == 1
        point = check(a, b)
        if point:
            print(f"{a}/{b}: height 1 at {point}, coefficient 4.")
    print(f"Full tangent gauge, height truncation and thin-strip claims matched "
          f"direct integer matrix products at {len(fixtures)} fractions.")
