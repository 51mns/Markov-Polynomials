#!/usr/bin/env python3
"""Replay the bottom-diagonal formulas and connected label counts exactly."""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import factorial, gcd
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from followup.verify_followup import reduced_marks
from verify_markov import choose, christoffel, direct_numerator, log_concave, smooth


def second_bottom(a, b):
    gap = b - a
    return (b - 1, 3*a - 1, *(
        4 * max(0, a - gap*(j-1)) + int(gap == 1 and j == a+1)
        for j in range(2, a+2)))


def third_bottom_long_runs(a, b):
    n = b - 1
    tail = 4*max(3*a-b, 0) + int(a == 1 and b == 3)
    return (choose(n, 2), 3*a*n - 5*a + 2, (9*a*a - 5*a + 2)//2, tail, *((0,) * (a-1)))


def third_bottom_one_defect(a):
    def square_sum(r):
        return r*(r+1)*(2*r+1)//6

    h = (a-1)//2
    reduced = tuple(square_sum(r+1)-8*square_sum(max(0, r-h)) for r in range(2*h+1))
    assert all(reduced) and log_concave(reduced)
    return smooth(reduced, 3)[::-1]


def bottom_coefficients(numerator, a, b, deficit):
    return tuple(numerator.get((a+deficit-j, b-1-deficit), 0) for j in range(a+deficit+1))


def one_gap(length, max_extra):
    for extra in range(min(length, max_extra) + 1):
        left = length - extra
        if left == 0:
            yield extra, 0, 1
            continue
        for runs in range(1, min(left, extra+1) + 1):
            yield extra, runs, choose(extra+1, runs) * choose(left-1, runs-1)


def run_gap_diagonal(gaps, deficit):
    """Count from the chosen D subset and the residual strings of A's."""
    a = len(gaps)
    degree = a + deficit
    result = [0] * (degree+1)
    for selected in product((0, 1), repeat=a-1):
        left = (0, *selected)
        right = (*selected, 0)
        lengths = [max(0, g-x-y) for g, x, y in zip(gaps, left, right)]
        count_d = sum(selected)
        needed = deficit - (sum(gaps) - sum(lengths) - count_d)
        if needed < 0:
            continue
        counts = {(0, 0): 1}
        for length in lengths:
            next_counts = defaultdict(int)
            for (total, count_a), value in counts.items():
                for extra, runs, placements in one_gap(length, needed-total):
                    next_counts[total+extra, count_a+runs] += value * placements
            counts = next_counts
        for (total, count_a), value in counts.items():
            if total == needed:
                free = degree - count_a - count_d
                assert free >= 0
                for j in range(free+1):
                    result[count_d+j] += value * choose(free, j)
    return tuple(result)


def check_bottom():
    second = third = one_defect = expansions = 0
    for b in range(2, 33):
        for a in range(1, b):
            if gcd(a, b) != 1:
                continue
            word = christoffel(a, b)
            matrix = direct_numerator(word)
            assert bottom_coefficients(matrix, a, b, 0) == (1, *((0,) * a))
            actual = bottom_coefficients(matrix, a, b, 1)
            assert actual == second_bottom(a, b) and log_concave(actual)
            second += 1
            if b > 2*a:
                actual = bottom_coefficients(matrix, a, b, 2)
                assert actual == third_bottom_long_runs(a, b) and log_concave(actual)
                third += 1
            if a >= 3 and b == a+2:
                actual = bottom_coefficients(matrix, a, b, 2)
                assert actual == third_bottom_one_defect(a) and log_concave(actual)
                one_defect += 1
            if b <= 11:
                gaps = [len(gap) for gap in word[1:-1].split("D")]
                for deficit in range(b):
                    assert (run_gap_diagonal(gaps, deficit)
                            == bottom_coefficients(matrix, a, b, deficit))
                    expansions += 1
    print(f"Matrix matches: {expansions} full gap expansions, {second} second-bottom, "
          f"{third} third-bottom with b>2a, {one_defect} third-bottom with b=a+2.")


def connected_contributions(a, b):
    H = christoffel(a, b)[1:-1]
    n, m = b-1, a-1

    def normalized(k):
        return [Fraction(q * factorial(r) * factorial(k-r), n**r * m**(k-r))
                for r, q in enumerate(reduced_marks((H,), k))]

    dd, ad, aa = (z-1 for z in normalized(2))
    ddd, add, aad, aaa = (
        z-1-pairs for z, pairs in zip(normalized(3), (3*dd, dd+2*ad, aa+2*ad, 3*aa)))
    return (dd, ad, aa), (ddd, add, aad, aaa)


def check_connected():
    cases = 0
    for b in range(3, 34):
        for a in range(2, b):
            if gcd(a, b) != 1:
                continue
            n, m = b-1, a-1
            (dd, ad, aa), (ddd, add, aad, aaa) = connected_contributions(a, b)
            assert (dd, ad, aa) == (-Fraction(1, m), Fraction(n-3*m-1, n*m), -Fraction(1, n))
            assert aa + dd - 2*ad == Fraction(5*a-3*b, n*m)
            assert (ddd, add, aad, aaa) == (
                Fraction(2, m*m), Fraction(12*m-6*n+4+8*max(n-2*m-1, 0), n*m*m),
                Fraction(10*m-4*n+4, n*n*m), Fraction(2, n*n))
            cases += 1
    _, (ddd, add, aad, aaa) = connected_contributions(3, 5)
    assert aaa + add - 2*aad == -Fraction(1, 8)
    assert aad + ddd - 2*add == Fraction(1, 4)
    print(f"Signed connected formulas: {cases} exact cases, opposite three-label contrasts at 3/5.")


def check_generating_polynomial():
    H = christoffel(3, 5)[1:-1]
    actual = {(r, k-r): Fraction(q, 4**r * 2**(k-r))
              for k in range(len(H)+1)
              for r, q in enumerate(reduced_marks((H,), k)) if q}
    predicted = {(r, 0): Fraction(choose(4, r), 4**r) for r in range(5)}
    predicted.update({(0, 1): 1, (1, 1): Fraction(5, 8), (2, 1): Fraction(1, 8),
                      (3, 1): Fraction(1, 128), (0, 2): Fraction(1, 4)})
    assert actual == predicted
    value = sum(actual.values())
    first = sum((r-d)*c for (r, d), c in actual.items())
    second = sum(((r-d)**2-r-d)*c for (r, d), c in actual.items())
    assert (value*second-first**2)/value**2 == Fraction(27012, 1297321)
    print("3/5 generating polynomial and positive log curvature at x=y=1 verified.")


if __name__ == "__main__":
    check_bottom()
    check_connected()
    check_generating_polynomial()
