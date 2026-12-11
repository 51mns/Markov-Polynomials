#!/usr/bin/env python3
"""Exact replays of the local switch, tilted layer bounds and all-direction factors."""

from fractions import Fraction
from math import gcd
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from followup.verify_followup import farey_correction, marked_matrix_eval, reduced_marks
from verify_markov import (choose, christoffel, direct_numerator, log_concave, minor,
                           smooth)


def pell_profile(a, k):
    if k == a:
        return (0,) * k + (1,)
    return tuple(choose(a - k + r, r) * choose(a - 1 - r, k - r)
                 for r in range(k + 1))


def check_local_ratio(q, n, m):
    k = len(q) - 1
    d = m - 3 * k + 3
    assert d > k - 1
    for r in range(1, k + 1):
        j = k - r
        assert Fraction(r * q[r], 1) <= (j + 1) * (
            Fraction(n, d - j) + Fraction(k - 1, d)) * q[r - 1]


def check_switching():
    rng = Random(20261210)
    for _ in range(240):
        k = rng.randrange(2, 7)
        n = 4 * k + rng.randrange(12)
        m = 4 * k + rng.randrange(12)
        letters = list("A" * n + "D" * m)
        rng.shuffle(letters)
        word = "".join(letters)
        q = reduced_marks((word,), k)
        check_local_ratio(q, n, m)
        check_local_ratio(q[::-1], m, n)
        assert q == reduced_marks(("".join("D" if c == "A" else "A" for c in word),), k)[::-1]
    print("Strengthened local switch: 240 words in both orientations.")


def binomial_window(M, lower, upper):
    lower = max(0, lower)
    upper = min(M, upper)
    result = {}
    coefficient = choose(M, lower)
    for j in range(lower, upper + 1):
        result[j] = coefficient
        coefficient = coefficient * (M - j) // (j + 1)
    return result


def check_tilted_position(q, n, m, i):
    k = len(q) - 1
    N = min(n, m)
    M = n + m + 1 - 2 * k
    assert N ** 3 >= 192 ** 3 * k ** 4
    T = Fraction(N + k, N - k + 1) * Fraction(N, N - 4 * k + 3)
    assert 1 <= T <= Fraction(9, 8)
    kernel = binomial_window(M, i - k - 1, i + 1)
    r_max = min(k, i)
    weights = [q[r] * kernel[i - r] for r in range(r_max + 1)]
    baseline = [choose(n, r) * choose(m, k - r) * kernel[i - r] for r in range(r_max + 1)]
    total = sum(weights)
    for r in range(r_max):
        cross = Fraction(weights[r + 1] * baseline[r], weights[r] * baseline[r + 1])
        assert 1 / T <= cross <= T

    μ = Fraction(sum(r * w for r, w in enumerate(weights)), total)
    A, B = i + 1, M - i + 1
    a, b = A - μ, B + μ
    U = sum((r - μ) ** 2 * Fraction(w, total * (B + r)) for r, w in enumerate(weights))
    V = sum((r - μ) ** 2 * Fraction(w, total * (A - r)) for r, w in enumerate(weights))
    if i < k:
        V += a ** 2 * Fraction(q[i + 1], (M + 1) * total)
    x, y = Fraction(k, N), Fraction(k**4, N**3)
    assert U <= 6 * x + 1728 * y < Fraction(1, 4)
    assert V <= 42 * x + 3456 * y + 18 * x * x < Fraction(1, 4)
    left = sum(q[r] * kernel.get(i - 1 - r, 0) for r in range(k + 1))
    right = sum(q[r] * kernel.get(i + 1 - r, 0) for r in range(k + 1))
    assert Fraction(left, total) == (a - 1) / b + (M + 1) * U / b**2
    assert Fraction(right, total) == (b - 1) / a + (M + 1) * V / a**2
    assert total**2 > left * right


def check_smoothed_layers():
    for a, b, k in ((512, 769, 2), (900, 1801, 3), (49153, 49154, 64)):
        assert gcd(a, b) == 1
        n, m = b - 1, a - 1
        M = n + m + 1 - 2 * k
        if b == a + 1:
            q = pell_profile(a, k)
        else:
            word = christoffel(a, b)[1:-1]
            q = reduced_marks((word,), k)
            direct = marked_matrix_eval(word, k)
            assert tuple(direct.get((r, k), 0) for r in range(M + k + 1)) == smooth(q, M)
        for profile, count_a, count_d in ((q, n, m), (q[::-1], m, n)):
            check_local_ratio(profile, count_a, count_d)
            for i in (1, k - 1, k, 2 * k, (M + k) // 2):
                check_tilted_position(profile, count_a, count_d, i)
        print(f"Subquadratic cutoff: {a}/{b}, w^{k}; 10 exact posterior positions.")


def quotient(coefficients, M, degree):
    factors = [choose(M, j) for j in range(M + 1)]
    result = []
    for i in range(degree + 1):
        value = coefficients[i] - sum(result[j] * factors[i - j]
                                     for j in range(i) if i - j <= M)
        assert value >= 0
        result.append(value)
    assert smooth(result, M) == tuple(coefficients)
    return result


def check_directional_factors():
    horizontal_count = vertical_count = 0
    for b in range(2, 21):
        for a in range(1, b):
            if gcd(a, b) != 1:
                continue
            polynomial = direct_numerator(christoffel(a, b))
            total = a + b - 1
            for j in range((b - 1) // 2 + 1):
                lo = a - (a * j) // b
                data = [polynomial.get((i, total - i - j), 0) for i in range(total - j + 1)]
                assert not any(data[:lo])
                quotient(data[lo:], b - 1 - 2 * j, j + (a * j) // b)
                horizontal_count += 1
            for i in range((a - 1) // 2 + 1):
                lo = b - (b * i) // a
                data = [polynomial.get((i, total - i - j), 0) for j in range(total - i + 1)]
                assert not any(data[:lo])
                quotient(data[lo:], a - 1 - 2 * i, i + (b * i) // a)
                vertical_count += 1
    print(f"Nonnegative quotients: {horizontal_count} horizontal, {vertical_count} vertical slices.")

    M, h = 111, 7
    profile = (2003, 0, 0, 113, 23, 0, 7, 2000001)
    values = smooth(profile, M)
    for i in range(h * h + h, M - h * h + 1):
        assert minor(values[i - 1:i + 2]) >= 0
    print("Central binomial-shift bound checked on a gapped, uneven input.")


def check_pell():
    for a in range(1, 17):
        word = christoffel(a, a + 1)
        assert word[1:-1] == "AD" * (a - 1) + "A"
        polynomial = direct_numerator(word)
        for k in range(a + 1):
            coefficients = tuple(polynomial.get((r, k), 0) for r in range(2 * a - k + 1))
            q = pell_profile(a, k)
            assert log_concave(q) and log_concave(coefficients)
            assert coefficients == smooth(q, 2 * a - 2 * k)
    print("Pell formula reproduced every diagonal for a=1..16.")


def variance(values):
    mass = sum(values)
    mean = Fraction(sum(i * c for i, c in enumerate(values)), mass)
    return sum((i - mean) ** 2 * Fraction(c, mass) for i, c in enumerate(values))


def check_farey_variance_obstruction():
    f, c = farey_correction((2, 3), (1, 1))
    f = tuple(f.get((r, 2), 0) for r in range(5))
    c = tuple(c.get((r, 2), 0) for r in range(5))
    p = tuple(x - y for x, y in zip(f, c))
    assert (f, c, p) == ((1, 5, 10, 9, 3), (0, 1, 2, 1, 0), (1, 4, 8, 8, 3))
    assert variance(f) == Fraction(97, 98) < Fraction(19, 18) == variance(p)
    print("Farey 3/4: w² layer variance increases from 97/98 to 19/18.")


if __name__ == "__main__":
    check_switching()
    check_smoothed_layers()
    check_directional_factors()
    check_pell()
    check_farey_variance_obstruction()
