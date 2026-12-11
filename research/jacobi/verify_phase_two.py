#!/usr/bin/env python3
"""Exact A=2, D=2q+1, 1<=m<=q first-minor certificate.

The degree theorem and eigenchannel truncation are proved in PHASE_TWO_JA.md.
No third-party packages or workspace imports are used.
"""

from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
from math import comb


def poly_add(a, b):
    result = [F(0)] * max(len(a), len(b))
    for j, value in enumerate(a):
        result[j] += value
    for j, value in enumerate(b):
        result[j] += value
    while result and not result[-1]:
        result.pop()
    return tuple(result)


def poly_scale(a, factor):
    return tuple(value * factor for value in a)


def poly_multiply(a, b):
    if not a or not b:
        return ()
    result = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i + j] += x * y
    return tuple(result)


def one_minus_power(n):
    return tuple(F((-1) ** j * comb(n, j)) for j in range(n + 1))


# A rational function is (numerator polynomial, power of denominator 1-y).
def rational_add(a, b):
    numerator_a, denominator_a = a
    numerator_b, denominator_b = b
    denominator = max(denominator_a, denominator_b)
    return (poly_add(poly_multiply(numerator_a, one_minus_power(denominator - denominator_a)),
                     poly_multiply(numerator_b, one_minus_power(denominator - denominator_b))),
            denominator)


def rational_scale(a, factor):
    return poly_scale(a[0], factor), a[1]


def rational_multiply(a, b):
    return poly_multiply(a[0], b[0]), a[1] + b[1]


def rational_equal(a, b):
    difference = rational_add(a, rational_scale(b, -1))
    return not any(difference[0])


ONE = ((F(1),), 0)
Y = ((F(0), F(1)), 0)
U1 = ((F(0), F(4)), 1)
U2 = ((F(0), F(0), F(-8), F(-8)), 3)
U3 = ((F(0), F(0), F(4), F(36), F(76), F(12)), 5)
R0 = ((F(1), F(2), F(1)), 2)
R1 = ((F(0), F(-4), F(-24), F(-20)), 4)
R2 = ((F(0), F(0), F(40), F(232), F(312), F(56)), 6)
R0_SQUARED = rational_multiply(R0, R0)


def coefficient(a, m):
    numerator, denominator = a
    if denominator == 0:
        return numerator[m] if m < len(numerator) else F(0)
    # This condition makes the binomial expression a polynomial valid at
    # every m>=1, including terms whose coefficient must be zero.
    assert len(numerator) - 1 <= denominator
    return sum(value * comb(m - j + denominator - 1, denominator - 1)
               for j, value in enumerate(numerator)
               if m >= j)


def first_three(d, m):
    g0 = coefficient(R0_SQUARED, m)
    g1 = (d * coefficient(rational_multiply(U1, R0_SQUARED), m)
          + 2 * coefficient(rational_multiply(R0, R1), m))
    g2 = (
        d * coefficient(rational_multiply(U2, R0_SQUARED), m)
        + comb(d, 2) * coefficient(
            rational_multiply(rational_multiply(U1, U1), R0_SQUARED), m)
        + 2 * d * coefficient(rational_multiply(U1, rational_multiply(R0, R1)), m)
        + coefficient(rational_add(
            rational_multiply(R1, R1),
            rational_scale(rational_multiply(R0, R2), 2)), m))
    assert g0 == F(8, 3) * m * (m * m + 2)
    return g0, g1, g2


def two_minors(d, m):
    g0, g1, g2 = first_three(d, m)
    raw = g1 * g1 - g0 * g2
    smoothed = raw + (2 * m * m - m) * g0 * g0 + 2 * m * g0 * g1
    return raw, smoothed


def check_rational_expansions():
    inverse_a = ((F(1),), 1)
    d1 = rational_add(rational_scale(U1, 2), rational_scale(Y, -2))
    d2 = rational_add(rational_scale(U2, 2), rational_scale(Y, -1))
    expected_r0 = rational_add(ONE, rational_multiply(U1, inverse_a))
    expected_r1 = rational_add(
        rational_multiply(rational_add(U2, rational_scale(U1, -1)), inverse_a),
        rational_scale(rational_multiply(
            rational_multiply(U1, d1), ((F(1),), 2)), -1))
    expected_r2 = rational_add(
        rational_multiply(rational_add(U3, rational_scale(U2, -1)), inverse_a),
        rational_scale(rational_multiply(
            rational_multiply(rational_add(U2, rational_scale(U1, -1)), d1),
            ((F(1),), 2)), -1))
    expected_r2 = rational_add(expected_r2, rational_multiply(
        rational_multiply(U1, rational_multiply(d1, d1)), ((F(1),), 3)))
    expected_r2 = rational_add(expected_r2, rational_scale(rational_multiply(
        rational_multiply(U1, d2), ((F(1),), 2)), -1))
    assert rational_equal(expected_r0, R0)
    assert rational_equal(expected_r1, R1)
    assert rational_equal(expected_r2, R2)
    a = ((F(1), F(-1)), 0)
    assert rational_equal(rational_multiply(a, U1), rational_scale(Y, 4))
    assert rational_equal(rational_add(
        rational_add(rational_multiply(a, U2), rational_multiply(U1, U1)),
        rational_scale(rational_multiply(Y, U1), -2)), ((), 0))
    assert rational_equal(rational_add(
        rational_add(rational_multiply(a, U3),
                     rational_scale(rational_multiply(U1, U2), 2)),
        rational_add(rational_scale(rational_multiply(Y, U2), -2),
                     rational_scale(rational_multiply(Y, U1), -1))), ((), 0))
    print("Rational t-jets of lambda and boundary/scattering factor: PASS")


@lru_cache(None)
def full_transfer(d, m):
    epsilon = [((j + 1) * 2 + d - 1) // d - (j * 2 + d - 1) // d
               for j in range(d)]
    states = {(0, 0, 0): 1, (1, 1, -epsilon[0]): 1,
              (1, 1, 1 - epsilon[0]): 1}
    for bit in epsilon[1:]:
        following = defaultdict(int)
        for (used, previous, power), value in states.items():
            following[used, 0, power + previous] += value * (2 if previous else 1)
            if used == m:
                continue
            if previous:
                for step, multiplicity in ((0, 1), (1, 2), (2, 1)):
                    following[used + 1, 1, power - bit + step] += value * multiplicity
            else:
                following[used + 1, 1, power - bit] += 2 * value
        states = following
    result = [0] * (2 * m + 1)
    for (used, previous, power), value in states.items():
        if used != m:
            continue
        for step in range(previous + 1):
            exponent = power + 2 * m // d + step
            assert 0 <= exponent <= 2 * m
            result[exponent] += value
    return tuple(result)


def mask_oracle(d, m):
    result = [0] * (2 * m + 1)
    for positions in combinations(range(d), m):
        selected = set(positions)
        transitions = height = 0
        for cut in range(1, d):
            before, after = cut - 1 in selected, cut in selected
            if before != after:
                r = -2 * cut % d
                height += r if after else d - r
                transitions += 1
        assert height % d == 2 * m % d
        offset = height // d
        for j in range(2 * m - transitions + 1):
            result[offset + j] += 2 ** transitions * comb(2 * m - transitions, j)
    return tuple(result)


def series_multiply(a, b, degree):
    result = [F(0)] * (degree + 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b[:degree + 1 - i]):
            result[i + j] += x * y
    return result


def series_power(a, exponent, degree):
    result = [F(1)] + [F(0)] * degree
    while exponent:
        if exponent % 2:
            result = series_multiply(result, a, degree)
        a = series_multiply(a, a, degree)
        exponent //= 2
    return result


def dominant_channel(d, degree, t):
    u = [F(0)] * (degree + 1)
    if degree:
        u[1] = 4 * t
    for j in range(2, degree + 1):
        u[j] = (1 + t) ** 2 * u[j - 1] - sum(u[h] * u[j - h]
                                                           for h in range(1, j))
    lam = u.copy()
    lam[0] = 1
    delta = [2 * value for value in lam]
    delta[0] -= 1
    if degree:
        delta[1] -= (1 + t) ** 2
    inverse = [F(1)] + [F(0)] * degree
    for j in range(1, degree + 1):
        inverse[j] = -sum(delta[h] * inverse[j - h] for h in range(1, j + 1))
    r = [value * (1 - t) / t for value in series_multiply(u, inverse, degree)]
    r[0] += 1
    return series_multiply(series_power(lam, d, degree),
                           series_multiply(r, r, degree), degree)


def check_oracles():
    transfers = masks = channels = 0
    for q in range(1, 15):
        d = 2 * q + 1
        for m in range(1, q + 1):
            row = full_transfer(d, m)
            padded = row + (0,) * max(0, 3 - len(row))
            assert first_three(d, m) == padded[:3]
            transfers += 1
            if q <= 6:
                assert row == mask_oracle(d, m)
                masks += 1
        if q <= 10:
            for t in (F(1, 2), F(1), F(2)):
                channel = dominant_channel(d, q, t)
                for m in range(1, q + 1):
                    expected = sum(value * t ** j
                                   for j, value in enumerate(full_transfer(d, m)))
                    assert channel[m] == expected
                    channels += 1
    print(f"Independent full transfers={transfers}, geometric masks={masks}, "
          f"dominant-channel evaluations={channels}: PASS")


def check_block_recurrence():
    def multiply(a, b):
        return [[sum(a[i][h] * b[h][j] for h in range(2))
                 for j in range(2)] for i in range(2)]

    def power(a, n):
        result = [[F(1), F(0)], [F(0), F(1)]]
        for _ in range(n):
            result = multiply(result, a)
        return result

    count = 0
    for y, t in ((F(1, 3), F(1, 2)), (F(2, 5), F(2)), (F(1, 2), F(1))):
        s = 1 + t
        matrix = [[F(1), 2 * y], [2 * t, y * s * s]]
        defect = [[F(1), 2 * y / t], [2 * t, y * s * s / t]]
        row, column = (F(1), y * s / t), (F(1), s)
        z = {}
        for q in range(1, 9):
            product = multiply(multiply(power(matrix, q - 1), defect),
                               power(matrix, q))
            z[q] = sum(row[i] * product[i][j] * column[j]
                       for i in range(2) for j in range(2))
        trace, determinant = 1 + y * s * s, y * (1 - t) ** 2
        a = trace * trace - determinant
        for q in range(1, 6):
            assert z[q + 3] == (a * z[q + 2] - determinant * a * z[q + 1]
                                + determinant ** 3 * z[q])
            count += 1
    print(f"Exact equal-block third-order recurrence identities={count}: PASS")


def check_markov():
    def add(a, b):
        result = dict(a)
        for e, value in b.items():
            result[e] = result.get(e, 0) + value
        return result

    def shift(a, i=0, k=0):
        return {(x + i, y + k): value for (x, y), value in a.items()}

    count = 0
    for d in (3, 5, 7):
        a, b = 3 * d + 2, 4 * d + 2
        ceilings = [(b * j + a - 1) // a for j in range(a + 1)]
        word = "".join("A" * (v - u) + "D"
                       for u, v in zip(ceilings, ceilings[1:]))
        left, right = {(0, 0): 1}, {}
        for letter in word:
            common = add(left, right)
            if letter == "A":
                left, right = common, add(shift(common, i=1), shift(right, k=1))
            else:
                left, right = add(common, shift(left, k=1)), shift(common, i=1)
        polynomial = shift(right, i=-1)
        for m in range(1, (d - 1) // 2 + 1):
            g0, g1, g2 = first_three(d, m)
            expected = (g0, 2 * m * g0 + g1,
                        m * (2 * m + 1) * g0 + 2 * m * g1 + g2)
            for n, value in enumerate(expected):
                height = 2 * m + n * d
                i = height * pow(d, -1, a) % a
                k = a - 1 + (d * i - height) // a
                assert polynomial[i, k] == value
                count += 1
    print(f"Original Cohn-matrix physical strip coefficients={count}: PASS")


EXPECTED = (
    (0, 0, 16, 144), (0, 1, 128, 256), (0, 2, 128, 128),
    (1, 0, 2816, 17536), (1, 1, 11776, 20864), (1, 2, 8192, 8192),
    (2, 0, 118400, 443648), (2, 1, 270592, 425472), (2, 2, 142336, 142336),
    (3, 0, 1733504, 4602624), (3, 1, 2557696, 3650816),
    (3, 2, 1051648, 1051648), (4, 0, 11920384, 24785408),
    (4, 1, 12240896, 16147456), (4, 2, 3948544, 3948544),
    (5, 0, 44856320, 77536256), (5, 1, 32859136, 40549376),
    (5, 2, 8142848, 8142848), (6, 0, 99804160, 148892672),
    (6, 1, 51703808, 60162048), (6, 2, 9355264, 9355264),
    (7, 0, 135021568, 178251776), (7, 1, 47366144, 52240384),
    (7, 2, 5619712, 5619712), (8, 0, 109191168, 129835008),
    (8, 1, 23396352, 24543232), (8, 2, 1376256, 1376256),
    (9, 0, 48562176, 52690944), (9, 1, 4816896, 4816896),
    (10, 0, 9142272, 9142272),
)


def certify():
    degree = 10
    values = {}
    for x in range(degree + 1):
        for y in range(degree + 1 - x):
            m, q = x + 1, x + y + 1
            values[x, y] = two_minors(2 * q + 1, m)
    result = []
    for i in range(degree + 1):
        for j in range(degree + 1 - i):
            pair = [F(0), F(0)]
            for x in range(i + 1):
                for y in range(j + 1):
                    factor = (-1) ** (i + j - x - y) * comb(i, x) * comb(j, y)
                    for which in range(2):
                        pair[which] += factor * values[x, y][which]
            assert all(value >= 0 for value in pair)
            assert all(value.denominator == 1 for value in pair)
            if any(pair):
                result.append((i, j, int(pair[0]), int(pair[1])))
    assert tuple(result) == EXPECTED
    for x, y in ((20, 3), (3, 20), (20, 20)):
        for which in range(2):
            reconstructed = sum(row[which + 2] * comb(x, row[0]) * comb(y, row[1])
                                for row in EXPECTED if row[0] <= x and row[1] <= y)
            assert reconstructed == two_minors(2 * (x + y + 1) + 1, x + 1)[which]
    digest = sha256()
    for row in result:
        digest.update((":".join(map(str, row)) + "\n").encode())
    print(f"All q>=m>=1: 30 positive Newton coefficients per minor, "
          f"constants=(16,144), degree<=10; sha256={digest.hexdigest()}: PASS")


def main():
    if not __debug__:
        raise SystemExit("Run this certificate checker without -O or -OO.")
    check_rational_expansions()
    check_oracles()
    check_block_recurrence()
    check_markov()
    certify()


if __name__ == "__main__":
    main()
