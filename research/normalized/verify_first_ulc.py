#!/usr/bin/env python3
"""Exact first-ULC certificate for the dominant spectral section.

For integers A>=2, m>=2, D>A*m, prove g_1^2>2*g_0*g_2 for
g_j=[t^j][u^m]lambda(u,t)^D R(u,t)^A.  The identification with the
Christoffel numerator in this range belongs to the spectral cutoff theorem.

No interpolation or numerical roots are used.  All polynomial identities
and shifted-coefficient certificates below are calculated in Z[A,D,u] or
Z[x,y,z].  Independent rational t-jets, a positive state transfer, and a
small geometric subset enumeration check the closed first-three formula.
"""

import sys

sys.dont_write_bytecode = True

from fractions import Fraction as F
from hashlib import sha256
from math import comb
from pathlib import Path


ZERO = {}
ONE = {(0, 0, 0): 1}
EXPECTED_SHA256 = "cdf24494249cf769dbf9899f8d50582a8d5104258b22cd81e71d515694c6c5bc"


def constant(value):
    return {(0, 0, 0): value} if value else {}


def variable(axis):
    exponent = [0, 0, 0]
    exponent[axis] = 1
    return {tuple(exponent): 1}


def add(*polynomials):
    result = {}
    for polynomial in polynomials:
        for exponent, value in polynomial.items():
            result[exponent] = result.get(exponent, 0) + value
    return {e: c for e, c in result.items() if c}


def scale(polynomial, value):
    return {e: c * value for e, c in polynomial.items() if c * value}


def multiply(*polynomials):
    result = ONE
    for polynomial in polynomials:
        following = {}
        for exponent, value in result.items():
            for other, coefficient in polynomial.items():
                key = tuple(a + b for a, b in zip(exponent, other))
                following[key] = following.get(key, 0) + value * coefficient
        result = {e: c for e, c in following.items() if c}
    return result


def power(polynomial, exponent):
    assert exponent >= 0
    result = ONE
    for _ in range(exponent):
        result = multiply(result, polynomial)
    return result


def partial(polynomial, axis):
    result = {}
    for exponent, value in polynomial.items():
        degree = exponent[axis]
        if degree:
            key = list(exponent)
            key[axis] -= 1
            result[tuple(key)] = value * degree
    return result


def degree(polynomial):
    return max(map(sum, polynomial), default=0)


def evaluate(polynomial, point):
    return sum(c * point[0] ** e[0] * point[1] ** e[1] * point[2] ** e[2]
               for e, c in polynomial.items())


def operator_numerators(a, d):
    """Numerators of (c_r+d_r*u)Theta^r S in the common denominator L."""
    ap = add(a, ONE)
    am = add(a, scale(ONE, -1))
    b = add(scale(a, 2), constant(3))
    e = multiply(ap, b)
    d2 = power(d, 2)
    a2 = power(a, 2)
    c1 = add(
        scale(multiply(e, d2), -2),
        scale(multiply(a, am, b, d), 2),
        scale(multiply(a, ap, add(scale(a2, 2), constant(3))), -1))
    u1 = add(
        scale(multiply(a, e, d2), -4),
        scale(multiply(a, add(scale(a, 5), constant(3)), b, d), 2),
        scale(multiply(a, add(scale(a2, 11), scale(a, 16), constant(3))), -1))
    c2 = add(
        scale(multiply(e, d2), 2),
        scale(multiply(add(ONE, scale(a, 4), scale(a2, -1)), b, d), 2),
        scale(multiply(a, add(power(a, 3), scale(a2, -2), a, constant(5))), 2))
    u2 = add(
        scale(multiply(e, d2), 2),
        scale(multiply(add(scale(a2, 5), scale(ONE, -1)), b, d), 2),
        multiply(a, add(ONE, scale(a, -28), scale(a2, -23))))
    common3 = scale(multiply(add(scale(a, 3), ONE), b, d), -2)
    c3 = add(common3, scale(multiply(a, add(scale(a2, 3), scale(a, -4),
                                           constant(-9))), 2))
    u3 = add(common3, multiply(a, add(constant(15), scale(a, -3),
                                     scale(a2, -12))))
    c4 = multiply(a, add(scale(a, 9), constant(11)))
    return ((c1, u1), (c2, u2), (c3, u3), (c4, c4))


def pq_polynomials(a, d, m):
    ap = add(a, ONE)
    am = add(a, scale(ONE, -1))
    b = add(scale(a, 2), constant(3))
    e = multiply(ap, b)
    a2 = power(a, 2)
    m2 = power(m, 2)
    p = add(
        scale(multiply(e, d, d), 2),
        scale(multiply(b, add(multiply(add(ONE, scale(a, 3)), m),
                              multiply(a, am)), d), -2),
        multiply(a, add(
            multiply(add(scale(a, 9), constant(11)), m2),
            multiply(add(scale(a2, 6), a, constant(-7)), m),
            multiply(ap, add(scale(a2, 2), constant(3))))))
    q = add(
        scale(multiply(e, add(m, constant(-1), scale(a, -2)), d, d), 2),
        scale(multiply(b, m, add(
            multiply(add(scale(a, 5), ONE), ap),
            scale(multiply(add(scale(a, 3), ONE), m), -1)), d), 2),
        multiply(a, m, add(
            multiply(add(scale(a, 9), constant(11)), m2),
            scale(multiply(b, ap, m), -6),
            multiply(ap, add(a, constant(4))))))
    return p, q


def check_differential_identities():
    """Clear denominators and verify the universal rational identities."""
    a, d, u = variable(0), variable(1), variable(2)
    minus = add(ONE, scale(u, -1))
    plus = add(ONE, u)
    j = add(ONE, scale(power(u, 2), -1))
    h = multiply(a, add(scale(a, 2), ONE))
    e = multiply(add(a, ONE), add(scale(a, 2), constant(3)))
    ell = multiply(h, e)

    # N_r/J^r = Theta^r(S)/S; N_(r+1) follows by formal differentiation.
    numerators = [ONE]
    for r in range(4):
        previous = numerators[-1]
        numerators.append(multiply(u, add(
            multiply(j, partial(previous, 2)),
            multiply(add(scale(a, 4), scale(u, 2 * r)), previous))))
        assert all(e[0] <= r + 1 and e[1] == 0 and e[2] <= 2 * r + 1
                   for e in numerators[-1])

    g1_target = add(
        scale(multiply(d, u, minus, plus, plus), 4),
        scale(multiply(a, u, add(ONE, scale(u, 5)), plus), -4))
    g1_operator = add(
        multiply(add(
            multiply(add(scale(a, 2), ONE), d),
            scale(multiply(a, add(a, scale(ONE, -1))), -2),
            multiply(add(multiply(add(scale(a, 2), ONE), d), scale(a, -3)), u)),
                 numerators[1], j),
        scale(multiply(a, plus, numerators[2]), -3))
    assert g1_operator == multiply(h, g1_target)

    bracket = add(
        multiply(d, add(d, scale(ONE, -1)), minus, minus, plus, plus),
        scale(multiply(d, minus, plus, plus, plus), -1),
        scale(multiply(d, a, minus, plus, add(ONE, scale(u, 5))), -2),
        multiply(a, add(constant(5), scale(u, 29), scale(power(u, 2), 39),
                        scale(power(u, 3), 7))),
        multiply(a, add(a, scale(ONE, -1)), power(add(ONE, scale(u, 5)), 2)))
    g2_target = scale(multiply(u, u, plus, plus, bracket), 8)
    assert all(e[2] <= 8 for e in g2_target)
    rows = operator_numerators(a, d)
    g2_operator = ZERO
    for r, (c, b) in enumerate(rows, 1):
        g2_operator = add(g2_operator, multiply(
            add(c, multiply(b, u)), numerators[r], power(j, 4 - r)))
    assert g2_operator == multiply(ell, g2_target)

    # Extracting u^m multiplies Theta^r by m^r, or (m-1)^r after a u shift.
    m = variable(2)
    p, q = pq_polynomials(a, d, m)
    c_sum = ZERO
    b_sum = ZERO
    for r, (c, b) in enumerate(rows, 1):
        c_sum = add(c_sum, multiply(c, power(m, r)))
        b_sum = add(b_sum, multiply(b, power(add(m, constant(-1)), r)))
    assert c_sum == multiply(m, add(m, constant(-1)), p)
    assert b_sum == multiply(add(m, constant(-1)), q)
    assert degree(p) <= 4 and degree(q) <= 5
    print("Universal order-four differential identities in Z[A,D,u]: PASS")


def parameters(a, m, slack):
    d = add(multiply(a, m), slack)
    h = multiply(a, add(scale(a, 2), ONE))
    e = multiply(add(a, ONE), add(scale(a, 2), constant(3)))
    z = add(scale(a, 4), m, constant(-2))
    p, q = pq_polynomials(a, d, m)
    common = scale(multiply(a, m, add(m, constant(-1)),
                            add(a, constant(-1))), 2)
    alpha = add(multiply(m, slack, add(scale(a, 2), ONE)), common)
    beta = add(multiply(add(m, constant(-1)), slack,
                        add(scale(a, 2), ONE)), common)
    return h, e, z, p, q, alpha, beta


def positive_certificate(label, polynomial, expected, digest):
    actual = (len(polynomial), degree(polynomial),
              polynomial.get((0, 0, 0), 0), min(polynomial.values()))
    assert actual == expected, (label, actual, expected)
    assert all(isinstance(value, int) for value in polynomial.values()), label
    assert all(value > 0 for value in polynomial.values()), label
    for exponent, value in sorted(polynomial.items()):
        digest.update((f"{label}:{exponent[0]},{exponent[1]},{exponent[2]}:"
                       f"{value}\n").encode())
    print(f"{label}: monomials={actual[0]}, degree={actual[1]}, "
          f"constant={actual[2]}, minimum_coefficient={actual[3]}; PASS")


def check_positive_certificates():
    x, y, z = variable(0), variable(1), variable(2)
    digest = sha256()
    a = add(constant(2), x)

    # U'(m/Z) > 0 for A>=2,m>=2,slack>=0.
    m = add(constant(2), y)
    h, e, zz, p, q, alpha, beta = parameters(a, m, z)
    t = add(multiply(alpha, zz), multiply(beta, m))
    derivative = add(scale(multiply(e, beta, t), 2),
                     scale(multiply(h, add(m, constant(-1)), q, zz), -2))
    positive_certificate("derivative", derivative, (113, 11, 84480, 16), digest)

    # At the sharper quadratic lower bound R, U(R)=(c0+c1*R)/(m-2).
    m = add(constant(3), y)
    h, e, _, p, q, alpha, beta = parameters(a, m, add(ONE, z))
    mm = add(m, constant(-1))
    m2 = add(m, constant(-2))
    a2 = multiply(e, beta, beta)
    a1 = add(scale(multiply(e, alpha, beta), 2),
             scale(multiply(h, mm, q), -2))
    a0 = add(multiply(e, alpha, alpha),
             scale(multiply(h, m, mm, p), -2))
    c0 = add(multiply(m2, a0), multiply(m, a2))
    c1 = add(multiply(m2, a1), scale(multiply(a, a2), -4))
    resultant = add(multiply(m2, c0, c0),
                    scale(multiply(a, c0, c1), -4),
                    scale(multiply(m, c1, c1), -1))
    positive_certificate("c0", c0, (89, 10, 44049, 8), digest)
    positive_certificate("resultant", resultant,
                         (515, 21, 9119127825, 256), digest)

    # The m=2 endpoint is a separate explicit cubic numerator.
    slack = add(ONE, z)
    t = add(scale(multiply(a, add(a, constant(-1))), 4),
            multiply(slack, add(scale(a, 4), ONE)))
    endpoint = add(multiply(t, t), scale(multiply(a, a, add(
        multiply(a, a), scale(multiply(a, slack), 2),
        multiply(slack, slack), scale(slack, -2))), -8))
    positive_certificate("m2", endpoint, (12, 4, 65, 8), digest)
    value = digest.hexdigest()
    assert value == EXPECTED_SHA256
    print(f"Combined first-ULC certificate sha256={value}")
    return value


def scalar_pq(a, d, m):
    e = (a + 1) * (2 * a + 3)
    p = (2 * e * d * d
         - 2 * (2 * a + 3) * ((1 + 3 * a) * m + a * (a - 1)) * d
         + a * ((9 * a + 11) * m * m + (6 * a * a + a - 7) * m
                + (a + 1) * (2 * a * a + 3)))
    q = (2 * e * (m - 1 - 2 * a) * d * d
         + 2 * (2 * a + 3) * m * ((5 * a + 1) * (a + 1)
                                  - (3 * a + 1) * m) * d
         + a * m * ((9 * a + 11) * m * m
                    - 6 * (2 * a + 3) * (a + 1) * m
                    + (a + 1) * (a + 4)))
    return p, q


def closed_first_three(a, d, m):
    assert a >= 2 and m >= 1 and d > a * m
    sequence = [1, 4 * a]
    for j in range(2, m + 1):
        value = 4 * a * sequence[-1] + (j - 2) * sequence[-2]
        assert value % j == 0
        sequence.append(value // j)
    center, previous = sequence[m], sequence[m - 1]
    slack = d - a * m
    h = a * (2 * a + 1)
    ell = h * (a + 1) * (2 * a + 3)
    alpha = m * slack * (2 * a + 1) + 2 * a * m * (m - 1) * (a - 1)
    beta = (m - 1) * slack * (2 * a + 1) + 2 * a * m * (m - 1) * (a - 1)
    p, q = scalar_pq(a, d, m)
    return (F(center), F(alpha * center + beta * previous, h),
            F((m - 1) * (m * p * center + q * previous), ell))


def check_independent_jets():
    root = Path(__file__).resolve().parents[1]
    sys.path.insert(0, str(root / "jacobi"))
    from verify_phase_two import (
        ONE as RATIONAL_ONE, R0, R1, R2, U1, U2,
        check_rational_expansions, coefficient, first_three as phase_two_jet, rational_add,
        rational_multiply, rational_scale,
    )
    sys.path.insert(0, str(root / "global_attack"))
    from verify_chambers import numerator, mask_oracle

    check_rational_expansions()

    def rational_power(value, exponent):
        result = RATIONAL_ONE
        for _ in range(exponent):
            result = rational_multiply(result, value)
        return result

    def jet(a, d, m):
        r0a = rational_power(R0, a)
        r0a1 = rational_power(R0, a - 1)
        r0a2 = rational_power(R0, a - 2)
        first = rational_add(
            rational_scale(rational_multiply(U1, r0a), d),
            rational_scale(rational_multiply(r0a1, R1), a))
        second = rational_add(
            rational_scale(rational_multiply(U2, r0a), d),
            rational_scale(rational_multiply(
                rational_multiply(U1, U1), r0a), comb(d, 2)))
        second = rational_add(second, rational_scale(rational_multiply(
            rational_multiply(U1, r0a1), R1), d * a))
        second = rational_add(second, rational_scale(
            rational_multiply(r0a1, R2), a))
        second = rational_add(second, rational_scale(rational_multiply(
            r0a2, rational_multiply(R1, R1)), comb(a, 2)))
        return tuple(coefficient(value, m) for value in (r0a, first, second))

    cases = masks = 0
    minimum = None
    for a in range(2, 9):
        for m in range(1, 13):
            for slack in (1, 2, 3):
                d = a * m + slack
                expected = closed_first_three(a, d, m)
                assert jet(a, d, m) == expected, (a, d, m)
                actual = numerator(d, a, m)
                assert tuple((actual + (0, 0, 0))[:3]) == expected, (a, d, m)
                g0, g1, g2 = expected
                ulc = g1 * g1 - 2 * g0 * g2
                assert ulc > 0
                normalized = ((2 * m + 1) * g1 * g1
                              + 4 * m * g0 * g1 - 4 * m * g0 * g2)
                assert normalized == 2 * m * ulc + g1 * g1 + 4 * m * g0 * g1
                q0 = g0
                q1 = g0 + g1 / (2 * m)
                q2 = g0 + 2 * g1 / (2 * m + 1) + g2 / (m * (2 * m + 1))
                assert q1 * q1 - q0 * q2 == normalized / (4 * m * m * (2 * m + 1))
                minimum = ulc if minimum is None else min(minimum, ulc)
                if a <= 4 and m <= 3 and slack == 1:
                    oracle = mask_oracle(d, a, m)
                    assert tuple((oracle + (0, 0, 0))[:3]) == expected
                    masks += 1
                cases += 1
    for a, m in ((7, 17), (8, 28), (20, 40)):
        d = a * m + 1
        expected = closed_first_three(a, d, m)
        assert tuple(numerator(d, a, m)[:3]) == expected
        assert expected[1] ** 2 > 2 * expected[0] * expected[2]
    outside = phase_two_jet(3, 2)
    assert outside == (32, -4, 24)
    assert outside[1] ** 2 - 2 * outside[0] * outside[2] == -1520
    assert numerator(3, 2, 2) == (4, 16, 20, 8)
    print(f"Independent rational jets and positive transfers: {cases} cases; "
          f"geometric subset oracles: {masks}; large probes: 3; "
          f"minimum first ULC slack={minimum}; PASS")
    print("First-resonance principal-channel obstruction (A,m,D)=(2,2,3): "
          "g=(32,-4,24), first ULC slack=-1520; PASS")


def main():
    if not __debug__:
        raise SystemExit("Run this proof checker without -O or -OO.")
    check_differential_identities()
    check_positive_certificates()
    check_independent_jets()
    print("First ULC and normalized n=1: all integer A>=2,m>=1,D>A*m. PASS")
    print("No all-j numerator ULC or all-n normalized-LC theorem is asserted.")


if __name__ == "__main__":
    main()
