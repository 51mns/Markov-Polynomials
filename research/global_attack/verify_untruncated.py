#!/usr/bin/env python3
"""Exact checks for the fixed-gap, untruncated symmetric-power recurrence."""

from collections import defaultdict
from itertools import product
from math import comb, gcd


def add(*polys):
    out = defaultdict(int)
    for poly in polys:
        for exp, value in poly.items():
            out[exp] += value
    return {exp: value for exp, value in out.items() if value}


def scale(poly, value):
    return {exp: value * coeff for exp, coeff in poly.items() if value * coeff}


def mul(left, right):
    if not left or not right:
        return {}
    out = defaultdict(int)
    for e, a in left.items():
        for f, b in right.items():
            out[tuple(x + y for x, y in zip(e, f))] += a * b
    return {exp: value for exp, value in out.items() if value}


def power(poly, n, zero, one):
    result = one
    while n:
        if n & 1:
            result = mul(result, poly)
        poly = mul(poly, poly)
        n >>= 1
    return result


ZERO3 = {}
ONE3 = {(0, 0, 0): 1}
U = {(1, 0, 0): 1}
V = {(0, 1, 0): 1}
W = {(0, 0, 1): 1}


def matrix_identity(n, zero, one):
    return [[one.copy() if i == j else zero.copy() for j in range(n)] for i in range(n)]


def matrix_add(left, right):
    return [[add(left[i][j], right[i][j]) for j in range(len(left))]
            for i in range(len(left))]


def matrix_mul(left, right):
    n = len(left)
    return [[add(*(mul(left[i][k], right[k][j]) for k in range(n)))
             for j in range(n)] for i in range(n)]


def matrix_power(matrix, n, zero=ZERO3, one=ONE3):
    result = matrix_identity(len(matrix), zero, one)
    while n:
        if n & 1:
            result = matrix_mul(result, matrix)
        matrix = matrix_mul(matrix, matrix)
        n >>= 1
    return result


def letter_matrices():
    A = [[V, U], [V, add(U, W)]]
    D = [[add(V, W), U], [V, U]]
    return A, D


def christoffel(a, b):
    # The floor/ceiling run description, including the two endpoint letters.
    return "".join(
        "A" * (((b * (j + 1) + a - 1) // a) - ((b * j + a - 1) // a)) + "D"
        for j in range(a)
    )


def block_data(a, gap):
    q, s = divmod(a - 1, gap)
    residue = gap
    long_flags = []
    blocks = []
    for _ in range(gap):
        long = residue <= s
        long_flags.append(int(long))
        n = q + 1 + int(long)
        blocks.append("A" + "DA" * (n - 1))
        residue = (residue - a) % gap or gap
    return q, s, long_flags, "".join(blocks)


def numerator(matrix):
    # P_H=(v,u)M_H(1,1)^T.
    return add(
        mul(V, add(matrix[0][0], matrix[0][1])),
        mul(U, add(matrix[1][0], matrix[1][1])),
    )


def direct_polynomial(a, gap):
    A, D = letter_matrices()
    M = matrix_identity(2, ZERO3, ONE3)
    for letter in christoffel(a, a + gap)[1:-1]:
        M = matrix_mul(M, A if letter == "A" else D)
    return numerator(M)


def block_polynomial(q, gap, s):
    # Expand each A Q^(q+c_j) as alpha A Q^c_j + beta A Q^(c_j+1).
    A, D = letter_matrices()
    Q = matrix_mul(D, A)
    _, _, flags, _ = block_data(q * gap + s + 1, gap)
    aq2 = matrix_mul(Q, Q)
    choices = [A, matrix_mul(A, Q), matrix_mul(A, aq2)]
    form = [{} for _ in range(gap + 1)]
    for bits in product((0, 1), repeat=gap):
        M = matrix_identity(2, ZERO3, ONE3)
        for c, bit in zip(flags, bits):
            M = matrix_mul(M, choices[c + bit])
        k = sum(bits)
        form[k] = add(form[k], numerator(M))

    tau = mul(add(U, V), add(U, V, W))
    delta = mul(mul(U, V), power(W, 2, ZERO3, ONE3))
    alpha, beta = ONE3, ZERO3
    for _ in range(q):
        alpha, beta = scale(mul(delta, beta), -1), add(alpha, mul(tau, beta))
    return add(*(mul(form[k], mul(power(alpha, gap - k, ZERO3, ONE3),
                                 power(beta, k, ZERO3, ONE3)))
                 for k in range(gap + 1)))


def divide_exact(poly, n):
    assert all(value % n == 0 for value in poly.values())
    return {exp: value // n for exp, value in poly.items() if value // n}


ZERO2 = {}
ONE2 = {(0, 0): 1}
TAU = {(1, 0): 1}
DELTA = {(0, 1): 1}


def sym_power_matrix(degree):
    # State coordinate k is alpha^(degree-k) beta^k.
    n = degree + 1
    S = [[{} for _ in range(n)] for _ in range(n)]
    for k in range(n):
        for j in range(k + 1):
            coeff = mul(power(TAU, k - j, ZERO2, ONE2),
                        power(scale(DELTA, -1), degree - k, ZERO2, ONE2))
            coeff = scale(coeff, comb(k, j))
            target = degree - j
            S[k][target] = add(S[k][target], coeff)
    return S


def charpoly_coefficients(matrix):
    # Faddeev-LeVerrier over Z[tau,delta]; returns [1,c1,...,cn].
    n = len(matrix)
    B = matrix_identity(n, ZERO2, ONE2)
    coeffs = [ONE2]
    for k in range(1, n + 1):
        SB = matrix_mul(matrix, B)
        trace = add(*(SB[i][i] for i in range(n)))
        ck = scale(divide_exact(trace, k), -1)
        coeffs.append(ck)
        B = matrix_add(SB, [[ck if i == j else {} for j in range(n)] for i in range(n)])
    assert all(not entry for row in B for entry in row)
    return coeffs


def substitute_tau_delta(poly, tau, delta):
    out = {}
    for (it, idelta), coeff in poly.items():
        term = scale(mul(power(tau, it, ZERO3, ONE3),
                         power(delta, idelta, ZERO3, ONE3)), coeff)
        out = add(out, term)
    return out


def evaluate(poly, values):
    return sum(coeff * __import__("math").prod(value ** exp for value, exp in zip(values, exps))
               for exps, coeff in poly.items())


def numeric_numerator(a, gap, values):
    u, v, w = values
    A = ((v, u), (v, u + w))
    D = ((v + w, u), (v, u))
    M = ((1, 0), (0, 1))
    for letter in christoffel(a, a + gap)[1:-1]:
        X = A if letter == "A" else D
        M = tuple(tuple(sum(M[i][k] * X[k][j] for k in range(2))
                        for j in range(2)) for i in range(2))
    return v * (M[0][0] + M[0][1]) + u * (M[1][0] + M[1][1])


def check_full_block_formula():
    cases = 0
    for gap in range(1, 5):
        for s in range(gap):
            if gcd(s + 1, gap) != 1:
                continue
            for q in (1, 2, 3):
                a = q * gap + s + 1
                _, _, _, block_word = block_data(a, gap)
                assert block_word == christoffel(a, a + gap)[1:-1]
                assert block_polynomial(q, gap, s) == direct_polynomial(a, gap)
                cases += 1
    print(f"Untruncated block expansion equals direct 3-variable P for {cases} cases (gap<=4).")


def check_DA_invariants():
    A, D = letter_matrices()
    Q = matrix_mul(D, A)
    tau = mul(add(U, V), add(U, V, W))
    delta = mul(mul(U, V), power(W, 2, ZERO3, ONE3))
    assert add(Q[0][0], Q[1][1]) == tau
    determinant = add(mul(Q[0][0], Q[1][1]), scale(mul(Q[0][1], Q[1][0]), -1))
    assert determinant == delta
    Q2 = matrix_mul(Q, Q)
    lhs = matrix_add(matrix_add(Q2, [[scale(mul(tau, Q[i][j]), -1) for j in range(2)]
                                      for i in range(2)]),
                      [[delta if i == j else {} for j in range(2)] for i in range(2)])
    assert all(not entry for row in lhs for entry in row)
    assert charpoly_coefficients(sym_power_matrix(1)) == [ONE2, scale(TAU, -1), DELTA]
    print("DA trace, determinant, Cayley-Hamilton identity, and the degree-2 Sym^1 polynomial checked.")


def check_recurrences():
    # Exact polynomial recurrence for P_q, on small families; numeric checks extend it.
    cases = 0
    for gap in range(1, 5):
        coeffs = charpoly_coefficients(sym_power_matrix(gap))
        tau = mul(add(U, V), add(U, V, W))
        delta = mul(mul(U, V), power(W, 2, ZERO3, ONE3))
        coeffs3 = [substitute_tau_delta(c, tau, delta) for c in coeffs]
        for s in range(gap):
            if gcd(s + 1, gap) != 1:
                continue
            last_q = gap + 3
            P = {q: direct_polynomial(q * gap + s + 1, gap)
                 for q in range(1, last_q + 1)}
            for q0 in (1, 2):
                relation = add(*(mul(coeffs3[j], P[q0 + gap + 1 - j])
                                 for j in range(gap + 2)))
                assert not relation
                cases += 1
    print(f"Sym^D characteristic recurrences verified as polynomial identities: {cases}.")

    # Scalar tensor-square recurrence and the length-index obstruction at (1,1,1).
    scalar_cases = 0
    for gap in range(1, 7):
        for s in range(gap):
            if gcd(s + 1, gap) != 1:
                continue
            pchar = charpoly_coefficients(sym_power_matrix(gap))
            mchar = charpoly_coefficients(sym_power_matrix(2 * gap))
            tau0, delta0 = 6, 1
            peval = [evaluate(c, (tau0, delta0)) for c in pchar]
            meval = [evaluate(c, (tau0, delta0)) for c in mchar]
            qmax = 2 * gap + 5
            values = {q: numeric_numerator(q * gap + s + 1, gap, (1, 1, 1))
                      for q in range(1, qmax + 1)}
            for q0 in (1, 2):
                assert sum(peval[j] * values[q0 + gap + 1 - j]
                           for j in range(gap + 2)) == 0
            turan = {q: values[q] ** 2 - values[q - 1] * values[q + 1]
                     for q in range(2, qmax)}
            for q0 in (2, 3):
                assert sum(meval[j] * turan[q0 + 2 * gap + 1 - j]
                           for j in range(2 * gap + 2)) == 0
            scalar_cases += 1
    pell = [numeric_numerator(q + 1, 1, (1, 1, 1)) for q in range(1, 6)]
    assert pell == [29, 169, 985, 5741, 33461]
    assert [pell[q] ** 2 - pell[q - 1] * pell[q + 1] for q in range(1, 4)] == [-4] * 3
    print(f"Scalar P and tensor-square recurrences checked in {scalar_cases} families;")
    print("gap=1 at (u,v,w)=(1,1,1): P_q=[29,169,985,5741,33461], q-Turan=-4.")


def check_spatial_directions():
    # These are the three coefficient directions in (i,k), on the full polynomial.
    directions = ((1, 0), (0, 1), (1, -1))
    checked = 0
    minima = {direction: None for direction in directions}
    for gap in range(1, 4):
        for s in range(gap):
            if gcd(s + 1, gap) != 1:
                continue
            for q in (1, 2):
                a, b = q * gap + s + 1, q * gap + s + 1 + gap
                poly = direct_polynomial(a, gap)
                degree = a + b - 1

                def coeff(i, k):
                    j = degree - i - k
                    if min(i, j, k) < 0:
                        return 0
                    return poly.get((i, j, k), 0)

                for (i, j, k), center in poly.items():
                    assert i + j + k == degree and center > 0
                    for di, dk in directions:
                        gap_value = center ** 2 - coeff(i - di, k - dk) * coeff(i + di, k + dk)
                        assert gap_value >= 0
                        old = minima[(di, dk)]
                        minima[(di, dk)] = gap_value if old is None else min(old, gap_value)
                        checked += 1
    print(f"Full-polynomial spatial minors checked: {checked}; minima by direction {minima}.")


if __name__ == "__main__":
    check_DA_invariants()
    check_full_block_formula()
    check_recurrences()
    check_spatial_directions()
