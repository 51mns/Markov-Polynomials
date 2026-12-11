#!/usr/bin/env python3
"""Exact checks in Z[u,w] with v=1. Homogeneity determines the exponent of v."""

from collections import defaultdict
from itertools import combinations
from math import comb, gcd

ONE = {(0, 0): 1}
SUM = {(0, 0): 1, (1, 0): 1}


def add(*polynomials):
    result = defaultdict(int)
    for polynomial in polynomials:
        for exponent, coefficient in polynomial.items():
            result[exponent] += coefficient
    return {exponent: coefficient for exponent, coefficient in result.items() if coefficient}


def multiply(left, right):
    result = defaultdict(int)
    for (i, k), a in left.items():
        for (j, l), b in right.items():
            result[i + j, k + l] += a * b
    return {exponent: coefficient for exponent, coefficient in result.items() if coefficient}


def scale(polynomial, factor):
    return {exponent: factor * coefficient for exponent, coefficient in polynomial.items()
            if factor * coefficient}


def shift(polynomial, u=0, w=0):
    return {(i + u, k + w): coefficient for (i, k), coefficient in polynomial.items()}


def christoffel(a, b):
    ceilings = [(b * h + a - 1) // a for h in range(a + 1)]
    return "".join("A" * (end - start) + "D" for start, end in zip(ceilings, ceilings[1:]))


def direct_numerator(full_word):
    # Propagate the first row of the full matrix product.
    left, right = ONE, {}
    for letter in full_word:
        common = add(left, right)
        if letter == "A":
            left, right = common, add(shift(common, u=1), shift(right, w=1))
        else:
            left, right = add(common, shift(left, w=1)), shift(common, u=1)
    assert all(i >= 1 for i, _ in right)
    return shift(right, u=-1)


def pair(interior):
    # Multiply the column (1,1)^t by the interior matrix.
    s, t = ONE, ONE
    for letter in reversed(interior):
        common = add(s, shift(t, u=1))
        if letter == "A":
            s, t = common, add(common, shift(t, w=1))
        else:
            s, t = add(common, shift(s, w=1)), common
    return s, t


def pair_minor(left, right):
    return add(multiply(left[0], right[1]), scale(multiply(left[1], right[0]), -1))


def half_square_parts(full_word):
    interior = full_word[1:-1]
    middle = len(interior) // 2
    s, t = pair(interior[:middle][::-1])
    if len(interior) % 2 == 0:
        return multiply(s, s), shift(multiply(t, t), u=1)
    common = add(s, shift(t, u=1))
    if interior[middle] == "A":
        return multiply(common, common), shift(multiply(t, t), u=1, w=1)
    return multiply(common, common), shift(multiply(s, s), w=1)


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def marked_coefficient(interior, count):
    result = defaultdict(int)
    for marks in combinations(range(len(interior)), count):
        runs = []
        for index, position in enumerate(marks):
            letter = interior[position]
            if index == 0 or position != marks[index - 1] + 1:
                runs.append(letter)
            elif runs[-1] != letter:
                break
        else:
            free = len(interior) + 1 - count - len(runs)
            for i in range(free + 1):
                result[runs.count("A") + i] += comb(free, i)
    return result


def diagonal(poly, total_degree, w_degree):
    return tuple(poly.get((i, w_degree), 0) for i in range(total_degree - w_degree + 1))


def smooth(coefficients, times):
    degree = times + len(coefficients) - 1
    return tuple(sum(c * choose(times, i - j) for j, c in enumerate(coefficients))
                 for i in range(degree + 1))


def log_concave(values):
    return all(y * y >= x * z for x, y, z in zip(values, values[1:], values[2:]))


def check_diagonals():
    checked = 0
    for b in range(2, 17):
        for a in range(1, b):
            if gcd(a, b) != 1:
                continue
            word = christoffel(a, b)
            interior = word[1:-1]
            assert interior == interior[::-1]
            numerator = direct_numerator(word)
            assert add(*half_square_parts(word)) == numerator
            n, m, t = b - 1, a - 1, b - a - 1
            degree = a + b - 1
            for k in (2, 3):
                values = diagonal(numerator, degree, k)
                marked = marked_coefficient(interior, k)
                assert values == tuple(marked[i] for i in range(len(values)))
                assert log_concave(values)
            if a + b >= 5:
                quadratic = (choose(m, 2), n * m + t - 2 * m, choose(n, 2))
                assert smooth(quadratic, a + b - 5) == diagonal(numerator, degree, 2)
            if a + b >= 7:
                r = m - 3 * t - 1 if t < m else t - 3 * m - 1
                triple_count = sum({"AAA": 1, "AAD": -1, "DAA": -1, "DAD": 1}.get(
                    interior[i:i + 3], 0) for i in range(len(interior) - 2))
                assert r == triple_count
                cubic = (
                    choose(m, 3),
                    n * choose(m, 2) + t * m - 2 * m * (m - 1) + r,
                    choose(n, 2) * m + t * (n - 2) - 2 * m * (n - 1) + m,
                    choose(n, 3),
                )
                assert smooth(cubic, a + b - 7) == diagonal(numerator, degree, 3)
            checked += 1
    print(f"Matrix, palindrome squares, marked runs and diagonals agree for {checked} fractions.")


def check_farey():
    fractions = [(a, b) for b in range(1, 11) for a in range(1, b + 1) if gcd(a, b) == 1]
    checked = 0
    for (a, b), (c, d) in combinations(sorted(fractions), 2):
        if abs(b * c - a * d) != 1:
            continue
        left, right = christoffel(a, b), christoffel(c, d)
        if b * c - a * d == -1:
            left, right = right, left
        child = christoffel(a + c, b + d)
        assert child == left + right
        u, v, h = left[1:-1], right[1:-1], child[1:-1]
        left_pair, right_pair, child_pair = pair(u), pair(v), pair(h)
        p, q = direct_numerator(left), direct_numerator(right)
        base = multiply(SUM, multiply(p, q))
        correction_d = shift(multiply(left_pair[0], q), w=1)
        correction_a = shift(multiply(p, right_pair[1]), u=1, w=1)
        assert direct_numerator(child) == add(base, correction_d, correction_a)
        assert pair_minor(child_pair, left_pair) == shift(q, u=u.count("D"), w=len(u) + 1)
        assert pair_minor(right_pair, child_pair) == shift(p, u=v.count("D"), w=len(v) + 1)
        checked += 1
    print(f"Exact concatenation, numerator and two pair determinants agree for {checked} Farey joins.")


def vertex_triple(poly, total_degree, coordinates):
    return tuple(poly.get((i, total_degree - i - j), 0) for i, j in coordinates)


def minor(triple):
    a, b, c = triple
    return b * b - a * c


def mixed_minor(left, right):
    a, b, c = left
    d, e, f = right
    return 2 * b * e - a * f - d * c


def log_concave_in_three_directions(poly, degree):
    for k in range(degree + 1):
        if not log_concave(diagonal(poly, degree, k)):
            return False
    for fixed in range(degree + 1):
        for direction in (0, 1):
            coordinates = [(i, fixed) if direction == 0 else (fixed, i)
                           for i in range(degree - fixed + 1)]
            if not log_concave(vertex_triple(poly, degree, coordinates)):
                return False
    return True


def check_farey_witness():
    left, right, child = christoffel(2, 3), christoffel(3, 4), christoffel(5, 7)
    assert left + right == child
    p, q = direct_numerator(left), direct_numerator(right)
    s_left, _ = pair(left[1:-1])
    _, t_right = pair(right[1:-1])
    parts = (
        multiply(SUM, multiply(p, q)),
        shift(multiply(s_left, q), w=1),
        shift(multiply(p, t_right), u=1, w=1),
    )
    actual = direct_numerator(child)
    assert add(*parts) == actual
    assert all(log_concave_in_three_directions(poly, 11) for poly in (*parts, actual))
    coordinates = ((3, 3), (4, 2), (5, 1))
    first, second, third = (vertex_triple(poly, 11, coordinates) for poly in parts)
    assert (first, second, third) == ((0, 0, 1), (1, 2, 1), (3, 10, 12))
    assert (minor(first), minor(second), minor(third)) == (0, 3, 64)
    assert (mixed_minor(first, second), mixed_minor(first, third),
            mixed_minor(second, third)) == (-1, -3, 25)
    assert minor(vertex_triple(actual, 11, coordinates)) == 88
    reweighted = add(scale(parts[0], 24), parts[1], parts[2])
    assert vertex_triple(reweighted, 11, coordinates) == (4, 12, 37)
    assert minor(vertex_triple(reweighted, 11, coordinates)) == -4
    print("5/7 at i+j=6: mixed minors (-1, -3, 25), sum 88, weights (24, 1, 1) give -4.")


def check_examples():
    word = christoffel(3, 19)
    coords = ((1, 15), (1, 16), (1, 17))
    f, g = (vertex_triple(part, 21, coords) for part in half_square_parts(word))
    assert f == (20, 28, 40) and g == (8, 12, 12)
    mixed = mixed_minor(f, g)
    total = vertex_triple(direct_numerator(word), 21, coords)
    assert (minor(f), minor(g), mixed, minor(total)) == (-16, 48, 112, 144)
    print(f"3/19, i=1 and j=15..17: {f} + {g} = {total}, minors -16 + 48 + 112 = 144.")

    p = direct_numerator(christoffel(3, 8))
    target = (8, 34, 108)
    lines = []
    for i, k in p:
        j = 10 - i - k
        for di, dj in ((1, 0), (0, 1), (1, -1)):
            coordinates = tuple((i + step * di, j + step * dj) for step in range(3))
            if vertex_triple(p, 10, coordinates) == target:
                lines.append(coordinates)
    assert lines
    assert minor(target) == 292
    print(f"3/8 total {target} at {lines}, minor 292.")


if __name__ == "__main__":
    check_diagonals()
    check_farey()
    check_examples()
    check_farey_witness()
