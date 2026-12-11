#!/usr/bin/env python3
"""Exact diagnostics for slanted shear reductions and two-defect corners."""

from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from frontier.verify_boundary import slanted_gauge
from next_frontier.verify_next import paths
from verify_markov import add, christoffel, direct_numerator, multiply, shift


def compressed_slant(a, b, word):
    cap = a-1
    delta = b-a
    residue, seen_d = delta, 0
    cuts = word[1:-1].replace("AA", "A|A").split("|")
    assert len(cuts) == delta
    left = right = {(0, 0): 1}
    for block in cuts:
        n = (len(block)+1)//2
        assert block == "A" + "DA"*(n-1)
        last_r = residue + (n-1)*delta
        profile = {(j, j*delta): 2 if j < n-1 else 1 for j in range(n)}
        down = shift(profile, seen_d+1, residue)
        up = shift(profile, -seen_d-n+1, b-last_r)
        left = add(left, multiply(right, down))
        left = {key: count for key, count in left.items() if key[1] <= cap}
        right = add(right, multiply(left, up))
        right = {key: count for key, count in right.items() if key[1] <= cap}
        residue += (n-1)*delta-a
        seen_d += n-1
    assert residue == 0 and seen_d == a-1
    return add(left, shift(right, u=a))


def check_compression():
    pairs = ((3, 4), (3, 5), (5, 7), (7, 11), (13, 18), (13, 21),
             (21, 34), (29, 43), (34, 55), (35, 69))
    pell = 0
    for a, b in pairs:
        word = christoffel(a, b)
        assert compressed_slant(a, b, word) == slanted_gauge(a, b, word, cap=a-1)
    for a in (3, 4, 7, 12, 29, 48, 73):
        totals = Counter()
        for (_, h), c in slanted_gauge(a, a+1, christoffel(a, a+1), cap=a+1).items():
            totals[h] += c
        assert [totals[h] for h in range(1, a)] == [4*h for h in range(1, a)]
        assert (totals[a-1], totals[a], totals[a+1]) == (4*a-4, 4*a-2, 8*a-10)
        assert totals[a]**2 - totals[a-1]*totals[a+1] == -4*(4*a*a-14*a+9) < 0
        pell += 1
    print(f"Exact two-variable z^a truncation: {len(pairs)} slopes; Pell height obstruction: {pell} slopes.")


def shear_choices(a, b):
    H = christoffel(a, b)[1:-1]
    r, d = b-a, 0
    for char in H:
        if char == "A":
            yield "L", d+1, r
            yield "U", -d, b-r
            r -= a
        else:
            yield "U", -d-1, -r
            yield "L", d+1, a+r
            r += b
            d += 1


def check_covariance():
    cases = 0
    for a, b in ((2, 3), (3, 5), (3, 4)):
        factors = tuple(shear_choices(a, b))
        directions = [direction for direction, _, _ in factors] + ["L"]
        selections = []
        transformed = set()
        for start in (0, 1):
            for picks in product((0, 1), repeat=len(factors)):
                state = start
                for (direction, _, _), pick in zip(factors, picks):
                    if pick:
                        if state != int(direction == "L"):
                            break
                        state = 1-state
                else:
                    path = (*picks, state)
                    selections.append(path)
                    bits = tuple(x if d == "L" else 1-x for d, x in zip(directions, path))
                    transformed.add((1-start, *bits))
        Z = len(selections)
        u_count = directions[:-1].count("U")
        prefix_profiles = set()
        for bits in product((0, 1), repeat=len(directions)+1):
            if sum(bits) != u_count+1:
                continue
            prefix = bits[0]
            ups = 0
            for direction, bit in zip(directions[:-1], bits[1:]):
                ups += direction == "U"
                prefix += bit
                if not ups <= prefix <= ups+1:
                    break
            else:
                prefix_profiles.add(bits)
        assert transformed == prefix_profiles
        totals = [sum(p[i] for p in selections) for i in range(len(directions))]
        for i, di in enumerate(directions):
            for j in range(i+1, len(directions)):
                pair = sum(p[i]*p[j] for p in selections)
                covariance = Z*pair-totals[i]*totals[j]
                assert (covariance < 0) if di == directions[j] else (covariance > 0)
                cases += 1
                if (a, b, i, j) == (2, 3, 0, 1):
                    assert Fraction(covariance, Z*Z) == Fraction(25, 841)
        if (a, b) == (2, 3):
            low = [p for p in selections
                   if sum(x*h for x, (_, _, h) in zip(p, factors)) == 1]
            assert len(low) == 4
            assert (Fraction(sum(p[0]*(1-p[2]) for p in low), 4)
                    - Fraction(sum(p[0] for p in low), 4)
                    * Fraction(sum(1-p[2] for p in low), 4)) == Fraction(1, 16)
    print(f"Width-one subset support and {cases} covariance signs checked; fixed-height sign reversal reproduced.")


def check_corners():
    cases = 0
    for g, h in ((0, 0), (0, 4), (1, 5), (3, 2)):
        word = "D" + "A"*g + "D" + "A"*h + "D"
        for start, end in product((0, 1), repeat=2):
            support = {e for _, _, e in paths(word, (start, end))}
            assert min(i for i, _ in support) == end
            assert {(end, 0), (end+1, 0), (end, 1)} <= support
            cases += 1

    comparisons = 0
    for a, b in ((1, 101), (3, 17), (13, 34), (34, 55), (55, 89)):
        word = christoffel(a, b)
        coefficients = direct_numerator(word)
        for swapped in (False, True):
            n = b-1 if swapped else a-1
            degree = a+b-1
            grid = ({(degree-i-k, k): c for (i, k), c in coefficients.items()}
                    if swapped else coefficients)
            if n < 3:
                continue
            d = max(2, n//5)
            points = {(0, 0), (1, 1), (2, 3), (1, d), (d, 1), (d, d)}
            for i, k in sorted(points):
                center = grid.get((i, k), 0)
                assert center > 0
                for di, dk in ((1, 0), (0, 1), (1, -1)):
                    assert center**2 > grid.get((i+di, k+dk), 0)*grid.get((i-di, k-dk), 0)
                    comparisons += 1
    print(f"Two-defect three-path support: {cases} fixed-endpoint cases; {comparisons} exact corner minors.")


def check_short_face_intensity():
    def direct_intensity(a, b, w):
        left0, left1, right0, right1 = 1, 0, 0, 1
        for letter in christoffel(a, b)[1:-1]:
            common0, common1 = left0+right0, left1+right1
            if letter == "A":
                left0, left1 = common0, common1
                right0, right1 = w*right0, common0+w*right1
            else:
                left0, left1 = (1+w)*left0+right0, (1+w)*left1+right1
                right0, right1 = 0, common0
        return (left1+right1)/(left0+right0)

    def closed_intensity(a, b, w):
        q, r = divmod(b, a)

        def terms(g):
            series = sum(w**j for j in range(g))
            integral = sum((g-1-j)*w**j for j in range(g-1))
            return (integral+(w+2)*series/(1+w)+w**g/(1+w),
                    integral+2*series/(1+w)+w**g/(1+w)**2)

        end, inner = terms(q)
        return 2*end+(a-r-1)*inner+(r-1)*terms(q+1)[1]

    for a, b in ((2, 3), (3, 5), (5, 26), (7, 50), (15, 226)):
        for w in (Fraction(1, 3), Fraction(1, 2), Fraction(1), Fraction(2)):
            assert direct_intensity(a, b, w) == closed_intensity(a, b, w)
        q, r = divmod(b, a)
        assert direct_intensity(a, b, Fraction(1)) == (
            Fraction(a*q*(q+1), 2)+r*(q+1)+Fraction(a-2, 4)
        )
    print("Short-face intensity: 20 exact rational identities and 5 critical identities.")


if __name__ == "__main__":
    check_compression()
    check_covariance()
    check_corners()
    check_short_face_intensity()
