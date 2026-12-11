#!/usr/bin/env python3
"""Exact block and word checks, plus finite saddle-point diagnostics."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import exp, hypot, log, pi, sqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from verify_markov import christoffel, direct_numerator


def block_exponents(word, start, end):
    values = []
    for interior in product((0, 1), repeat=2):
        states = (start, *interior, end)
        transitions = []
        for src, dst, glyph in zip(states, states[1:], word):
            choices = [(dst, 0)]
            if src == dst == int(glyph == "A"):
                choices.append((0, 1))
            transitions.append(choices)
        for choices in product(*transitions):
            values.append(tuple(map(sum, zip(*choices))))
    return values


def check_blocks():
    count = 0
    for letters in product("AD", repeat=3):
        for start, end in product((0, 1), repeat=2):
            values = block_exponents(letters, start, end)
            h = int(letters[1] == "A")
            witnesses = ((2*h+end, 0), (1+end, 0), (h+end, 1))
            assert len(set(witnesses)) == 3 and all(w in values for w in witnesses)
            assert len(values) <= 32
            count += 1
    print(f"Conditional three-letter witnesses verified in all {count} boundary and word cases.")


def mechanical_block(phase, slope, length):
    return "".join("D" if (phase + j*slope)//1 - (phase + (j-1)*slope)//1 else "A"
                   for j in range(1, length+1))


def phase_frequencies(slope, length):
    cuts = {Fraction(1), *[(-j*slope) % 1 for j in range(length+1)]}
    cuts = sorted(cuts)
    result = Counter()
    for left, right in zip(cuts, cuts[1:]):
        result[mechanical_block(left, slope, length)] += right-left
    return result


def check_mechanical_frequencies():
    fractions = ((1, 13), (3, 4), (3, 5), (14, 29), (21, 34),
                 (34, 55), (55, 89), (56, 111), (89, 144))
    for a, b in fractions:
        word = christoffel(a, b)
        size = len(word)
        slope = Fraction(a, size)
        assert len(word) == a+b and word == mechanical_block(Fraction(), slope, size)
        doubled = word+word
        for length in (1, 2, 4, 8):
            counts = Counter(doubled[j:j+length] for j in range(size))
            frequencies = {block: Fraction(value, size) for block, value in counts.items()}
            assert frequencies == phase_frequencies(slope, length)
    print(f"Exact rotation-frequency identities: {len(fractions)*4} checks.")


def grouped_components(a, b, deficit):
    """Small witness only. Enumerate configurations independently of the gap formula."""
    from itertools import combinations
    from verify_markov import choose

    H = christoffel(a, b)[1:-1]
    degree = a+deficit
    result = {}
    for selected in combinations(range(len(H)), b-1-deficit):
        marks = set(selected)
        runs = [H[j] for j in selected if j-1 not in marks]
        if any(j+1 in marks and H[j] != H[j+1] for j in selected):
            continue
        components = sum(H[j] == "D" and (j-2 not in marks or H[j-2] != "D")
                         for j in selected)
        row = result.setdefault(components, [0]*(degree+1))
        for j in range(degree+1):
            row[j] += choose(degree-len(runs), j-runs.count("D"))
    return result


def check_mixture():
    F, G = (grouped_components(3, 4, 1)[c] for c in (0, 1))
    assert (F, G) == ([3, 6, 3, 0, 0], [0, 2, 5, 4, 1])
    z = Fraction(1, 10)
    mixed = [a+z*b for a, b in zip(F, G)]
    assert mixed[3]**2 - mixed[2]*mixed[4] == -3*z+11*z*z < 0
    print("3/4 component-fugacity obstruction verified: -3z+11z^2 at j=3.")


def moments(entries, s, t, target):
    i0, k0 = target
    weights = [exp(log_c+s*i+t*k) for i, k, log_c in entries]
    total = sum(weights)
    i = sum(w*(x-i0) for w, (x, _, _) in zip(weights, entries)) / total
    k = sum(w*(y-k0) for w, (_, y, _) in zip(weights, entries)) / total
    ii = sum(w*(x-i0-i)**2 for w, (x, _, _) in zip(weights, entries)) / total
    kk = sum(w*(y-k0-k)**2 for w, (_, y, _) in zip(weights, entries)) / total
    ik = sum(w*(x-i0-i)*(y-k0-k) for w, (x, y, _) in zip(weights, entries)) / total
    return i, k, ii, ik, kk, log(total)


def check_saddle(a, b):
    coeffs = direct_numerator(christoffel(a, b))
    entries = [(i, k, log(c)) for (i, k), c in coeffs.items()]
    raw_i, raw_k, *_ = moments(entries, 0, 0, (0, 0))
    point = (round(raw_i), round(raw_k))
    s = t = 0.0
    for _ in range(8):
        i, k, ii, ik, kk, _ = moments(entries, s, t, point)
        if hypot(i, k) < 1e-10:
            break
        determinant = ii*kk-ik*ik
        s -= (kk*i-ik*k)/determinant
        t -= (ii*k-ik*i)/determinant
    else:
        raise AssertionError("Saddle iteration did not converge")

    u, w = point
    center = coeffs[point]
    p0 = exp(log(center)+s*u+t*w-moments(entries, s, t, point)[-1])
    determinant = ii*kk-ik*ik
    ratios = []
    for du, dw in ((1, 0), (1, -1), (0, -1)):
        left, right = coeffs[u-du, w-dw], coeffs[u+du, w+dw]
        assert center**2 > left*right
        # Difference relative to p0, to reduce the size of intermediate numbers.
        l = exp(log(left)-log(center)-s*du-t*dw)
        r = exp(log(right)-log(center)+s*du+t*dw)
        gaussian_curvature = (kk*du*du-2*ik*du*dw+ii*dw*dw)/determinant
        ratios.append((2-l-r)/gaussian_curvature)
    print(f"{a}/{b} point={point}, tilted p0/Gaussian={p0*2*pi*sqrt(determinant):.6f}, "
          f"curvature ratios={','.join(f'{r:.6f}' for r in ratios)}; three exact minors positive.")


if __name__ == "__main__":
    check_blocks()
    check_mechanical_frequencies()
    check_mixture()
    print("Numerical saddle diagnostics (diagonal, horizontal, vertical):")
    for a, b in ((14, 29), (21, 34), (27, 64), (34, 55), (53, 107), (55, 89)):
        check_saddle(a, b)
