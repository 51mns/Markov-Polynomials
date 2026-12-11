"""Integer certificates for the strip h < a-D and the residue numerators."""
from itertools import product
from math import comb, gcd
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify_markov import christoffel, direct_numerator


def add_shear(target, source, exponent):
    for (p, v), coefficient in source.items():
        key = p+1, v+exponent
        target[key] = target.get(key, 0) + 2*coefficient


def numerators(d, residue):
    """Sum rational terms then bring each section to its common denominator."""
    low = {(0, 0): 1}
    high = low.copy()
    for j in range(d):
        add_shear(low, high, d-(j*residue % d))
        add_shear(high, low, ((j+1)*residue % d) or d)
    # The all-lower-state path in the grouped matrices supplies the lone constant.
    polynomials = {residue*m % d: [0]*(2*m+1) for m in range(1, d+1)}
    low[0, 0] -= 1  # Either constant can be subtracted before summing the two rows.
    for terms in (low, high):
        for (p, v), c in terms.items():
            denominator_shift, s = divmod(v, d)
            coefficients = polynomials[s]
            missing = len(coefficients)-1-p
            assert missing >= 0
            for j in range(missing+1):
                coefficients[denominator_shift+j] += c*(-1)**j*comb(missing, j)
    return polynomials


def from_states(d, residue):
    polynomials = {residue*m % d: [0]*(2*m+1) for m in range(1, d+1)}
    for word in product((0, 1), repeat=d):
        m = sum(word)
        if m == 0:
            continue
        p, cost = 0, 0
        for j in range(1, d):
            if word[j] == word[j-1]:
                continue
            r = -j*residue % d
            cost += r if word[j] else d-r
            p += 1
        n, s = divmod(cost, d)
        assert s == m*residue % d
        for j in range(2*m-p+1):
            polynomials[s][n+j] += 2**p*comb(2*m-p, j)
    return polynomials


def check_sections():
    phases = certificates = 0
    for d in range(1, 33):
        for a0 in range(d):
            if gcd(a0, d) != 1:
                continue
            polys = numerators(d, a0)
            phases += 1
            if d <= 10:
                assert polys == from_states(d, a0)
            for s, values in polys.items():
                if s == 0:
                    assert values == [comb(2*d, j) for j in range(2*d+1)]
                    continue
                while values[-1] == 0:
                    values.pop()
                assert min(values) > 0
                assert all(v*v >= lo*hi for lo, v, hi in zip(values, values[1:], values[2:]))
                certificates += 1
    assert numerators(5, 2)[1] == [4, 64, 184, 224, 132, 32, 0]
    print(f"Whole low-strip certificates: {phases} Euclidean phases, {certificates} nonzero residue numerators, D=1..32.")


def check_matrix():
    count = 0
    for a, d in ((9, 1), (13, 2), (19, 3), (23, 4), (22, 5), (41, 9),
                 (39, 14), (49, 16), (53, 32), (71, 33), (73, 34)):
        poly = direct_numerator(christoffel(a, a+d))
        section = numerators(d, a % d)
        for h in range(1, a):
            n, s = divmod(h, d)
            m = (s*pow(a, -1, d) % d) or d
            c = sum(g*comb(n-j+2*m-1, 2*m-1) for j, g in enumerate(section[s]) if j <= n)
            i = h*pow(d, -1, a) % a
            k = a-1+(d*i-h)//a
            assert c == poly[i, k]
            count += 1
    print(f"Direct Christoffel-matrix coefficients matched: {count} nonzero heights.")

    a, d = 19, 3
    poly = direct_numerator(christoffel(a, a+d))
    values = [poly[i, 18] for i in (5, 6, 7)]
    assert values == [2364, 5336, 10868]
    assert values[1]**2-values[0]*values[2] == 2780944
    section = numerators(d, a % d)[0]
    predicted = sum(g*comb(7-j+2*d-1, 2*d-1) for j, g in enumerate(section))
    assert predicted == 10836 and values[2]-predicted == 32
    print("Across the cutoff at (a,b)=(19,22): predicted 10836, actual 10868, minor 2780944.")


if __name__ == "__main__":
    check_sections()
    check_matrix()
