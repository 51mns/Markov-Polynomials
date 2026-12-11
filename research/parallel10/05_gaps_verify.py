"""Finite checks of the fixed-residue, large-gap transfer; not an asymptotic proof."""

from fractions import Fraction as F
from itertools import product
from math import ceil, comb, exp, gcd, log, sqrt
import cmath


def mul(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(2)) for j in range(2)]
            for i in range(2)]


def rowmul(v, a):
    return [sum(v[k] * a[k][j] for k in range(2)) for j in range(2)]


def matrix_partition(d, r, y, t):
    ybar = y / (1 - t) ** 2
    regular = [[1, 2*ybar], [2*t, ybar*(1+t)**2]]
    insertion = [[t, 0], [0, 1]]
    row = [t, ybar*(1+t)]
    for j in range(1, d):
        row = rowmul(row, regular)
        eps = ((j+1)*r+d-1)//d - (j*r+d-1)//d
        if eps:
            row = rowmul(row, insertion)
    return row[0] + row[1]*(1+t)


def state_partition(d, r, y, t):
    result = 0
    eps = [((j+1)*r+d-1)//d - (j*r+d-1)//d for j in range(d)]
    for word in product((0, 1), repeat=d):
        m = sum(word)
        switches = sum(x != z for x, z in zip(word, word[1:]))
        n10 = sum(x == 1 and z == 0 for x, z in zip(word, word[1:]))
        exponent = r+n10-sum(e*x for e, x in zip(eps, word))
        assert exponent >= 0
        result += (y**m * t**exponent * 2**switches
                   * (1+t)**(2*m-switches) / (1-t)**(2*m))
    return result


def check_exact_partition():
    count = 0
    for d in range(3, 12):
        for r in range(1, min(5, d)):
            if gcd(d, r) != 1:
                continue
            positions = [j for j in range(d)
                         if ((j+1)*r+d-1)//d != (j*r+d-1)//d]
            assert positions == [k*d//r for k in range(r)]
            for y, t in ((F(2, 3), F(1, 7)), (F(5, 4), F(2, 9))):
                assert matrix_partition(d, r, y, t) == state_partition(d, r, y, t)
                count += 1
    print(f"Exact rational partition checks: {count}; epsilon positions also matched.")


def check_sector_lattices():
    sectors = 0
    for length in range(4, 11):
        for first, last in product((0, 1), repeat=2):
            support = set()
            for middle in product((0, 1), repeat=length-1):
                path = (first,) + middle + (last,)
                m = sum(path[1:])
                n10 = sum(x == 1 and z == 0 for x, z in zip(path, path[1:]))
                support.add((m, n10))
            base = next(iter(support))
            diffs = [(m-base[0], n-base[1]) for m, n in support]
            span_index = 0
            for x, y in diffs:
                for z, w in diffs:
                    span_index = gcd(span_index, abs(x*w-y*z))
            assert span_index == 1
            sectors += 1
    print(f"Full integer lattice span: {sectors} fixed-endpoint sectors, lengths 4..10.")


def numerator_sections(d, r):
    out = {m: [0]*(2*m+1) for m in range(1, d+1)}
    eps = [((j+1)*r+d-1)//d - (j*r+d-1)//d for j in range(d)]
    for word in product((0, 1), repeat=d):
        m = sum(word)
        if not m:
            continue
        switches = sum(x != z for x, z in zip(word, word[1:]))
        n10 = sum(x == 1 and z == 0 for x, z in zip(word, word[1:]))
        q = r*m//d + n10 - sum(e*x for e, x in zip(eps, word))
        assert q >= 0
        for j in range(2*m-switches+1):
            out[m][q+j] += 2**switches * comb(2*m-switches, j)
    return out


def check_integer_minors():
    count = 0
    for d in range(3, 13):
        for r in range(1, min(5, d)):
            if gcd(d, r) != 1:
                continue
            for m, coeffs in numerator_sections(d, r).items():
                if not 0 < m < d:
                    continue
                values = [sum(g*comb(n-j+2*m-1, 2*m-1)
                              for j, g in enumerate(coeffs) if j <= n)
                          for n in range(10)]
                for lo, mid, hi in zip(values, values[1:], values[2:]):
                    assert mid*mid > lo*hi
                    count += 1
    print(f"Exact integer first-strip diagonal minors: {count}, no failures.")


def stable_log_partition(d, r, y, t):
    """Spectral formula (6), complex near a positive saddle; O(r) matrices."""
    a = y*((1+t)/(1-t))**2
    c = 2*cmath.sqrt(t)/(1+t)
    b = [[1+0j, c*cmath.sqrt(a)], [c*cmath.sqrt(a), a]]
    discriminant = cmath.sqrt((1-a)**2 + 4*a*c*c)
    lp, lm = (1+a+discriminant)/2, (1+a-discriminant)/2
    pplus = [[(b[i][j]-(lm if i == j else 0))/(lp-lm)
              for j in range(2)] for i in range(2)]
    pminus = [[(1 if i == j else 0)-pplus[i][j]
               for j in range(2)] for i in range(2)]
    v = [cmath.sqrt(t), cmath.sqrt(a)]
    row = v[:]
    prior = 0
    for position in [k*d//r for k in range(1, r)] + [d-1]:
        length = position-prior
        ratio_power = (lm/lp)**length
        normalized = [[pplus[i][j] + ratio_power*pminus[i][j]
                       for j in range(2)] for i in range(2)]
        row = rowmul(row, normalized)
        if position != d-1:
            row[0] *= t
        prior = position
    amplitude = row[0]*v[0] + row[1]*v[1]
    return (d-1)*cmath.log(lp) + cmath.log(amplitude)


def derivatives_at_scale(d, r, xi, n):
    c = n/(d*sqrt(xi*(1-xi)))
    alpha = (2*xi-1)/(2*sqrt(xi*(1-xi)))
    t = (c/(1+sqrt(1-c*c)))**2
    a = exp(2*alpha*c)
    y = a*((1-t)/(1+t))**2

    def f(x, z):
        return stable_log_partition(d, r, y*cmath.exp(c*x), t*cmath.exp(z)).real

    step = 1e-4
    center = f(0, 0)
    fp, fm = f(step, 0), f(-step, 0)
    gp, gm = f(0, step), f(0, -step)
    grad = ((fp-fm)/(2*step), (gp-gm)/(2*step))
    h11 = (fp+fm-2*center)/step**2
    h22 = (gp+gm-2*center)/step**2
    h12 = (f(step, step)+f(-step, -step)-f(step, -step)-f(-step, step))/(4*step**2)
    discriminant = sqrt((h11-h22)**2+4*h12*h12)
    eigenvalues = ((h11+h22-discriminant)/(2*n),
                   (h11+h22+discriminant)/(2*n))
    return grad[0]/(c*d), grad[1]/n, eigenvalues


def check_saddle_scale():
    count = 0
    print("Approximate saddle diagnostics (target occupancy 0.5, height ratio 1):")
    for d in (129, 513, 2049, 8193, 32769):
        r = 2
        n = int(sqrt(d))
        occupation, height, eigenvalues = derivatives_at_scale(d, r, 0.5, n)
        assert 0.4 < occupation < 0.6
        assert 0.6 < height < 1.4
        assert min(eigenvalues) > 0.01
        print(f"  D={d:5}, r={r}, n={n:3}: E(M)/D={occupation:.7f}, "
              f"E(V)/n={height:.7f}, eig(Cov(cM,V))/n="
              f"({eigenvalues[0]:.6f},{eigenvalues[1]:.6f})")
        count += 1
    for r in (1, 2, 3, 4):
        for xi in (0.25, 0.5, 0.75):
            d, n = 1009, 31
            if gcd(d, r) == 1:
                occupation, height, eigenvalues = derivatives_at_scale(d, r, xi, n)
                assert abs(occupation-xi) < 0.08
                assert 0.7 < height < 1.4
                assert min(eigenvalues) > 0.01
                count += 1
    print(f"Numerical scale diagnostics: {count}; finite calibration only.")


if __name__ == "__main__":
    check_exact_partition()
    check_sector_lattices()
    check_integer_minors()
    check_saddle_scale()
