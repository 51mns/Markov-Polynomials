#!/usr/bin/env python3
"""Exact direct normalized-minor certificates, independent of factorial LC.

The frozen source tree is read only.  This file uses only the standard library;
all certificates are sparse rational polynomial identities, not interpolation.
"""

import sys
sys.dont_write_bytecode = True

from fractions import Fraction
from hashlib import sha256
from itertools import combinations
from math import comb, gcd


# Four polynomial variables: x, y, z, t.
ORIGIN = (0, 0, 0, 0)
ONE = {ORIGIN: Fraction(1)}


def const(value):
    return {ORIGIN: Fraction(value)} if value else {}


def var(axis):
    exponent = [0] * 4
    exponent[axis] = 1
    return {tuple(exponent): Fraction(1)}


def add(*polynomials):
    result = {}
    for polynomial in polynomials:
        for exponent, coefficient in polynomial.items():
            result[exponent] = result.get(exponent, 0) + coefficient
    return {e: c for e, c in result.items() if c}


def scale(polynomial, coefficient):
    return {e: c * coefficient for e, c in polynomial.items() if c * coefficient}


def mul(*polynomials):
    result = ONE
    for polynomial in polynomials:
        following = {}
        for e, c in result.items():
            for f, d in polynomial.items():
                key = tuple(a + b for a, b in zip(e, f))
                following[key] = following.get(key, 0) + c * d
        result = {e: c for e, c in following.items() if c}
    return result


def power(polynomial, exponent):
    result = ONE
    for _ in range(exponent):
        result = mul(result, polynomial)
    return result


def shift_t(polynomial, shift):
    result = {}
    for e, c in polynomial.items():
        key = (*e[:3], e[3] + shift)
        assert key[3] >= 0
        result[key] = c
    return result


def t_coefficient(polynomial, degree):
    return {(*e[:3], 0): c for e, c in polynomial.items() if e[3] == degree}


def value(polynomial, point):
    return sum(c * point[0]**e[0] * point[1]**e[1]
               * point[2]**e[2] * point[3]**e[3]
               for e, c in polynomial.items())


def shift_variable(polynomial, axis, amount):
    """Exact substitution variable -> variable+amount."""
    result = {}
    for exponent, coefficient in polynomial.items():
        for j in range(exponent[axis]+1):
            following = list(exponent)
            following[axis] = j
            key = tuple(following)
            result[key] = result.get(key, 0) + coefficient * comb(exponent[axis],j) * amount**(exponent[axis]-j)
    return {e:c for e,c in result.items() if c}


def series_mul(left, right, order):
    return [add(*(mul(left[j], right[i-j]) for j in range(i+1)))
            for i in range(order+1)]


def series_binomial_power(positive, exponent, order):
    """(1+positive)^exponent modulo u^(order+1), exponent a polynomial."""
    result = [ONE] + [{} for _ in range(order)]
    term = result
    binomial = ONE
    for k in range(1, order+1):
        term = series_mul(term, positive, order)
        binomial = scale(mul(binomial, add(exponent, const(1-k))), Fraction(1, k))
        result = [add(result[i], mul(binomial, term[i])) for i in range(order+1)]
    return result


def principal_numerator(d, a, order):
    """[u^order] lambda^D R^A, computed by formal algebra."""
    t = var(3)
    s = power(add(ONE, t), 2)
    z = [{} for _ in range(order+1)]
    z[1] = scale(t, 4)
    for j in range(2, order+1):
        z[j] = add(mul(s, z[j-1]),
                   scale(add(*(mul(z[k], z[j-k]) for k in range(1, j))), -1))
    delta = [ONE] + [scale(z[j], 2) for j in range(1, order+1)]
    delta[1] = add(delta[1], scale(s, -1))
    inverse = [ONE] + [{} for _ in range(order)]
    for j in range(1, order+1):
        inverse[j] = scale(add(*(mul(delta[k], inverse[j-k])
                                 for k in range(1, j+1))), -1)
    ratio = series_mul(z, inverse, order)
    r = [{}] + [shift_t(mul(add(ONE, scale(t, -1)), ratio[j]), -1)
                for j in range(1, order+1)]
    return series_mul(series_binomial_power(z, d, order),
                      series_binomial_power(r, a, order), order)[order]


def scaled_f(n, g, m):
    """(2m-1)! F_n, valid as one polynomial for every integer n>=0."""
    degree = 2*m-1
    assert all(e[3] <= degree for e in g)
    return add(*(mul(t_coefficient(g, j),
                     *(add(n, const(degree-j-k)) for k in range(degree)))
                 for j in range(degree+1)))


def minor_certificate(a, d, g, m, reflected=False):
    """((2m-1)!)^2 times cleared normalized minor, with n=1+z."""
    degree = 2*m-1
    if reflected:
        g = {(*e[:3], degree-e[3]): c for e, c in g.items()}
    n = add(ONE, var(2))
    f = scaled_f(n, g, m)
    previous = scaled_f(add(n, const(-1)), g, m)
    following = scaled_f(add(n, ONE), g, m)
    result = add(mul(n, add(n, const(degree+1)), f, f),
                 scale(mul(add(n, const(degree)), add(n, ONE),
                           previous, following), -1))
    assert all(e[3] == 0 and e[2] <= 2*degree-1 for e in result)
    return result


def subset_coefficients(d, a, m):
    """Independent geometric mask formula; no spectral projectors."""
    result = [0] * (2*m+1)
    for occupied in combinations(range(d), m):
        selected = set(occupied)
        cost = transitions = 0
        for cut in range(1, d):
            before, after = cut-1 in selected, cut in selected
            if before != after:
                residue = (-cut*a) % d
                cost += residue if after else d-residue
                transitions += 1
        assert cost % d == a*m % d
        q = cost // d
        for j in range(2*m-transitions+1):
            result[q+j] += 2**transitions * comb(2*m-transitions, j)
    return result


def describe(name, polynomial):
    bad = [(e, c) for e, c in sorted(polynomial.items()) if c < 0]
    assert not bad, (name, bad[:5])
    assert polynomial.get(ORIGIN, 0) > 0
    encoded = repr(sorted(polynomial.items())).encode()
    print(f"{name}: terms={len(polynomial)}, degree={max(map(sum,polynomial))}, "
          f"z-degree={max(e[2] for e in polynomial)}, "
          f"constant={polynomial.get(ORIGIN,0)}, negative={len(bad)}, "
          f"sha256={sha256(encoded).hexdigest()}")
    return sha256(encoded).hexdigest()


def build_m2():
    x, y, t = var(0), var(1), var(3)
    a, delta = add(ONE, x), add(ONE, y)
    d = add(scale(a, 2), delta)
    g = add(scale(power(a, 2), 8),
            mul(add(scale(mul(a, x), 16), scale(mul(add(scale(a, 4), ONE), delta), 4)), t),
            scale(mul(add(power(delta, 2), scale(mul(x, delta), 2), power(a, 2)), power(t, 2)), 8),
            scale(mul(delta, power(t, 3)), 4))
    assert g == principal_numerator(d, a, 2)
    return a, d, g


def build_m3(chamber):
    x, y, t = var(0), var(1), var(3)
    if chamber == "principal":
        a, delta = add(ONE, x), add(ONE, y)
        d = add(scale(a, 3), delta)
        g = principal_numerator(d, a, 3)
    else:
        r, s = add(ONE, x), add(ONE, y)
        a, d = add(r, s), add(scale(r, 3), scale(s, 2))
        g = add(shift_t(principal_numerator(d, a, 3), 1),
                scale(mul(s, power(add(ONE, scale(t, -1)), 6)), 4))
        assert all(e[3] <= 5 for e in g)
    return a, d, g


def check_m2():
    a, d, g = build_m2()
    certificates = {}
    for reflected in (False, True):
        certificates[reflected] = minor_certificate(a, d, g, 2, reflected)
        describe(f"m=2 reflected={reflected}", certificates[reflected])
    checked = minors = 0
    for dv in range(3, 35):
        for av in range(1, dv):
            if gcd(dv, av) != 1:
                continue
            base = min(av, dv-av)
            delta = dv-2*base
            coefficients = [int(value(t_coefficient(g,j), (base-1,delta-1,0,0))) for j in range(4)]
            if av > dv/2:
                coefficients.reverse()
            oracle = subset_coefficients(dv, av, 2)
            assert coefficients + [0] == oracle, (dv, av, coefficients, oracle)
            for n in range(1, 35):
                f = lambda k: sum(c*comb(k-j+3,3) for j,c in enumerate(coefficients) if j<=k)
                actual = n*(n+4)*f(n)**2-(n+3)*(n+1)*f(n-1)*f(n+1)
                certificate = certificates[av>dv/2]
                assert value(certificate,(base-1,delta-1,n-1,0)) == 36*actual
                assert actual > 0
                minors += 1
            checked += 1
    print(f"m=2 independent subset agreement: {checked} phases; exact minor diagnostics: {minors}")


def check_m3():
    cases = {}
    for chamber in ("principal", "resonance"):
        a, d, g = build_m3(chamber)
        for reflected in (False, True):
            certificate = minor_certificate(a,d,g,3,reflected)
            if chamber == "principal" and not reflected:
                first = {e:c for e,c in certificate.items() if e[2] == 0}
                describe("m=3 principal reflected=False n=1", first)
                describe("m=3 principal reflected=False n>=2", shift_variable(certificate,2,1))
            else:
                describe(f"m=3 {chamber} reflected={reflected}", certificate)
            cases[chamber,reflected] = (g,certificate)
    checked = minors = 0
    for dv in range(4, 29):
        for av in range(1,dv):
            if gcd(dv,av) != 1:
                continue
            base = min(av,dv-av)
            if dv > 3*base:
                chamber = "principal"
                point = (base-1,dv-3*base-1,0,0)
            else:
                assert 2*base < dv < 3*base
                chamber = "resonance"
                r = dv-2*base
                s = base-r
                assert r >= 1 and s >= 1
                point = (r-1,s-1,0,0)
            g,certificate = cases[chamber,av>dv/2]
            coefficients = [int(value(t_coefficient(g,j),point)) for j in range(6)]
            if av>dv/2:
                coefficients.reverse()
            oracle = subset_coefficients(dv,av,3)
            assert coefficients+[0] == oracle, (dv,av,coefficients,oracle)
            for n in range(1,31):
                f = lambda k:sum(c*comb(k-j+5,5) for j,c in enumerate(coefficients) if j<=k)
                actual = n*(n+6)*f(n)**2-(n+5)*(n+1)*f(n-1)*f(n+1)
                assert value(certificate,(*point[:2],n-1,0)) == 14400*actual
                assert actual > 0
                minors += 1
            checked += 1
    print(f"m=3 independent subset agreement: {checked} phases; exact minor diagnostics: {minors}")


if __name__ == "__main__":
    check_m2()
    check_m3()
