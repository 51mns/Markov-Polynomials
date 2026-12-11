"""Exact all-channel cyclic expansion and high-order resonance cancellation.

Standard-library arithmetic only.  The checks compare a direct two-state
matrix trace, a cyclic eigenchannel sum, and literal binary-subset weights.
No research implementation or expected coefficient table is imported.
"""

from collections import defaultdict
from fractions import Fraction
from math import comb, factorial, gcd


def add(a, b):
    out = dict(a)
    for j, c in b.items():
        out[j] = out.get(j, 0) + c
    return {j: c for j, c in out.items() if c}


def scale(a, c):
    return {j: v * c for j, v in a.items() if v * c}


def mul(a, b):
    out = defaultdict(Fraction)
    for j, c in a.items():
        for k, d in b.items():
            out[j + k] += c * d
    return {j: c for j, c in out.items() if c}


def shift(a, k):
    return {j + k: c for j, c in a.items()}


def padd(a, b):
    return [add(x, y) for x, y in zip(a, b)]


def pscale(a, c):
    return [scale(x, c) for x in a]


def pmul(a, b):
    out = [{} for _ in a]
    for j, x in enumerate(a):
        for k, y in enumerate(b[:len(a) - j]):
            if x and y:
                out[j + k] = add(out[j + k], mul(x, y))
    return out


def ppow(a, k):
    out = [{0: Fraction(1)}] + [{} for _ in a[1:]]
    while k:
        if k & 1:
            out = pmul(out, a)
        k >>= 1
        if k:
            a = pmul(a, a)
    return out


def pinv(a):
    assert a[0] == {0: 1}
    out = [{0: Fraction(1)}] + [{} for _ in a[1:]]
    for j in range(1, len(a)):
        val = {}
        for k in range(1, j + 1):
            val = add(val, mul(a[k], out[j - k]))
        out[j] = scale(val, -1)
    return out


def const(poly, n):
    return [poly] + [{} for _ in range(n)]


def matrix_mul(a, b):
    return tuple(padd(pmul(a[2*i], b[j]), pmul(a[2*i+1], b[2+j]))
                 for i in (0, 1) for j in (0, 1))


def mechanical(d, a):
    return [((j+1)*a+d-1)//d - (j*a+d-1)//d for j in range(d)]


def trace_numerators(d, a):
    one, zero = const({0: Fraction(1)}, d), const({}, d)
    product = (one, zero, zero, one)
    for e in mechanical(d, a):
        lower = const({1: Fraction(2)}, d)
        upper = [{} for _ in range(d+1)]
        diag = [{} for _ in range(d+1)]
        upper[1] = {-e: Fraction(2)}
        diag[1] = {-e: Fraction(1), 1-e: Fraction(2), 2-e: Fraction(1)}
        product = matrix_mul(product, (one, upper, lower, diag))
    trace = padd(product[0], product[3])
    return [shift(row, a*m//d) for m, row in enumerate(trace)]


def literal_numerators(d, a):
    epsilon = mechanical(d, a)
    out = [{} for _ in range(d+1)]
    for mask in range(1 << d):
        state = [(mask >> j) & 1 for j in range(d)]
        m = sum(state)
        if m == 0:
            out[0] = add(out[0], {0: 1})
            continue
        switches = sum(state[j] != state[j-1] for j in range(1, d))
        descents = sum(state[j-1] > state[j] for j in range(1, d))
        q = a*m//d + descents - sum(x*e for x, e in zip(state, epsilon))
        row = {q+j: Fraction(2**switches * comb(2*m-switches, j))
               for j in range(2*m-switches+1)}
        out[m] = add(out[m], row)
    return out


def channel_parameters(n):
    z = [{} for _ in range(n+1)]
    z[1] = {1: Fraction(4)}
    square = {0: Fraction(1), 1: Fraction(2), 2: Fraction(1)}
    for j in range(2, n+1):
        value = mul(square, z[j-1])
        for k in range(1, j):
            value = add(value, scale(mul(z[k], z[j-k]), -1))
        z[j] = value
    lam = list(z)
    lam[0] = {0: Fraction(1)}
    mu = pscale(z, -1)
    mu[1] = add(mu[1], square)
    delta = padd(lam, pscale(mu, -1))
    inverse = pinv(delta)
    r = [mul({-1: Fraction(1), 0: Fraction(-1)}, row)
         for row in pmul(z, inverse)]
    r[0] = {0: Fraction(1)}
    s = pscale(r, -1)
    s[0] = {0: Fraction(0), -1: Fraction(1)}
    cross = [{}] + [mul({-1: Fraction(4), 0: Fraction(-8), 1: Fraction(4)}, row)
                    for row in pmul(inverse, inverse)[:-1]]
    identity = padd(pmul(r, s), pscale(const({-1: Fraction(1)}, n), -1))
    assert identity == cross
    return lam, mu, r, s, cross


def channel_sum(d, a):
    lam, mu, r, s, cross = channel_parameters(d)
    gaps = [(j+1)*d//a - j*d//a for j in range(a)]
    total = [{} for _ in range(d+1)]
    for mask in range(1 << a):
        bits = [(mask >> j) & 1 for j in range(a)]
        k = sum(bits)
        if k == 0:
            term = pmul(ppow(lam, d), ppow(r, a))
        elif k == a:
            term = pmul(ppow(mu, d), ppow(s, a))
        else:
            runs = sum(bits[j] and not bits[j-1] for j in range(a))
            length = sum(x*ell for x, ell in zip(bits, gaps))
            term = ppow(lam, d-length)
            for factor, power in ((mu, length), (r, a-k-runs),
                                  (s, k-runs), (cross, runs)):
                term = pmul(term, ppow(factor, power))
        total = padd(total, term)
    return total, pmul(ppow(lam, d), ppow(r, a))


def single_channel(d, a, mask, order):
    lam, mu, r, s, cross = channel_parameters(order)
    gaps = [(j+1)*d//a - j*d//a for j in range(a)]
    bits = [(mask >> j) & 1 for j in range(a)]
    k = sum(bits)
    assert 0 < k < a
    runs = sum(bits[j] and not bits[j-1] for j in range(a))
    length = sum(x*ell for x, ell in zip(bits, gaps))
    term = ppow(lam, d-length)
    for factor, power in ((mu, length), (r, a-k-runs),
                          (s, k-runs), (cross, runs)):
        term = pmul(term, ppow(factor, power))
    return shift(term[order], a*order//d)


def coefficient_of_smoothed(poly, n, m):
    return sum(v*comb(n-j+2*m-1, 2*m-1) for j, v in poly.items() if j <= n)


def channel_obstruction():
    poly = single_channel(6, 5, 1, 3)
    values = [coefficient_of_smoothed(poly, n, 3) for n in (1, 2, 3)]
    assert values == [56, 80, 112]
    normalized = [value/comb(n+5, 5) for n, value in zip((1, 2, 3), values)]
    minor = normalized[1]**2 - normalized[0]*normalized[2]
    assert minor == Fraction(-1832, 441)
    assert values[1]**2 - values[0]*values[2] == 128
    actual = trace_numerators(6, 5)[3]
    full = [coefficient_of_smoothed(actual, n, 3) for n in (1, 2, 3)]
    normalized_full = [value/comb(n+5, 5) for n, value in zip((1, 2, 3), full)]
    full_minor = normalized_full[1]**2 - normalized_full[0]*normalized_full[2]
    assert full_minor == Fraction(585439, 441)
    print("Single nonprincipal channel at (D,A,m,I)=(6,5,3,{0}): "
          f"F=(56,80,112), ordinary minor=128, normalized minor={minor}.")
    print(f"Whole Markov row at the same point: normalized minor={full_minor}>0.")


def divide_at_one(poly, count):
    out = dict(poly)
    for _ in range(count):
        assert sum(out.values()) == 0
        assert min(out, default=0) >= 0
        quotient = {}
        running = Fraction(0)
        for j in range(max(out, default=0)):
            running += out.get(j, 0)
            if running:
                quotient[j] = running
        out = quotient
    return out


def generalized_binomial(n, k):
    numerator = 1
    for j in range(k):
        numerator *= n-j
    return Fraction(numerator, factorial(k))


def verify():
    traces = channels = derivatives = 0
    signed_example = None
    for d in range(3, 12):
        for a in range(2, min(d, 7)):
            if gcd(a, d) != 1:
                continue
            direct = trace_numerators(d, a)
            assert direct == literal_numerators(d, a), (d, a, "trace")
            traces += 1
            all_channels, principal = channel_sum(d, a)
            expected = [shift(row, -(a*m//d)) for m, row in enumerate(direct)]
            assert all_channels == expected, (d, a, "all channels")
            channels += (1 << a)
            q, remainder = divmod(d, a)
            cutoff = q+1
            for m in range(1, d+1):
                difference = add(direct[m], scale(shift(principal[m], a*m//d), -1))
                if m < cutoff:
                    assert not difference
                    continue
                quotient = divide_at_one(difference, 2*cutoff)
                top = 4*(a-remainder)*4**(m-cutoff)*generalized_binomial(
                    d-2*q-2, m-cutoff)
                assert sum(quotient.values()) == top, (d, a, m, quotient, top)
                derivatives += 1
                if signed_example is None and m <= d//2 and any(c < 0 for c in quotient.values()):
                    signed_example = (d, a, m, cutoff, sorted(quotient.items()))
    print(f"Cyclic trace equals literal subsets: {traces} reduced phases through D=11.")
    print(f"All-channel cyclic expansion: {channels} spectral words, exact at every occupancy.")
    print(f"High-order cancellation and exact first derivative coefficient: {derivatives} rows.")
    print(f"First correction-quotient with a negative coefficient at m<=D/2: {signed_example}.")


if __name__ == "__main__":
    verify()
    channel_obstruction()
