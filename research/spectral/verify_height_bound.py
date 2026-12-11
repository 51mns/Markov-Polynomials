"""Compute effective D bounds for strict log-concavity at every strip depth."""

from argparse import ArgumentParser
from fractions import Fraction
from math import comb

from verify_spectral import dominant_channel_mod_u


def differences(values):
    entries = list(values)
    while entries:
        yield entries[0]
        entries = [right-left for left, right in zip(entries, entries[1:])]


def monomial_coefficients(values):
    """Recover an ordinary coefficient list from equally spaced exact values."""
    result = [Fraction(0)] * len(values)
    basis = [Fraction(1)]
    for degree, coefficient in enumerate(differences(values)):
        for i, value in enumerate(basis):
            result[i] += coefficient * value
        following = [Fraction(0)] * (len(basis)+1)
        for i, value in enumerate(basis):
            following[i] -= degree*value/(degree+1)
            following[i+1] += value/(degree+1)
        basis = following
    return result


def first_positive_bound(coefficients):
    last = len(coefficients)-1
    while last >= 0 and not coefficients[last]:
        last -= 1
    assert last >= 0 and coefficients[last] > 0
    remainder = sum(abs(coefficient) for coefficient in coefficients[:last])
    return int(remainder/coefficients[last])+1


def positive_after_shift(coefficients, shift):
    for j in range(len(coefficients)):
        value = sum(comb(i, j)*coefficient*shift**(i-j)
                    for i, coefficient in enumerate(coefficients) if i >= j)
        if value < 0 or (j == 0 and value == 0):
            return False
    return True


def bound(a, m):
    max_d = 2*m
    tail_degree = 4*m-4
    max_depth = m+1+tail_degree
    rows = []
    for d in range(max_d+1):
        numerator = dominant_channel_mod_u(d, a, m)[m]
        assert all(0 <= j < 2*m for j in numerator)
        values = [sum(value*comb(n-j+2*m-1, 2*m-1) for j, value in numerator.items()
                      if j <= n) for n in range(max_depth+2)]
        minors = [values[n]**2-values[n-1]*values[n+1]
                  for n in range(1, max_depth+1)]
        rows.append(minors[:m]+list(differences(minors[m:])))

    comparisons = [monomial_coefficients(list(column)) for column in zip(*rows)]
    assert len(comparisons) == m+tail_degree+1
    low = a*m
    high = max(low+1, *(first_positive_bound(poly) for poly in comparisons))
    assert all(positive_after_shift(poly, high) for poly in comparisons)
    while high-low > 1:
        candidate = (low+high)//2
        if all(positive_after_shift(poly, candidate) for poly in comparisons):
            high = candidate
        else:
            low = candidate
    print(f"All-depth bound A={a}, m={m}: D >= {high} ({len(comparisons)} positive-leading polynomials).")
    return high


def check_cross_term_obstruction():
    m = 12

    def row(k):
        left = dominant_channel_mod_u(13, 1, k)[k]
        right = dominant_channel_mod_u(14, 1, m-k)[m-k]
        return tuple(sum(a*b*comb(n-i-j+2*m-1, 2*m-1)
                         for i,a in left.items() for j,b in right.items() if i+j <= n)
                     for n in (2, 3, 4))

    f, g = row(12), row(5)
    assert f == (51016,785868,9104736)
    assert g == (7111328,291249952,7757257424)
    assert 2*f[1]*g[1]-f[0]*g[2]-f[2]*g[0] == -2722974235520
    print("Exact phase-one decomposition cross term at (D,A,m,n)=(27,2,12,3): -2722974235520.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("parameters", nargs="*", type=int, metavar="N",
                        help="optional pair A m; defaults to three small checks")
    args = parser.parse_args()
    if args.parameters and (len(args.parameters) != 2 or min(args.parameters) < 1):
        parser.error("supply two positive integers A m")
    for params in (tuple(args.parameters),) if args.parameters else ((2, 1), (3, 3), (4, 5), (2, 10)):
        bound(*params)
    if not args.parameters:
        check_cross_term_obstruction()
