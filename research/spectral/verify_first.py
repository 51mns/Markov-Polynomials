"""Exact Newton certificates for the first minor at general spectral occupancies."""

from functools import lru_cache
from math import comb, gcd
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "global_attack"))
from verify_strip import numerators


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


@lru_cache(maxsize=None)
def binomial_product(m, p, q):
    """Coefficient of u^m in (1+u)^p/(1-u)^q."""
    return sum(choose(p, k) * choose(q+m-k-1, m-k)
               for k in range(min(p, m)+1))


def jets(a, d, m):
    def coefficient(shift, numerator_power, denominator_power, numerator=(1,)):
        return sum(value * binomial_product(m-shift-j, 2*a+numerator_power,
                                            2*a+denominator_power)
                   for j, value in enumerate(numerator))

    g0 = coefficient(0, 0, 0)
    g1 = 4*d*coefficient(1, 0, 1) - 4*a*coefficient(1, -1, 2, (1, 5))
    g2 = (8*d*(d-1)*coefficient(2, 0, 2)
          - 8*d*coefficient(2, 1, 3)
          - 16*d*a*coefficient(2, -1, 3, (1, 5)))
    g2 += 8*a*coefficient(2, -2, 4, (a+4, 10*a+19, 25*a+14, 7))
    return g0, g1, g2


def first_difference_column(values):
    while values:
        yield values[0]
        values = [right-left for left, right in zip(values, values[1:])]


def certificate(resonant):
    count = positive = 0
    for fixed_a in (True, False):
        first = range(2, 25) if resonant else range(2, 24)
        for fixed in first:
            degree = 4*fixed+4 if fixed_a else 2*fixed

            def evaluate(x, y):
                origin = 2 if resonant or not fixed_a else 1
                a, m = (fixed, origin+x) if fixed_a else (origin+x, fixed)
                d = a*(m-int(resonant))+1+y
                g0, g1, g2 = jets(a, d, m)
                minor = g1*g1-g0*g2
                if resonant:
                    minor += (2*m*m-m)*g0*g0+2*m*g0*g1
                return minor

            samples = [tuple(first_difference_column([evaluate(x, y) for y in range(3)]))
                       for x in range(degree+1)]
            assert samples[0][0] > 0
            strata = []
            for j in range(3):
                values = tuple(first_difference_column([column[j] for column in samples]))
                assert min(values) >= 0, (resonant, fixed_a, fixed, j)
                strata.append(values)
                count += len(values)
                positive += sum(c > 0 for c in values)
            for x, y in ((degree+1, 1), (degree+2, 5)):
                expected = sum(c*choose(x, i)*choose(y, j)
                               for j, values in enumerate(strata) for i, c in enumerate(values))
                assert expected == evaluate(x, y), (resonant, fixed_a, fixed, x, y)
    print(f"{'First-resonance smoothed' if resonant else 'Dominant numerator'} certificate:"
          f" {positive} positive of {count} Newton coefficients, all constants positive.")


def check_against_shears():
    regular = resonant = 0
    for d in range(3, 28):
        for a in range(2, d):
            if gcd(a, d) != 1:
                continue
            sections = numerators(d, a)
            q, remainder = divmod(d, a)
            for m in range(1, q+2):
                g0, g1, g2 = jets(a, d, m)
                actual = sections[a*m % d]
                if m <= q:
                    assert actual[:3] == [g0, g1, g2]
                    regular += 1
                else:
                    correction = 4*(a-remainder)
                    assert actual[:3] == [
                        correction,
                        g0-2*m*correction,
                        g1+comb(2*m, 2)*correction,
                    ]
                    f0, f1, f2, f3 = correction, g0, g1+2*m*g0, g2+2*m*g1+m*(2*m+1)*g0
                    assert f1*f1 > f0*f2 and f2*f2 > f1*f3
                    resonant += 1
    print(f"Integer shear checks: {regular} dominant occupancies and {resonant} first resonances.")


if __name__ == "__main__":
    certificate(False)
    certificate(True)
    check_against_shears()
