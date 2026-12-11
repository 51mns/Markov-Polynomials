"""Replay the first-window correction against the full polynomial, at fixed size."""

from math import comb
from pathlib import Path
import sys

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root / "global_attack"))
from verify_strip import numerators
from verify_markov import christoffel, direct_numerator


def strip_coefficient(sections, d, sign, height):
    n, residue = divmod(height, d)
    m = (sign*residue % d) or d
    return sum(g * comb(n-j+2*m-1, 2*m-1)
               for j, g in enumerate(sections[residue]) if j <= n)


def verify():
    corrections = minors = 0
    for d in range(2, 13):
        for sign in (1, -1):
            sections = numerators(d, sign % d)
            for q in range(1 if sign == 1 else 2, 6 if sign == 1 else 7):
                a = q*d+sign
                poly = direct_numerator(christoffel(a, a+d))
                assert poly[a, a+d-2] == 3*a-1
                for offset in range(1, d):
                    height = a+offset
                    i = height*pow(d, -1, a) % a
                    k = a-1+(d*i-height)//a
                    formal = strip_coefficient(sections, d, sign, height)
                    correction = 4*offset*(sign*(2*offset-d)*q-2)
                    assert poly[i, k]-formal == correction, (a, d, offset)
                    corrections += 1

                for h in range(max(1, a-d), a):
                    i = h*pow(d, -1, a) % a
                    k = a-1+(d*i-h)//a
                    assert poly[i, k]**2 > poly.get((i-1,k), 0)*poly.get((i+1,k), 0)
                    minors += 1
    print(f"Exact phase ±1 first-window corrections: {corrections}; crossing minors: {minors}.")


if __name__ == "__main__":
    verify()
