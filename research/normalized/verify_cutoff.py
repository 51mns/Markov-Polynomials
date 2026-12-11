"""Replay the signed cutoff operator using exact Laurent shear products."""

from collections import defaultdict
from math import gcd
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "spectral"))
from verify_interface import I, finite_block, multiply, shear, shift


def contract(product, a):
    result = defaultdict(int)
    for cell, poly in enumerate(product):
        for (power, height), coeff in poly.items():
            result[power + (a if cell % 2 else 0), height] += coeff
    return result


def exact_products(d, residue, q):
    a = q * d + residue
    end = a + d
    remainders = [d] + [-j * residue % d for j in range(1, d)] + [0]
    finite = formal = I
    start = 0
    for left, right in zip(remainders[:-1], remainders[1:]):
        length = (a + right - left) // d
        lower = {(start + 1, left): 1}
        upper = {(-start - length, d - right): 1}
        finite = multiply(finite, finite_block(lower, upper, length, d, end), end)

        def geometric(poly):
            result = {}
            for step in range((end + d - 1) // d):
                result.update(shift(poly, step, step * d, 2, end))
            return result

        formal = multiply(formal, shear(True, geometric(lower)), end)
        formal = multiply(formal, shear(False, geometric(upper)), end)
        start += length
    assert start == a - 1
    return contract(finite, a), contract(formal, a)


def verify():
    checked = coefficients = positives = 0
    for d in range(2, 13):
        for residue in range(1, d):
            if gcd(d, residue) != 1:
                continue
            for q in range(1, 5):
                a = q * d + residue
                finite, formal = exact_products(d, residue, q)
                predicted = {(p, a + h): (a - 1 - 2 * p) * g
                             for (p, h), g in formal.items()
                             if h < d and (a - 1 - 2 * p) * g}
                actual = {key: finite[key] - formal[key]
                          for key in finite.keys() | formal.keys()
                          if finite[key] != formal[key]}
                assert actual == predicted, (a, d, residue)
                coefficients += len(actual)
                positives += sum(value > 0 for value in actual.values())
                checked += 1
    print(f"Exact signed cutoff: {checked} Laurent products, "
          f"{coefficients} nonzero coefficients ({positives} positive).")


if __name__ == "__main__":
    verify()
