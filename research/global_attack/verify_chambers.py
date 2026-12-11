#!/usr/bin/env python3
"""Exact Farey-cone certificates for a fixed slanted-strip occupancy.

The degree theorem in REDUCTION_JA.md is the justification for checking a
finite difference simplex. A failed coefficient certificate does not refute
log-concavity of the actual numerator.
"""

from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
from math import comb, gcd
from time import monotonic


def numerator(d, a, occupancy):
    """Positive Laurent transfer, with both endpoint corrections retained."""
    epsilon = [((j+1)*a+d-1)//d - (j*a+d-1)//d for j in range(d)]
    states = {(0, 0, 0): 1, (1, 1, -epsilon[0]): 1,
              (1, 1, 1-epsilon[0]): 1}
    for bit in epsilon[1:]:
        following = defaultdict(int)
        for (used, previous, power), value in states.items():
            following[used, 0, power+previous] += value*(2 if previous else 1)
            if used == occupancy:
                continue
            if previous:
                for step, coefficient in ((0, 1), (1, 2), (2, 1)):
                    following[used+1, 1, power-bit+step] += value*coefficient
            else:
                following[used+1, 1, power-bit] += 2*value
        states = following
    result = [0]*(2*occupancy)
    offset = a*occupancy//d
    for (used, previous, power), value in states.items():
        if used != occupancy:
            continue
        for step in range(previous+1):
            exponent = power+offset+step
            assert 0 <= exponent < len(result), (d, a, occupancy, exponent)
            result[exponent] += value
    return tuple(result)


def mask_oracle(d, a, occupancy):
    result = [0]*(2*occupancy)
    for positions in combinations(range(d), occupancy):
        selected = set(positions)
        transitions = height = 0
        for cut in range(1, d):
            before, after = cut-1 in selected, cut in selected
            if before != after:
                r = -cut*a % d
                height += r if after else d-r
                transitions += 1
        offset = height//d
        for j in range(2*occupancy-transitions+1):
            exponent = offset+j
            if exponent >= len(result):
                return None
            result[exponent] += 2**transitions*comb(2*occupancy-transitions, j)
    return tuple(result)


def check_transfer(maximum):
    count = 0
    for d in range(2, 11):
        for a in range(1, d):
            for occupancy in range(1, min(maximum, d-1)+1):
                # Repeated-phase samples are valid when their reduced
                # denominator exceeds the occupancy, as in a Farey chamber.
                if d//gcd(a, d) <= occupancy:
                    continue
                assert numerator(d, a, occupancy) == mask_oracle(d, a, occupancy)
                count += 1
    print(f"Positive transfer matched geometric state masks in {count} cases.", flush=True)


def chambers(occupancy):
    endpoints = sorted({Fraction(a, d) for d in range(1, occupancy+1)
                        for a in range(d+1) if gcd(a, d) == 1})
    return tuple(zip(endpoints, endpoints[1:]))


def differences(values, degree):
    """Mixed forward differences at (lambda,mu)=(1,1)."""
    result = {}
    for i in range(degree+1):
        for j in range(degree+1-i):
            coefficient = sum(
                (-1)**(i+j-p-q)*comb(i, p)*comb(j, q)*values[p, q]
                for p in range(i+1) for q in range(j+1))
            if coefficient:
                result[i, j] = coefficient
    return result


def evaluate(basis, x, y):
    return sum(value*comb(x, i)*comb(y, j)
               for (i, j), value in basis.items() if i <= x and j <= y)


def certify(occupancy, deadline):
    digest = sha256()
    total = 0
    partition = chambers(occupancy)
    for left, right in partition:
        if monotonic() > deadline:
            raise TimeoutError(f"time limit before m={occupancy}, chamber {left}..{right}")
        c, d = left.numerator, left.denominator
        e, f = right.numerator, right.denominator
        assert e*d-c*f == 1 and d+f > occupancy
        degree = 2*occupancy
        samples = {}
        for x in range(degree+1):
            for y in range(degree+1-x):
                if monotonic() > deadline:
                    raise TimeoutError(f"time limit inside m={occupancy}, chamber {left}..{right}")
                a, size = c*(x+1)+e*(y+1), d*(x+1)+f*(y+1)
                assert size > occupancy
                samples[x, y] = numerator(size, a, occupancy)

        bases = []
        for position in range(2*occupancy):
            values = {point: row[position] for point, row in samples.items()}
            basis = differences(values, degree)
            assert all(i+j <= occupancy for i, j in basis), (
                "degree theorem diagnostic failed", occupancy, left, right, position)
            bases.append(basis)
            for index, value in sorted(basis.items()):
                if value < 0:
                    return failure(occupancy, left, right, "coefficient", position, index, value)
                digest.update(f"{left}:{right}:g:{position}:{index}:{value}\n".encode())
                total += 1

        # Positive constant coefficient of g_0's binomial expansion gives
        # g_0(lambda,mu)>0 at every integer lambda,mu>=1.
        assert bases[0].get((0, 0), 0) > 0

        for position in range(1, 2*occupancy-1):
            values = {point: row[position]**2-row[position-1]*row[position+1]
                      for point, row in samples.items()}
            basis = differences(values, degree)
            for index, value in sorted(basis.items()):
                if value < 0:
                    return failure(occupancy, left, right, "minor", position, index, value)
                digest.update(f"{left}:{right}:minor:{position}:{index}:{value}\n".encode())
                total += 1

        # All nonnegative binomial indices are <=m, so clipping x,y to m
        # preserves the complete support pattern throughout the cone.
        for x in range(occupancy+1):
            for y in range(occupancy+1):
                support = [j for j, basis in enumerate(bases) if evaluate(basis, x, y)]
                assert support and support == list(range(min(support), max(support)+1))

        # Extra points diagnose the finite-difference construction independently
        # of the defining simplex. Polynomiality is supplied by the proof.
        for x, y in ((degree+1, 0), (0, degree+1), (occupancy+1, occupancy+1)):
            a, size = c*(x+1)+e*(y+1), d*(x+1)+f*(y+1)
            row = numerator(size, a, occupancy)
            assert all(evaluate(basis, x, y) == value for basis, value in zip(bases, row))

    print(f"m={occupancy}: all {len(partition)} Farey cones certified; "
          f"nonzero_terms={total}, sha256={digest.hexdigest()}.", flush=True)
    return True


def failure(occupancy, left, right, kind, position, index, value):
    print(f"m={occupancy}: FAILED binomial-basis certificate on ({left},{right}), "
          f"{kind}={position}, binomial_index={index}, exact_coefficient={value}.",
          flush=True)
    print("This is a failed sufficient certificate, not a negative actual minor.", flush=True)
    return False


def main():
    parser = ArgumentParser(description=__doc__)
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument("--occupancy", type=int)
    selection.add_argument("--max-occupancy", type=int, default=6)
    parser.add_argument("--max-seconds", type=float, help="optional wall-clock limit")
    arguments = parser.parse_args()
    limit = (arguments.occupancy if arguments.occupancy is not None
             else arguments.max_occupancy)
    if limit < 3 or (arguments.max_seconds is not None and arguments.max_seconds <= 0):
        parser.error("occupancy must be at least 3 and max-seconds must be positive")
    deadline = monotonic()+arguments.max_seconds if arguments.max_seconds is not None else float("inf")
    check_transfer(limit)
    occupancies = ([arguments.occupancy] if arguments.occupancy is not None
                   else range(3, limit+1))
    try:
        for occupancy in occupancies:
            if not certify(occupancy, deadline):
                raise SystemExit(1)
    except TimeoutError as error:
        print(error, flush=True)
        raise SystemExit(2) from error


if __name__ == "__main__":
    main()
