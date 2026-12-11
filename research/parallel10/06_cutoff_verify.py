#!/usr/bin/env python3
"""Exact two-cone certificates for right occupancy D-1 at the first cutoff.

The degree proof is in 06_cutoff.md, section 3. The coefficients are mixed
forward differences on a complete total-degree simplex, not a finite sweep
interpreted as evidence for all D. A negative basis coefficient only rejects
this sufficient certificate.
"""

from argparse import ArgumentParser
from functools import lru_cache
from hashlib import sha256
from math import comb, gcd
from time import monotonic


@lru_cache(maxsize=None)
def kernel(d, n):
    if n < 0:
        return 0
    return sum(comb(2*d-4, j)*comb(n-j+2*d-3, n-j)
               for j in range(min(n, 2*d-4)+1))


def coefficient(d, c, n):
    return 4*(c*kernel(d, n)+(d-c)*kernel(d, n-1))


def minor(q, cone, x, y):
    if cone == "small_complement_phase":
        c = x+1
        d = 2*c+y+1
        n = q
        correction = 8*c*c*(q*(d-4)+d-c-5)
    else:
        aphase = x+1
        c = aphase+y+1
        d = aphase+c
        n = q-1
        correction = 4*(2*c-d)*(q*(d-4)+d-c-3)
    return (coefficient(d, c, n)**2
            -coefficient(d, c, n-1)*(coefficient(d, c, n+1)+correction))


def shear_oracle(a, d, end):
    """Original ordered A/D elementary shears, with no strip compression."""
    b = a+d
    row = [[0]*(end+1) for _ in range(2)]
    row[0][0] = row[1][0] = 1

    def add(target, source, height):
        for j in range(end+1-height):
            target[j+height] += source[j]

    remainder = d
    while remainder:
        if remainder > 0:
            add(row[0], row[1], remainder)
            add(row[1], row[0], b-remainder)
            remainder -= a
        else:
            add(row[1], row[0], -remainder)
            add(row[0], row[1], a+remainder)
            remainder += b
    return [x+y for x, y in zip(*row)]


def check_oracle():
    count = 0
    for d in range(3, 13):
        for phase in range(1, d):
            if gcd(d, phase) != 1:
                continue
            c = d-phase
            for q in range(1, 5):
                a = q*d+phase
                n = q if 2*c < d else q-1
                correction = (8*c*c*(q*(d-4)+d-c-5) if 2*c < d
                              else 4*(2*c-d)*(q*(d-4)+d-c-3))
                center = c+n*d
                actual = shear_oracle(a, d, center+d)
                assert actual[center] == coefficient(d, c, n)
                assert (actual[center-d] if center >= d else 0) == coefficient(d, c, n-1)
                assert actual[center+d] == coefficient(d, c, n+1)+correction
                count += 3
    print(f"Uncompressed elementary-shear oracle matched {count} actual coefficients.",
          flush=True)


def certify(q, cone, deadline):
    n = q if cone == "small_complement_phase" else q-1
    degree = 2*n+2
    values = {}
    for x in range(degree+1):
        if monotonic() > deadline:
            raise TimeoutError(f"time limit at q={q}, cone={cone}")
        for y in range(degree+1-x):
            values[x, y] = minor(q, cone, x, y)
    assert values[0, 0] > 0
    count = 0
    digest = sha256()
    basis = {}
    for i in range(degree+1):
        for j in range(degree+1-i):
            value = sum((-1)**(i+j-x-y)*comb(i, x)*comb(j, y)*values[x, y]
                        for x in range(i+1) for y in range(j+1))
            if value < 0:
                print(f"FAILED sufficient certificate q={q}, cone={cone}, "
                      f"index=({i},{j}), exact_coefficient={value}.", flush=True)
                return False
            if value:
                basis[i, j] = value
                count += 1
                digest.update(f"{i},{j}:{value}\n".encode())
    for x, y in ((degree+1, 0), (0, degree+1), (degree, degree)):
        reconstruction = sum(value*comb(x, i)*comb(y, j)
                             for (i, j), value in basis.items() if i <= x and j <= y)
        assert reconstruction == minor(q, cone, x, y)
    print(f"q={q}, cone={cone}: all-D positive, degree={degree}, "
          f"nonzero_terms={count}, sha256={digest.hexdigest()}.", flush=True)
    return True


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--max-q", type=int, default=13)
    parser.add_argument("--max-seconds", type=float, default=60)
    arguments = parser.parse_args()
    if arguments.max_q < 1 or arguments.max_seconds <= 0:
        parser.error("max-q and max-seconds must be positive")
    deadline = monotonic()+arguments.max_seconds
    check_oracle()
    try:
        for q in range(1, arguments.max_q+1):
            for cone in ("small_complement_phase", "large_complement_phase"):
                if not certify(q, cone, deadline):
                    raise SystemExit(1)
    except TimeoutError as error:
        print(error, flush=True)
        raise SystemExit(2) from error


if __name__ == "__main__":
    main()
