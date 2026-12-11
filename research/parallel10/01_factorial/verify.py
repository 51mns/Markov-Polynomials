#!/usr/bin/env python3
"""Exact obstruction to factorial-LC proofs by fixed transition strata.

The all-m proof is the gap-composition argument in REPORT_JA.md.
The finite checks verify its indexing from transition costs, then compare
the obstructing stratum with complete actual Christoffel numerators.
"""

import sys

sys.dont_write_bytecode = True

from argparse import ArgumentParser
from hashlib import sha256
from itertools import combinations
from math import comb, gcd
from pathlib import Path


DEFAULT_SOURCE = Path(__file__).resolve().parents[2]
SOURCE_SHA256 = "551313ef2958eb18f19321207c072516623604e073c61fea9b6aa205873c08c6"


def explicit_stratum(m):
    a = (m - 1) // 2
    return (0,) * a + tuple((4 ** m) * (ell + 1) for ell in range(m + 1))


def geometric_stratum(m):
    """Choose sites directly, without epsilon, grades, or gap counts."""
    d, a = 2 * m + 3, m + 1
    result = [0] * (2 * m)
    count = 0
    for sites in combinations(range(1, d - 1), m):
        if any(right - left < 2 for left, right in zip(sites, sites[1:])):
            continue
        selected = set(sites)
        word = [int(j in selected) for j in range(d)]
        p = cost = 0
        for j in range(1, d):
            if word[j] == word[j - 1]:
                continue
            residue = (-j * a) % d
            cost += residue if word[j] else d - residue
            p += 1
        assert p == 2 * m
        assert cost % d == (a * m) % d
        result[cost // d] += 4 ** m
        count += 1
    assert count == comb(m + 2, 2)
    return tuple(result), count


def ulc_slack(g, j):
    value = lambda i: g[i] if 0 <= i < len(g) else 0
    return j * value(j) ** 2 - (j + 1) * value(j - 1) * value(j + 1)


def main():
    if not __debug__:
        raise SystemExit("Run without -O or -OO.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--source-root", type=Path, default=DEFAULT_SOURCE)
    parser.add_argument("--max-m", type=int, default=9)
    args = parser.parse_args()
    if not 3 <= args.max_m <= 12:
        parser.error("--max-m must be between 3 and 12")
    source = args.source_root / "global_attack" / "verify_chambers.py"
    if not source.is_file():
        parser.error(f"fixed source verifier not found: {source}")
    source_digest = sha256(source.read_bytes()).hexdigest()
    assert source_digest == SOURCE_SHA256
    sys.path.insert(0, str(source.parent))
    from verify_chambers import numerator

    digest = sha256()
    subsets = 0
    for m in range(2, args.max_m + 1):
        d, a = 2 * m + 3, m + 1
        assert gcd(a, d) == 1 and m <= d // 2
        if m >= 3:
            assert a * m >= d
        epsilon = tuple(((j + 1) * a + d - 1) // d
                        - (j * a + d - 1) // d for j in range(d))
        assert epsilon == (1, 0) * (m + 1) + (0,)
        shift = (m - 1) // 2
        assert a * m // d == shift
        expected = explicit_stratum(m)
        actual, count = geometric_stratum(m)
        padded = expected + (0,) * (2 * m - len(expected))
        assert actual == padded
        subsets += count
        for ell in range(1, m):
            j = shift + ell
            assert ulc_slack(actual, j) == 16 ** m * (shift - ell * (ell + 1))
        j = shift + m - 1
        stratum_slack = ulc_slack(actual, j)
        assert stratum_slack < 0
        full = numerator(d, a, m)
        full_slack = ulc_slack(full, j)
        assert full_slack > 0
        remainder = tuple(value - actual[i] for i, value in enumerate(full))
        assert min(remainder) >= 0
        cross = (2 * j * actual[j] * remainder[j]
                 - (j + 1) * (actual[j - 1] * remainder[j + 1]
                              + remainder[j - 1] * actual[j + 1]))
        assert full_slack == (stratum_slack + ulc_slack(remainder, j) + cross)
        digest.update((f"{a},{d},{m},{j}:{stratum_slack}:{full_slack}\n").encode())
        print(f"A={a}, D={d}, m={m}, j={j}: "
              f"stratum_ULC={stratum_slack}, full_ULC={full_slack}; PASS")

    assert explicit_stratum(5) == (
        0, 0, 1024, 2048, 3072, 4096, 5120, 6144)
    assert ulc_slack(explicit_stratum(5), 4) == -4194304
    print(f"Direct geometric states matched {args.max_m - 1} phases, "
          f"{subsets} maximal-transition subsets.")
    print(f"Fixed source verifier sha256={source_digest}")
    print(f"Diagnostic checksum={digest.hexdigest()}")
    print("All-m conclusion: fixed-transition strata are not factorial-LC.")
    print("No counterexample to the complete actual Christoffel numerator is asserted.")


if __name__ == "__main__":
    main()
