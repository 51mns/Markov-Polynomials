#!/usr/bin/env python3
"""Exact cyclic-run bounds, maximal-run coefficients, and a dominance obstruction."""

import sys

sys.dont_write_bytecode = True

from argparse import ArgumentParser
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
from math import comb, gcd
from pathlib import Path


DEFAULT_SOURCE = Path(__file__).resolve().parents[2]
SOURCE_SHA256 = "551313ef2958eb18f19321207c072516623604e073c61fea9b6aa205873c08c6"


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def mechanical(d, a):
    return tuple(((j + 1) * a + d - 1) // d - (j * a + d - 1) // d
                 for j in range(d))


def short_edges(d, a):
    epsilon = mechanical(d, a)
    ones = [j for j, bit in enumerate(epsilon) if bit]
    q, remainder = divmod(d, a)
    short = []
    long = []
    for j, start in enumerate(ones):
        gap = (ones[(j + 1) % a] - start) % d
        assert gap in (q, q + 1)
        (short if gap == q else long).append(j)
    assert len(short) == a - remainder and len(long) == remainder
    return ones, short, long


def maximal_run_formula(d, a, m, h):
    q = d // a
    nu = a * m // d
    assert 0 < 2 * a < d and q >= 2
    assert 1 <= h <= nu
    _, edges, _ = short_edges(d, a)
    selected_vertices = m - (q - 1) * h
    count = 0
    for chosen_edges in combinations(edges, h):
        vertices = {v for edge in chosen_edges for v in (edge, (edge + 1) % a)}
        count += choose(a - len(vertices), selected_vertices - len(vertices))
    return 4 ** (m - q * h) * count


def literal_low_coefficients(d, a, m):
    """Direct cyclic subsets and binomial coin factors, grouped by run count."""
    epsilon = mechanical(d, a)
    nu = a * m // d
    q, remainder = divmod(d, a)
    short_count = a - remainder
    out = [dict() for _ in range(nu)]
    for positions in combinations(range(d), m):
        selected = set(positions)
        state = [int(j in selected) for j in range(d)]
        runs = sum(state[j] and not state[j - 1] for j in range(d))
        grade = nu + runs - sum(epsilon[j] for j in positions)
        assert 1 <= runs <= m and grade >= 0
        for n in range(grade, nu):
            value = 4 ** runs * choose(2 * m - 2 * runs, n - grade)
            if value:
                out[n][runs] = out[n].get(runs, 0) + value
                h = nu - n
                assert runs <= min(a - h, m - q * h - max(0, h - short_count))
    return out


def long_cluster_count(d, a, m):
    """Independently construct one-long-gap clusters plus singleton epsilon-ones."""
    ones, _, edges = short_edges(d, a)
    q = d // a
    R = m - q
    assert R >= 2
    seen = set()
    nu = a * m // d
    for edge in edges:
        start = ones[edge]
        finish = ones[(edge + 1) % a]
        cluster = {(start + step) % d for step in range(q + 2)}
        assert finish in cluster
        available = [site for site in ones if site not in cluster]
        for extra in combinations(available, R - 2):
            selected = frozenset(cluster | set(extra))
            assert len(selected) == m
            state = [int(j in selected) for j in range(d)]
            runs = sum(state[j] and not state[j - 1] for j in range(d))
            assert runs == R - 1
            assert nu + runs - sum(site in selected for site in ones) == nu - 1
            assert selected not in seen
            seen.add(selected)
    return len(seen)


def main():
    if not __debug__:
        raise SystemExit("Run without -O or -OO.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--source-root", type=Path, default=DEFAULT_SOURCE)
    parser.add_argument("--max-d", type=int, default=13)
    args = parser.parse_args()
    if not 9 <= args.max_d <= 15:
        parser.error("--max-d must be in 9..15")
    source = args.source_root / "global_attack" / "verify_chambers.py"
    assert sha256(source.read_bytes()).hexdigest() == SOURCE_SHA256
    sys.path.insert(0, str(source.parent))
    from verify_chambers import numerator

    count = 0
    empty = 0
    digest = sha256()
    for d in range(5, args.max_d + 1):
        for a in range(2, (d + 1) // 2):
            if gcd(a, d) != 1:
                continue
            for m in range(1, d // 2 + 1):
                nu = a * m // d
                if not nu:
                    continue
                layers = literal_low_coefficients(d, a, m)
                full = numerator(d, a, m)
                q, remainder = divmod(d, a)
                for n in range(nu):
                    h = nu - n
                    R = m - q * h
                    expected = maximal_run_formula(d, a, m, h)
                    actual = layers[n].get(R, 0)
                    assert actual == expected, (a, d, m, h, actual, expected)
                    assert sum(layers[n].values()) == full[n]
                    if h == 1:
                        assert expected == (4 ** R * (a - remainder)
                                            * choose(a - 2, R - 1))
                    count += 1
                    empty += not expected
                    digest.update((f"{a},{d},{m},{h}:{expected}:{full[n]}\n").encode())
    print(f"Maximal-run formulas and complete cyclic/source coefficients: "
          f"{count} lower-degree cases; unattained run bounds={empty}; PASS")

    # A direct geometric check of the competing long-gap subfamily.
    a, d, m = 5, 14, 6
    q = d // a
    R = m - q
    short = maximal_run_formula(d, a, m, 1)
    layers = literal_low_coefficients(d, a, m)
    assert max(layers[0]) == 1
    assert maximal_run_formula(d, a, m, 2) == 0
    long_count = long_cluster_count(d, a, m)
    assert long_count == (a - 1) * choose(a - 2, R - 2)
    long_value = 4 ** (R - 1) * long_count
    assert Fraction(long_value, short) == Fraction((a - 1) * (R - 1),
                                                  4 * (a - R))
    print(f"Direct one-long-gap subfamily at (A,D,m)=(5,14,6): "
          f"Tshort={short}, Tlong={long_value}, ratio={Fraction(long_value, short)}; PASS")
    print("At the same phase, h=2 has no basic-bound stratum; "
          "the scarce-short-gap bound gives the attained maximum one run. PASS")

    for k in (2, 3, 4, 5):
        m = 3 * k
        a = m ** 3
        d = 3 * a - 1
        nu = a * m // d
        assert gcd(a, d) == 1 and nu == k and d // a == 2
        assert m <= d // 2
        physical_a = k * d + a
        physical_b = physical_a + d
        height = (k - 1) * d + k
        assert a * m % d == k
        assert gcd(physical_a, physical_b) == 1
        assert 0 < height - d < height + d < physical_a
        R = m - 2
        short = 4 ** R * choose(a - 2, R - 1)
        long = 4 ** (R - 1) * (a - 1) * choose(a - 2, R - 2)
        ratio = Fraction(long, short)
        assert ratio == Fraction((a - 1) * (m - 3), 4 * (a - m + 2))
        assert ratio > Fraction(m - 3, 4)
        print(f"m={m}, A=m^3, D=3A-1, n={nu-1}: Tlong/Tshort={ratio}; PASS")
    print(f"Finite diagnostic checksum={digest.hexdigest()}")
    print("All-parameter results are the run-budget proof and exact family formulas.")
    print("No normalized-LC or factorial-LC counterexample is asserted.")


if __name__ == "__main__":
    main()
