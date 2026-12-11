#!/usr/bin/env python3
"""Exact checks for normalized height sequences Q_n = F_n / binom(n+M,M).

For a nonnegative integer numerator g=(g_0,...,g_d), M=2m-1, this script
forms F_n=[t^n]g(t)/(1-t)^(M+1) and tests the normalized Turan minors using
integer cross multiplication.  Markov numerators are imported from the
Euclidean shear recurrence in global_attack/verify_strip.py; a separate
small subset enumeration is used as an oracle.

The default run is a bounded deterministic check.  --structured adds selected
phases beyond D=34, with all occupancies and a finite run of exact minors.
These computations are diagnostics, not an all-n proof.
"""

from argparse import ArgumentParser
from math import comb, gcd
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "global_attack"))
from verify_strip import numerators


def trim(poly):
    end = len(poly)
    while end > 1 and poly[end - 1] == 0:
        end -= 1
    return tuple(poly[:end])


def ordinary_lc_slack(g, j):
    return g[j] * g[j] - g[j - 1] * g[j + 1]


def factorial_lc_slack(g, j):
    """LC slack of h_j=j!g_j, divided by the positive ((j-1)!)^2."""
    return j * g[j] * g[j] - (j + 1) * g[j - 1] * g[j + 1]


def reflected_factorial_lc_slack(g, j):
    """LC slack of h_k=k!g_{d-k}, at k=d-j, up to a positive factor."""
    degree = len(g) - 1
    return (degree - j) * g[j] * g[j] - (degree - j + 1) * g[j - 1] * g[j + 1]


def lc_failure(g, slack_function):
    for j in range(1, len(g) - 1):
        if slack_function(g, j) < 0:
            return j, slack_function(g, j)
    return None


def denominator_coefficient(n, M):
    return comb(n + M, M) if n >= 0 else 0


def coefficient_row(g, M, max_n):
    """Convolve g with the negative-binomial denominator through max_n."""
    out = [0] * (max_n + 1)
    for j, value in enumerate(g):
        if not value:
            continue
        for n in range(j, max_n + 1):
            out[n] += value * comb(n - j + M, M)
    return out


def normalized_minor_numerator(f, M, n):
    """Positive-denominator multiple of Q_n^2-Q_(n-1)Q_(n+1)."""
    assert n >= 1 and n + 1 < len(f)
    f_prev, f_center, f_next = f[n - 1:n + 2]
    b_prev = denominator_coefficient(n - 1, M)
    b_center = denominator_coefficient(n, M)
    b_next = denominator_coefficient(n + 1, M)
    return f_center * f_center * b_prev * b_next - f_prev * f_next * b_center * b_center


def first_normalized_failure(g, M, max_n):
    f = coefficient_row(g, M, max_n + 1)
    for n in range(1, max_n + 1):
        slack = normalized_minor_numerator(f, M, n)
        if slack < 0:
            return n, slack
    return None


def brute_subset_numerators(d, a):
    """Enumerate binary words and group their cut-cost polynomials by m."""
    rows = [[0] * (2 * m + 1) for m in range(d + 1)]
    for mask in range(1 << d):
        word = [(mask >> j) & 1 for j in range(d)]
        m = sum(word)
        if m == 0:
            continue
        transitions = cost = 0
        for cut in range(1, d):
            before, after = word[cut - 1], word[cut]
            if before == after:
                continue
            residue = (-cut * a) % d
            cost += residue if after else d - residue
            transitions += 1
        assert cost % d == (a * m) % d, (d, a, m, cost)
        shift = cost // d
        for step in range(2 * m - transitions + 1):
            rows[m][shift + step] += (1 << transitions) * comb(2 * m - transitions, step)
    return rows


def check_generic_examples(random_trials=500):
    """Falsify ordinary numerator LC => normalized LC, including seeded samples."""
    g = (1, 10, 100)
    assert lc_failure(g, ordinary_lc_slack) is None
    assert factorial_lc_slack(g, 1) == -100
    examples = []
    for M in (3, 4, 5, 8):
        failure = first_normalized_failure(g, M, 3 * M + 8)
        assert failure is not None and failure[0] == 1
        examples.append((M, failure[0], failure[1]))

    rng = random.Random(20261211)
    sampled = accepted = failed = 0
    first_random = None
    while sampled < random_trials and accepted < 10000:
        candidate = tuple(rng.randint(1, 80) for _ in range(3))
        if lc_failure(candidate, ordinary_lc_slack) is not None:
            accepted += 1
            continue
        accepted += 1
        sampled += 1
        failure = first_normalized_failure(candidate, 3, 12)
        if failure is not None:
            failed += 1
            if first_random is None:
                first_random = (candidate, failure)
    assert sampled == random_trials
    print(f"Generic implication counterexample g={g}: normalized delta_1 < 0 for ")
    print(f"  (M,n,integer slack) = {examples}.")
    print(f"Seeded positive LC triples: {failed}/{sampled} failed normalized LC at M=3; "
          f"first={first_random}.")


def check_subset_oracle(max_d):
    phases = rows_checked = reflection_checks = 0
    for d in range(2, max_d + 1):
        section_cache = {}
        for a in range(1, d):
            if gcd(d, a) != 1:
                continue
            if a not in section_cache:
                section_cache[a] = numerators(d, a)
            shear_rows = section_cache[a]
            oracle_rows = brute_subset_numerators(d, a)
            for m in range(1, d + 1):
                expected = oracle_rows[m]
                actual = shear_rows[(a * m) % d]
                assert actual == expected, (d, a, m, actual, expected)
                assert sum(actual) == (4 ** m) * comb(d, m), (d, a, m)
                rows_checked += 1
                if m < d:
                    opposite = d - a
                    if opposite not in section_cache:
                        section_cache[opposite] = numerators(d, opposite)
                    reflected = trim(section_cache[opposite][(opposite * m) % d])
                    assert trim(actual) == tuple(reversed(reflected)), (
                        "phase-reflection identity", d, a, m, actual, reflected)
                    reflection_checks += 1
            phases += 1
    print(f"Independent subset oracle: {phases} reduced phases, {rows_checked} "
          f"occupancy numerators matched exactly (D<={max_d}).")
    print(f"Phase reflection A<->D-A: {reflection_checks} exact numerator reversals matched.")


def selected_occupancies(d, a):
    q = d // a
    candidates = {1, d - 1, d, d // 2, q, q + 1}
    for resonance in range(1, min(a, 6) + 1):
        candidates.add(resonance * q + 1)
    return sorted(m for m in candidates if 1 <= m <= d)


def check_phase_set(phases, scan_all_occupancies=True, n_multiple=2, n_limit=None):
    phase_count = row_count = minor_count = 0
    first_ordinary = first_factorial = first_reflected = first_minor = None
    closest_factorial = None
    closest_reflected = None
    largest_n = 0
    for d, a in phases:
        assert 1 <= a < d and gcd(a, d) == 1
        sections = numerators(d, a)
        occupancies = range(1, d + 1) if scan_all_occupancies else selected_occupancies(d, a)
        for m in occupancies:
            g = trim(sections[(a * m) % d])
            degree = len(g) - 1
            M = 2 * m - 1
            assert all(value >= 0 for value in g), (d, a, m, g)
            ordinary = lc_failure(g, ordinary_lc_slack)
            fact = lc_failure(g, factorial_lc_slack)
            reflected = (lc_failure(g, reflected_factorial_lc_slack) if m < d else None)
            if ordinary and first_ordinary is None:
                first_ordinary = (d, a, m, *ordinary, g)
            if fact and first_factorial is None:
                first_factorial = (d, a, m, *fact, g)
            if reflected and first_reflected is None:
                first_reflected = (d, a, m, *reflected, g)

            if m < d:
                assert degree == M, (d, a, m, degree, M)
            else:
                assert degree == M + 1, (d, a, m, degree, M)

            for label, failure, slack_fn in (
                    ("factorial", fact, factorial_lc_slack),
                    ("reflected", reflected, reflected_factorial_lc_slack)):
                if label == "reflected" and m == d:
                    continue
                if not failure:
                    slacks = [slack_fn(g, j) for j in range(1, degree)]
                    if slacks:
                        candidate = (min(slacks), d, a, m)
                        if label == "factorial" and (closest_factorial is None
                                                      or candidate < closest_factorial):
                            closest_factorial = candidate
                        if label == "reflected" and (closest_reflected is None
                                                      or candidate < closest_reflected):
                            closest_reflected = candidate

            max_n = (max(2, n_limit) if n_limit is not None
                     else max(2, n_multiple * M + 8))
            largest_n = max(largest_n, max_n)
            failure = first_normalized_failure(g, M, max_n)
            if failure is not None and first_minor is None:
                first_minor = (d, a, m, M, *failure, g)
            minor_count += max_n
            row_count += 1
        phase_count += 1

    label = "all occupancies" if scan_all_occupancies else "selected occupancies"
    print(f"Markov phase sweep ({label}): {phase_count} phases, {row_count} rows, "
          f"{minor_count} exact normalized minors through n<={largest_n} (per-row bound).")
    print(f"  ordinary numerator-LC failure: {first_ordinary or 'none'}")
    print(f"  j!g_j-LC failure: {first_factorial or 'none'}; smallest slack={closest_factorial}")
    print(f"  reflected factorial-LC failure: {first_reflected or 'none'}; "
          f"smallest slack={closest_reflected}")
    print(f"  normalized Q minor failure: {first_minor or 'none'}")
    return first_ordinary, first_factorial, first_reflected, first_minor


def structured_phases():
    """Large shallow, central, and low-denominator resonance families."""
    phases = set()
    for d in (47, 61, 79, 97, 113):
        for a in (2, d // 2):
            if 1 <= a < d and gcd(a, d) == 1:
                phases.add((d, a))
    for d in (47, 61, 79):
        for a in (d // 3, d // 4):
            if 1 <= a < d and gcd(a, d) == 1:
                phases.add((d, a))
    return sorted(phases)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--max-d", type=int, default=16,
                        help="largest denominator in the all-phase exact sweep (2..45)")
    parser.add_argument("--oracle-max-d", type=int, default=9,
                        help="largest denominator in the exhaustive subset oracle (2..14)")
    parser.add_argument("--structured", action="store_true",
                        help="also inspect curated phases with 47<=D<=113")
    parser.add_argument("--minor-n-max", type=int,
                        help="fixed largest n for each exact minor scan; default is 2M+8")
    parser.add_argument("--random-triples", type=int, default=300,
                        help="seeded random ordinary-LC triples in the generic implication check")
    args = parser.parse_args()
    if not 2 <= args.max_d <= 45:
        parser.error("--max-d must be between 2 and 45")
    if not 2 <= args.oracle_max_d <= 14:
        parser.error("--oracle-max-d must be between 2 and 14")
    if args.random_triples < 1:
        parser.error("--random-triples must be positive")
    if args.minor_n_max is not None and args.minor_n_max < 1:
        parser.error("--minor-n-max must be positive")

    check_generic_examples(args.random_triples)
    check_subset_oracle(args.oracle_max_d)
    check_phase_set(((d, a) for d in range(2, args.max_d + 1)
                     for a in range(1, d) if gcd(d, a) == 1),
                    scan_all_occupancies=True, n_limit=args.minor_n_max)
    if args.structured:
        check_phase_set(structured_phases(), scan_all_occupancies=True)


if __name__ == "__main__":
    main()
