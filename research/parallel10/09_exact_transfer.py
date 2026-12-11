#!/usr/bin/env python3
"""Independent exact Markov-strip checks by binary path transfer.

This file imports no project checker.  It builds G_m from the mechanical-word
state path, validates the transfer against explicit subsets at small D, isolates
switch-count strata, and probes sparse resonances where n < floor(A*m/D).
"""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import comb, gcd


def epsilon_word(d, a):
    """Christoffel/mechanical 0-1 word, using integer ceilings."""
    return tuple(((j + 1) * a + d - 1) // d - (j * a + d - 1) // d
                 for j in range(d))


def trim(values):
    end = len(values)
    while end > 1 and values[end - 1] == 0:
        end -= 1
    return tuple(values[:end])


def transfer_strata(d, a, m):
    """Return p-stratified G_m via a two-state transfer with exact counters.

    A path state stores (used ones, previous bit, internal switches p, and
    qbase=#(1->0)-sum epsilon_j*x_j).  The final floor(A*m/D) shift is added
    only after the occupancy m is fixed.  A completed path contributes
    2^p t^q (1+t)^(2m-p), exactly as in the defining cut-cost formula.
    """
    assert d >= 2 and 1 <= a < d and gcd(d, a) == 1
    assert 1 <= m <= d
    eps = epsilon_word(d, a)
    states = {(0, 0, 0, 0): 1}
    for pos in range(d):
        following = defaultdict(int)
        remaining = d - pos - 1
        for (used, previous, switches, qbase), ways in states.items():
            for bit in (0, 1):
                next_used = used + bit
                if next_used > m or next_used + remaining < m:
                    continue
                change = int(pos > 0 and previous != bit)
                down = int(pos > 0 and previous == 1 and bit == 0)
                next_qbase = qbase + down - eps[pos] * bit
                following[(next_used, bit, switches + change, next_qbase)] += ways
        states = following

    nu = a * m // d
    strata = defaultdict(lambda: [0] * (2 * m + 1))
    for (used, _last, switches, qbase), ways in states.items():
        if used != m:
            continue
        shift = nu + qbase
        width = 2 * m - switches
        assert shift >= 0 and shift + width <= 2 * m, (d, a, m, switches, shift, width)
        row = strata[switches]
        factor = ways * (1 << switches)
        for k in range(width + 1):
            row[shift + k] += factor * comb(width, k)

    result = {p: tuple(row) for p, row in strata.items()}
    actual = tuple(sum(row[j] for row in result.values()) for j in range(2 * m + 1))
    assert sum(actual) == (4 ** m) * comb(d, m), (d, a, m, actual)
    assert max(j for j, value in enumerate(actual) if value) == (2 * m if m == d else 2 * m - 1)
    return result, actual


def brute_subset_strata(d, a, m):
    """Independent direct enumeration of m-subsets; used only for small D."""
    eps = epsilon_word(d, a)
    strata = defaultdict(lambda: [0] * (2 * m + 1))
    nu = a * m // d
    for chosen in combinations(range(d), m):
        selected = set(chosen)
        left, right = int(0 in selected), int(d - 1 in selected)
        adjacent = sum(int(j in selected and j + 1 in selected) for j in range(d - 1))
        switches = 2 * m - left - right - 2 * adjacent
        shift = nu + m - right - adjacent - sum(eps[j] for j in selected)
        width = 2 * m - switches
        assert shift >= 0 and shift + width <= 2 * m
        row = strata[switches]
        for k in range(width + 1):
            row[shift + k] += (1 << switches) * comb(width, k)
    return {p: tuple(row) for p, row in strata.items()}


def factorial_slacks(g):
    return tuple((j, j * g[j] ** 2 - (j + 1) * g[j - 1] * g[j + 1])
                 for j in range(1, len(g) - 1))


def first_negative(slacks):
    return next(((j, value) for j, value in slacks if value < 0), None)


def normalized_delta(g, m, n):
    """Exact Q_n^2-Q_(n-1)Q_(n+1), with Q_n=F_n/binom(n+2m-1,2m-1)."""
    M = 2 * m - 1

    def b(k):
        return comb(k + M, M)

    def f(k):
        if k < 0:
            return 0
        return sum(g[j] * comb(k - j + M, M) for j in range(min(k, len(g) - 1) + 1))

    numerator = f(n) ** 2 * b(n - 1) * b(n + 1) - f(n - 1) * f(n + 1) * b(n) ** 2
    denominator = b(n) ** 2 * b(n - 1) * b(n + 1)
    return Fraction(numerator, denominator), numerator


def check_transfer_oracle(max_d=11):
    phases = rows = 0
    for d in range(2, max_d + 1):
        for a in range(1, d):
            if gcd(d, a) != 1:
                continue
            for m in range(1, d + 1):
                transfer, actual = transfer_strata(d, a, m)
                brute = brute_subset_strata(d, a, m)
                assert transfer == brute, ("strata mismatch", d, a, m, transfer, brute)
                assert actual == tuple(sum(row[j] for row in brute.values())
                                       for j in range(2 * m + 1))
                rows += 1
            phases += 1
    print(f"Independent state transfer vs subset oracle: {phases} phases, {rows} "
          f"(D,A,m) rows matched exactly through D={max_d}.")


def check_max_switch_obstruction(max_d=9):
    first = None
    for d in range(2, max_d + 1):
        for a in range(1, d):
            if gcd(d, a) != 1:
                continue
            for m in range(3, d):
                strata, actual = transfer_strata(d, a, m)
                max_stratum = strata.get(2 * m, (0,) * (2 * m + 1))
                failure = first_negative(factorial_slacks(max_stratum))
                if failure and first is None:
                    first = (d, a, m, failure, max_stratum,
                             first_negative(factorial_slacks(actual)), actual)
    assert first is not None
    d, a, m, fail, stratum, actual_fail, actual = first
    assert (d, a, m) == (9, 4, 3), first
    assert stratum == (0, 64, 128, 192, 256, 0, 0)
    assert fail == (2, -4096)
    assert actual == (12, 616, 1704, 1936, 1036, 72, 0)
    assert actual_fail is None
    print(f"First p=2m factorial-LC obstruction with m>=3 through D={max_d}: "
          f"(D,A,m)=({d},{a},{m}), j={fail[0]}, slack={fail[1]}.")
    print(f"  max-switch stratum={stratum}; actual G={actual}; actual factorial failure={actual_fail}.")
    # Confirm the advertised whole family, not only the smallest member.
    family = []
    for mm in range(3, 9):
        dd, aa = 2 * mm + 3, mm + 1
        strata, whole = transfer_strata(dd, aa, mm)
        row = strata[2 * mm]
        bad = first_negative(factorial_slacks(row))
        whole_bad = first_negative(factorial_slacks(whole))
        family.append((mm, dd, aa, bad, whole_bad))
        assert bad is not None
    print(f"Family D=2m+3,A=m+1 (m=3..8), stratum/actual failures: {family}")


def choose_phase(d, m, nu):
    lo = (nu * d + m - 1) // m
    hi = ((nu + 1) * d + m - 1) // m - 1
    candidates = [a for a in range(max(1, lo), min(d - 1, hi) + 1) if gcd(a, d) == 1]
    assert candidates, (d, m, nu, lo, hi)
    return min(candidates, key=lambda a: (abs(2 * a * m - (2 * nu + 1) * d), a))


def target_binomial(d, a, m, nu):
    """Law of nu+Bin(m,1-a/d) as exact Fractions."""
    return {nu + k: Fraction(comb(m, k) * (d - a) ** k * a ** (m - k), d ** m)
            for k in range(m + 1)}


def total_variation(g, d, a, m, nu):
    mass = (4 ** m) * comb(d, m)
    target = target_binomial(d, a, m, nu)
    return sum(abs(Fraction(g[j], mass) - target.get(j, Fraction(0)))
               for j in range(2 * m + 1)) / 2


def sparse_low_depth_search():
    cases = 0
    first_minor_failure = first_ulc_failure = None
    largest_tv = largest_nontrivial_tv = None
    smallest_delta = None
    for d in (31, 47, 73, 101, 113):
        for m in range(3, 9):
            if m >= d:
                continue
            for nu in range(2, m):
                a = choose_phase(d, m, nu)
                assert a * m // d == nu
                strata, g = transfer_strata(d, a, m)
                bad_ulc = first_negative(factorial_slacks(g))
                if bad_ulc and first_ulc_failure is None:
                    first_ulc_failure = (d, a, m, nu, bad_ulc, g)
                for n in range(1, nu):
                    delta, integer_slack = normalized_delta(g, m, n)
                    if delta < 0 and first_minor_failure is None:
                        first_minor_failure = (d, a, m, nu, n, delta, integer_slack, g[:nu + 1])
                    entry = (delta, d, a, m, nu, n, integer_slack)
                    if smallest_delta is None or entry < smallest_delta:
                        smallest_delta = entry

                tv = total_variation(g, d, a, m, nu)
                coupling_bound = min(Fraction(1), Fraction(3 * m * m + m, 2 * d))
                assert tv <= coupling_bound, (d, a, m, nu, tv, coupling_bound)
                entry_tv = (tv, d, a, m, nu, coupling_bound)
                if largest_tv is None or entry_tv > largest_tv:
                    largest_tv = entry_tv
                if coupling_bound < 1 and (largest_nontrivial_tv is None
                                           or entry_tv > largest_nontrivial_tv):
                    largest_nontrivial_tv = entry_tv
                cases += 1
    assert first_minor_failure is None, first_minor_failure
    assert first_ulc_failure is None, first_ulc_failure
    print(f"Sparse resonances: {cases} exact phases (D in 31,47,73,101,113; "
          f"m=3..8; nu=2..m-1).")
    print(f"  normalized minor failure at n<nu: {first_minor_failure or 'none'}")
    print(f"  actual factorial-LC failure: {first_ulc_failure or 'none'}")
    print(f"  smallest exact low-depth delta: {smallest_delta}")
    print(f"  largest exact TV from nu+Bin(m,1-A/D): {largest_tv}")
    print(f"  largest TV among cases with a nontrivial coupling bound: "
          f"{largest_nontrivial_tv}")
    print("  Verified coupling bound TV <= min(1,(3m^2+m)/(2D)); "
          "on no endpoint/adjacent collision, J=nu+m-X with X hypergeometric.")


def large_sparse_anchor():
    """A nontrivial approximation check at sparse m with q=floor(D/A)=1."""
    d, a, m = 1001, 939, 8
    nu = a * m // d
    assert nu == 7 and d // a == 1
    _strata, g = transfer_strata(d, a, m)
    tv = total_variation(g, d, a, m, nu)
    bound = Fraction(3 * m * m + m, 2 * d)
    assert tv < bound < 1
    low_deltas = tuple((n, normalized_delta(g, m, n)) for n in range(1, nu))
    assert all(delta > 0 for _n, (delta, _integer_slack) in low_deltas)
    mass = (4 ** m) * comb(d, m)
    print(f"Large sparse anchor (D,A,m,nu,q)=({d},{a},{m},{nu},{d // a}):")
    print(f"  TV={tv} < exact coupling bound={bound}; total mass below nu="
          f"{Fraction(sum(g[:nu]), mass)}.")
    print(f"  Index-zero atom g_0/G(1)={Fraction(g[0], mass)} with g_0={g[0]}.")
    print(f"  all n<nu normalized minors positive: "
          f"{tuple((n, delta) for n, (delta, _slack) in low_deltas)}")


def main():
    check_transfer_oracle()
    check_max_switch_obstruction()
    sparse_low_depth_search()
    large_sparse_anchor()


if __name__ == "__main__":
    main()
