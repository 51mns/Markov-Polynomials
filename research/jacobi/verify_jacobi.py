#!/usr/bin/env python3
"""Exact small and finite checks for the phase 1 / phase D-1 run formulas.

No symbolic algebra package is used.  The checker's main data are integer
coefficient lists and exact binomial sums.  The geometric subset oracle and
the full Christoffel matrix products are independent cross-checks.
"""

from argparse import ArgumentParser
from collections import defaultdict
from itertools import product
from math import comb, gcd
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "global_attack"))
sys.path.insert(0, str(ROOT))
from verify_strip import numerators  # noqa: E402
from verify_markov import christoffel, direct_numerator  # noqa: E402


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def trim(poly):
    poly = list(poly)
    while len(poly) > 1 and poly[-1] == 0:
        poly.pop()
    return poly


def add_poly(target, source, scale=1, shift=0):
    needed = len(source) + shift
    if len(target) < needed:
        target.extend([0] * (needed - len(target)))
    for degree, value in enumerate(source):
        target[degree + shift] += scale * value


def mul_one_plus(poly, power):
    """Multiply an integer polynomial by (1+t)^power."""
    assert power >= 0
    result = [0] * (len(poly) + power)
    for i, value in enumerate(poly):
        for j in range(power + 1):
            result[i + j] += value * comb(power, j)
    return trim(result)


def div_one_plus(poly):
    """Exact division by (1+t); raise if the remainder is nonzero."""
    poly = trim(poly)
    assert len(poly) > 1
    quotient = [0] * (len(poly) - 1)
    quotient[0] = poly[0]
    for i in range(1, len(quotient)):
        quotient[i] = poly[i] - quotient[i - 1]
    remainder = poly[-1] - quotient[-1]
    assert remainder == 0, (poly, quotient, remainder)
    return trim(quotient)


def times_one_plus_power(poly, exponent):
    """Multiply/divide by an integral power of 1+t, checking exactness."""
    if exponent >= 0:
        return mul_one_plus(poly, exponent)
    result = trim(poly)
    for _ in range(-exponent):
        result = div_one_plus(result)
    return result


def phase_run_numerator(d, occupancy, phase):
    """Numerator from exact run counts for phase A=1 or A=D-1."""
    assert d >= 2 and 1 <= occupancy < d and phase in (1, d - 1)
    zeros = d - occupancy
    result = [0] * (2 * occupancy + 1)
    for endpoints in range(3):
        for runs in range(1, occupancy + 1):
            count = choose(occupancy - 1, runs - 1) * choose(zeros - 1, runs - endpoints)
            if endpoints == 1:
                count *= 2
            if not count:
                continue
            transitions = 2 * runs - endpoints
            if phase == 1:
                height = runs - endpoints
            else:
                height = runs - 1
            coin_degree = 2 * occupancy - transitions
            assert height >= 0 and coin_degree >= 0, (d, occupancy, phase, runs, endpoints)
            add_poly(result,
                     [2**transitions * count * choose(coin_degree, j)
                      for j in range(coin_degree + 1)],
                     shift=height)
    return trim(result)


def phase_one_run_coefficient(occupancy, zeros, n):
    """The supplied phase-1 run/Jacobi coefficient factorization."""
    total = 0
    for endpoints in range(3):
        for runs in range(1, occupancy + n + endpoints + 1):
            degree = runs - endpoints
            count = choose(occupancy - 1, runs - 1) * choose(zeros - 1, degree)
            if endpoints == 1:
                count *= 2
            if not count:
                continue
            transitions = 2 * runs - endpoints
            coin_degree = 2 * occupancy - transitions
            smooth = sum(
                choose(coin_degree, j)
                * choose(n - degree - j + 2 * occupancy - 1, n - degree - j)
                for j in range(n - degree + 1)
            )
            total += count * 2**transitions * smooth
    return total


def subset_numerators(d, phase):
    """Independent exact subset expansion by cut costs for every occupancy."""
    assert d >= 2 and 0 < phase < d and gcd(phase, d) == 1
    result = {phase * m % d: [0] * (2 * m + 1) for m in range(1, d + 1)}
    for word in product((0, 1), repeat=d):
        m = sum(word)
        if not m:
            continue
        transitions = cost = 0
        for cut in range(1, d):
            before, after = word[cut - 1], word[cut]
            if before == after:
                continue
            residue = (-cut * phase) % d
            cost += residue if after else d - residue
            transitions += 1
        degree, residue = divmod(cost, d)
        assert residue == phase * m % d, (d, phase, word, residue)
        coin_degree = 2 * m - transitions
        add_poly(result[residue],
                 [2**transitions * choose(coin_degree, j)
                  for j in range(coin_degree + 1)],
                 shift=degree)
    return {s: trim(poly) for s, poly in result.items()}


def complement_reflection(poly_u, m, u):
    """Return t^(2u-1)(1+t)^(2(m-u))*poly_u(1/t), exactly."""
    poly_u = trim(poly_u)
    reflected = [0] * (2 * u)
    for degree, value in enumerate(poly_u):
        target_degree = 2 * u - 1 - degree
        assert target_degree >= 0, (poly_u, m, u)
        reflected[target_degree] += value
    return times_one_plus_power(reflected, 2 * (m - u))


def phase_dminus1_cross_reflection(poly_phase1, m, d):
    """From bit complement: G_m^(D-1) = G_(D-m)^1/(1+t)^(2(D-2m))."""
    u = d - m
    return times_one_plus_power(poly_phase1, 2 * (m - u))


def numerator_coefficients(poly, occupancy, max_n):
    """Coefficients of G(t)/(1-t)^(2m), n=0..max_n."""
    return [
        sum(value * choose(n - j + 2 * occupancy - 1, 2 * occupancy - 1)
            for j, value in enumerate(poly) if j <= n)
        for n in range(max_n + 1)
    ]


def series_minor(values, n):
    return values[n] * values[n] - values[n - 1] * values[n + 1]


def k_power_series(power, maximum):
    """Coefficients through t^maximum of ((1+t)/(1-t))^power."""
    assert power >= 0
    if power == 0:
        return [1] + [0] * maximum
    return [
        sum(choose(power, j) * choose(n - j + power - 1, power - 1)
            for j in range(min(power, n) + 1))
        for n in range(maximum + 1)
    ]


def convolve_prefix(left, right, maximum):
    return [sum(left[j] * right[n - j] for j in range(n + 1))
            for n in range(maximum + 1)]


def actual_heights(a, d):
    """Group every monomial of the full Markov polynomial by h=Di+a(a-1-k)."""
    polynomial = direct_numerator(christoffel(a, a + d))
    heights = defaultdict(int)
    for (i, k), coefficient in polynomial.items():
        height = d * i + a * (a - 1 - k)
        heights[height] += coefficient
    return heights


def strip_height_coefficient(table, a, d, height):
    """Infinite strip coefficient at height h, with no cutoff imposed."""
    phase = a % d
    assert gcd(phase, d) == 1
    quotient, residue = divmod(height, d)
    occupancy = residue * pow(phase, -1, d) % d or d
    poly = table[residue]
    return sum(value * choose(quotient - j + 2 * occupancy - 1, 2 * occupancy - 1)
               for j, value in enumerate(poly) if j <= quotient)


def check_phase_formulas(max_d=32, subset_max=12, max_n=12):
    shear_coefficients = phase1_polynomials = phase_last_polynomials = 0
    subset_polynomials = all_phase_reflections = cross_reflections = 0
    for d in range(2, max_d + 1):
        tables = {phase: numerators(d, phase)
                  for phase in range(1, d) if gcd(phase, d) == 1}
        for phase in ((1,) if d == 2 else (1, d - 1)):
            table = tables[phase]
            for m in range(1, d):
                residue = phase * m % d
                run = phase_run_numerator(d, m, phase)
                assert run == trim(table[residue]), (d, phase, m, run, table[residue])

                if phase == 1:
                    phase1_polynomials += 1
                    for n in range(max_n + 1):
                        expected = sum(
                            value * choose(n - j + 2 * m - 1, 2 * m - 1)
                            for j, value in enumerate(run) if j <= n)
                        assert phase_one_run_coefficient(m, d - m, n) == expected, (
                            d, m, n, expected)
                        shear_coefficients += 1
                if phase == d - 1:
                    phase_last_polynomials += 1

        for phase, table in tables.items():
            if d <= subset_max:
                oracle = subset_numerators(d, phase)
                for m in range(1, d):
                    residue = phase * m % d
                    assert trim(table[residue]) == oracle[residue], (
                        "subset oracle", d, phase, m, table[residue], oracle[residue])
                    subset_polynomials += 1

            for m in range(1, d):
                u = d - m
                reflected = complement_reflection(
                    table[phase * u % d], m, u)
                assert trim(table[phase * m % d]) == reflected, (
                    "all-phase reciprocal reflection", d, phase, m,
                    table[phase * m % d], reflected)
                all_phase_reflections += 1

        if d > 2:
            table_last = tables[d - 1]
            table_one = tables[1]
            for m in range(1, d):
                u = d - m
                cross = phase_dminus1_cross_reflection(table_one[u], m, d)
                assert trim(table_last[d - m]) == cross, (
                    "phase D-1 bit-complement", d, m, trim(table_last[d-m]), cross)
                cross_reflections += 1

    print(f"Phase A=1 run factorization matched shear numerators in "
          f"{phase1_polynomials} complete numerator polynomials; supplied convolution "
          f"formula matched {shear_coefficients} coefficients through n={max_n}.")
    print(f"Phase A=D-1 run formula matched {phase_last_polynomials} complete numerator "
          f"polynomials; independent cut-cost subset oracle matched {subset_polynomials} "
          f"phase/occupancy polynomials (D<={subset_max}).")
    print(f"All-phase reciprocal reflection matched {all_phase_reflections} occupancies; "
          f"phase D-1 cross-phase bit-complement matched {cross_reflections} occupancies.")


def search_finite_behavior(max_d=41, max_n=24):
    a2_phases = a2_occupancies = a2_minors = 0
    a2_first_g_failure = a2_first_series_failure = None
    a2_smallest_minor = None
    for d in range(3, max_d + 1, 2):
        phase = 2
        table = numerators(d, phase)
        a2_phases += 1
        for m in range(1, d):
            poly = table[phase * m % d]
            for j in range(1, len(poly) - 1):
                slack = poly[j] ** 2 - poly[j - 1] * poly[j + 1]
                if slack < 0 and a2_first_g_failure is None:
                    a2_first_g_failure = (d, m, j, slack)
            values = numerator_coefficients(poly, m, max_n + 1)
            for n in range(1, max_n + 1):
                delta = series_minor(values, n)
                if delta < 0 and a2_first_series_failure is None:
                    a2_first_series_failure = (d, m, n, delta)
                if a2_smallest_minor is None or delta < a2_smallest_minor[0]:
                    a2_smallest_minor = (delta, d, m, n)
                a2_minors += 1
            a2_occupancies += 1

    print(f"A=2 finite search: {a2_phases} odd denominators through D={max_d}, "
          f"{a2_occupancies} occupancies, {a2_minors} actual-series minors through n={max_n}.")
    print(f"  first numerator log-concavity failure: {a2_first_g_failure or 'none'}")
    print(f"  first actual-series minor failure: {a2_first_series_failure or 'none'}")
    print(f"  smallest tested actual-series minor: {a2_smallest_minor}")

    central_count = 0
    central_examples = []
    central_first_failure = None
    for d in range(5, max_d + 1, 2):
        m = (d - 1) // 2
        for phase in (m, m + 1):
            table = numerators(d, phase)
            poly = table[phase * m % d]
            values = numerator_coefficients(poly, m, max_n + 1)
            first_three = tuple((poly + [0, 0, 0])[:3])
            delta1 = series_minor(values, 1)
            example = (d, phase, m, first_three, delta1)
            if len(central_examples) < 12:
                central_examples.append(example)
            for n in range(1, max_n + 1):
                if series_minor(values, n) < 0 and central_first_failure is None:
                    central_first_failure = (d, phase, m, n, series_minor(values, n))
                central_count += 1
    print(f"Central slope/occupancy search: {central_count} minors for A=(D±1)/2, "
          f"m=(D-1)/2; first failure: {central_first_failure or 'none'}.")
    for d, phase, m, first_three, delta1 in central_examples:
        print(f"  center D={d}, A={phase}, m={m}: g0..g2={first_three}, Delta(n=1)={delta1}")


def check_full_cutoff():
    """Check both strip phases below cutoff and a conjugation failure at cutoff."""
    d = 3
    a_one, a_last = 10, 11  # residues 1 and D-1
    table_one, table_last = numerators(d, 1), numerators(d, d - 1)
    full_one, full_last = actual_heights(a_one, d), actual_heights(a_last, d)

    # All positive heights below each polynomial's z^a cutoff match its strip.
    below = 0
    for a, table, full in ((a_one, table_one, full_one), (a_last, table_last, full_last)):
        for height in range(1, a):
            expected = strip_height_coefficient(table, a, d, height)
            assert full.get(height, 0) == expected, (a, height, full.get(height, 0), expected)
            below += 1

    # For residue 1, phase A=1 occupancy 1 and phase A=D-1 occupancy 2
    # obey H_(D-1,2)=((1+t)/(1-t))^2 H_(1,1) before either cutoff.
    low_one = numerator_coefficients(table_one[1], 1, 3)
    high_last = numerator_coefficients(table_last[1], 2, 3)
    k2 = k_power_series(2, 3)
    predicted_high = convolve_prefix(k2, low_one, 3)
    assert predicted_high == high_last
    for n in range(3):
        height = 1 + n * d
        assert full_one.get(height, 0) == low_one[n]
        assert full_last.get(height, 0) == high_last[n]

    # At h=a_one the actual phase-1 coefficient is already cutoff-affected,
    # while phase D-1 is still inside its own cutoff.
    cutoff_height = a_one
    actual_low = full_one.get(cutoff_height, 0)
    strip_low = strip_height_coefficient(table_one, a_one, d, cutoff_height)
    actual_high = full_last.get(cutoff_height, 0)
    strip_high = strip_height_coefficient(table_last, a_last, d, cutoff_height)
    n = (cutoff_height - 1) // d
    low_actual_prefix = [full_one.get(1 + j * d, 0) for j in range(n + 1)]
    actual_conjugate = convolve_prefix(k_power_series(2, n), low_actual_prefix, n)[n]
    assert (actual_low, strip_low, actual_high, strip_high, actual_conjugate) == (
        38, 40, 328, 328, 326)
    assert actual_high != actual_conjugate
    print(f"Full Markov cutoff: {below} in-cutoff heights match strip coefficients. "
          f"At D=3, a=10/11, h=10: phase-1 actual/strip={actual_low}/{strip_low}, "
          f"phase-(D-1) actual/strip={actual_high}/{strip_high}; using actual phase-1 "
          f"coefficients gives conjugated value {actual_conjugate}, not {actual_high}.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--max-phase-denominator", type=int, default=32)
    parser.add_argument("--subset-max", type=int, default=12)
    parser.add_argument("--max-search-denominator", type=int, default=41)
    parser.add_argument("--max-n", type=int, default=24)
    args = parser.parse_args()
    if not 2 <= args.max_phase_denominator <= 64:
        parser.error("--max-phase-denominator must be 2..64")
    if not 2 <= args.subset_max <= 14:
        parser.error("--subset-max must be 2..14")
    if not 3 <= args.max_search_denominator <= 101:
        parser.error("--max-search-denominator must be 3..101")
    if not 1 <= args.max_n <= 64:
        parser.error("--max-n must be 1..64")

    check_phase_formulas(args.max_phase_denominator, args.subset_max, args.max_n)
    search_finite_behavior(args.max_search_denominator, args.max_n)
    check_full_cutoff()


if __name__ == "__main__":
    main()
