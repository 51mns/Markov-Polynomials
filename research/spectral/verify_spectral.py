#!/usr/bin/env python3
"""Exact spectral-channel cutoff checks for arbitrary reduced phases.

The spectral side is computed in Q[t,t^-1][[u]] by the dominant eigenvalue
and scattering factor.  It is compared with an independent state-mask DP;
small cases are also checked by direct subset enumeration.  No third-party
packages or imported workspace code are used.
"""

from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction
from math import comb, gcd


# A t-polynomial is a sparse dict {integer exponent: rational coefficient}.
ZERO_T = {}
ONE_T = {0: Fraction(1)}
S2_T = {0: Fraction(1), 1: Fraction(2), 2: Fraction(1)}
SCATTER_T = {-1: Fraction(1), 0: Fraction(-1)}  # (1-t)/t


def clean_t(poly):
    return {degree: value for degree, value in poly.items() if value}


def add_t(left, right):
    result = dict(left)
    for degree, value in right.items():
        result[degree] = result.get(degree, Fraction(0)) + value
    return clean_t(result)


def scale_t(poly, scalar):
    scalar = Fraction(scalar)
    if not scalar:
        return {}
    return clean_t({degree: scalar * value for degree, value in poly.items()})


def multiply_t(left, right):
    if not left or not right:
        return {}
    result = defaultdict(Fraction)
    for degree_left, value_left in left.items():
        for degree_right, value_right in right.items():
            result[degree_left + degree_right] += value_left * value_right
    return clean_t(result)


def shift_t(poly, exponent):
    return {degree + exponent: value for degree, value in poly.items()}


def add_series(left, right, degree):
    return [add_t(left[j], right[j]) for j in range(degree + 1)]


def multiply_series(left, right, degree):
    result = [{} for _ in range(degree + 1)]
    for i, poly_left in enumerate(left[:degree + 1]):
        if not poly_left:
            continue
        for j, poly_right in enumerate(right[:degree + 1 - i]):
            if poly_right:
                result[i + j] = add_t(result[i + j], multiply_t(poly_left, poly_right))
    return result


def power_series(base, exponent, degree):
    result = [ONE_T] + [{} for _ in range(degree)]
    factor = list(base[:degree + 1]) + [{} for _ in range(max(0, degree + 1 - len(base)))]
    while exponent:
        if exponent & 1:
            result = multiply_series(result, factor, degree)
        exponent >>= 1
        if exponent:
            factor = multiply_series(factor, factor, degree)
    return result


def dominant_channel_mod_u(d, a, degree):
    """Compute lambda^D R^A modulo u^(degree+1), exactly in Laurent t."""
    z = [{} for _ in range(degree + 1)]
    if degree:
        z[1] = {1: Fraction(4)}
    for n in range(2, degree + 1):
        value = multiply_t(S2_T, z[n - 1])
        for i in range(1, n):
            value = add_t(value, scale_t(multiply_t(z[i], z[n - i]), -1))
        z[n] = value

    lam = [ONE_T] + z[1:]
    delta = [ONE_T] + [{} for _ in range(degree)]
    for n in range(1, degree + 1):
        delta[n] = scale_t(z[n], 2)
        if n == 1:
            delta[n] = add_t(delta[n], scale_t(S2_T, -1))

    inverse_delta = [ONE_T] + [{} for _ in range(degree)]
    for n in range(1, degree + 1):
        value = {}
        for i in range(1, n + 1):
            value = add_t(value, multiply_t(delta[i], inverse_delta[n - i]))
        inverse_delta[n] = scale_t(value, -1)

    z_times_inverse = multiply_series(z, inverse_delta, degree)
    scattering = [ONE_T] + [{} for _ in range(degree)]
    for n in range(1, degree + 1):
        scattering[n] = multiply_t(SCATTER_T, z_times_inverse[n])
    # R(0)=1; at positive u orders the expression above is (1-t)/t*z/Delta.
    principal = multiply_series(power_series(lam, d, degree),
                                 power_series(scattering, a, degree), degree)
    return principal


def mechanical_word(d, a):
    return [((j + 1) * a + d - 1) // d - (j * a + d - 1) // d
            for j in range(d)]


def scatter_gaps(d, a):
    epsilon = mechanical_word(d, a)
    positions = [j for j, bit in enumerate(epsilon) if bit]
    assert positions and positions[0] == 0 and len(positions) == a
    gaps = [positions[j + 1] - positions[j] - 1 for j in range(a - 1)]
    gaps.append(d - 1 - positions[-1])
    return positions, gaps


def spectral_cutoff(d, a):
    """First possible omitted Q-channel order, from zero scatter spacings.

    For A=1 the only Q channel pays alpha Q=O(u) and mu^(D-1), hence D.
    For A>=2, a Q gap j before another scatter pays mu^g=O(u^g) and two
    P/Q couplings, while the final Q gap pays one coupling and Qv=O(1).
    The earliest possible omitted order is therefore min(g_j+2, g_tail+1).
    """
    positions, gaps = scatter_gaps(d, a)
    if a == 1:
        return d
    cutoff = min([gap + 2 for gap in gaps[:-1]] + [gaps[-1] + 1])
    # For a reduced phase D=Aq+s with A>1, 1<=s<A.  Its scatter gaps
    # are q-1 or q; the two end corrections above always give q+1.
    assert cutoff == d // a + 1, (d, a, positions, gaps, cutoff)
    return cutoff


def state_mask_numerators(d, a):
    """Independent integer DP for all G_m using the two-state mask recurrence."""
    assert 0 < a < d and gcd(a, d) == 1
    epsilon = mechanical_word(d, a)
    # State (number selected, preceding bit, Laurent t exponent) -> multiplicity.
    states = {(0, 0, 0): 1,
              (1, 1, -epsilon[0]): 1,
              (1, 1, 1 - epsilon[0]): 1}
    for bit in epsilon[1:]:
        following = defaultdict(int)
        for (used, previous, exponent), value in states.items():
            if previous:
                following[used, 0, exponent + 1] += 2 * value
            else:
                following[used, 0, exponent] += value

            if previous:
                following[used + 1, 1, exponent - bit] += value
                following[used + 1, 1, exponent - bit + 1] += 2 * value
                following[used + 1, 1, exponent - bit + 2] += value
            else:
                following[used + 1, 1, exponent - bit] += 2 * value
        states = following

    result = [[0] * (2 * m + 1) for m in range(d + 1)]
    for (used, previous, exponent), value in states.items():
        offset = a * used // d
        for endpoint_step in range(previous + 1):
            degree = exponent + offset + endpoint_step
            assert 0 <= degree <= 2 * used, (d, a, used, degree)
            result[used][degree] += value
    return result


def subset_numerators(d, a):
    """Brute exact cut-cost oracle, independent of the transfer recurrence."""
    result = [[0] * (2 * m + 1) for m in range(d + 1)]
    epsilon = mechanical_word(d, a)
    for mask in range(1 << d):
        word = [(mask >> j) & 1 for j in range(d)]
        m = sum(word)
        transitions = height = adjacent = 0
        for cut in range(1, d):
            before, after = word[cut - 1], word[cut]
            adjacent += before * after
            if before != after:
                residue = (-cut * a) % d
                height += residue if after else d - residue
                transitions += 1
        assert height % d == a * m % d
        offset = height // d
        for step in range(2 * m - transitions + 1):
            result[m][offset + step] += 2**transitions * comb(2 * m - transitions, step)
    return result


def poly_t_to_int_tuple(poly):
    if not poly:
        return ()
    lo, hi = min(poly), max(poly)
    assert lo >= 0, ("negative final t exponent", poly)
    values = [Fraction(0)] * (hi + 1)
    for degree, coefficient in poly.items():
        values[degree] += coefficient
    assert all(value.denominator == 1 for value in values), values
    return tuple(int(value) for value in values)


def trim_int_tuple(poly):
    end = len(poly)
    while end > 1 and poly[end - 1] == 0:
        end -= 1
    return tuple(poly[:end])


def shifted_spectral_coefficient(series, d, a, m):
    return poly_t_to_int_tuple(shift_t(series[m], a * m // d))


def compare_spectral_cutoffs(max_d):
    phases = occupancies = exact_below_cutoff = 0
    first_failure = first_interior_failure = None
    cutoff_boundaries = []
    mismatch_at_cutoff = interior_mismatch_at_cutoff = mismatch_after_cutoff = 0
    equality_outside_cutoff = 0
    first_cell_corrections = 0
    for d in range(2, max_d + 1):
        for a in range(1, d):
            if gcd(a, d) != 1:
                continue
            phases += 1
            cutoff = spectral_cutoff(d, a)
            masks = state_mask_numerators(d, a)
            spectral = dominant_channel_mod_u(d, a, d)
            for m in range(d + 1):
                expected = trim_int_tuple(masks[m])
                got = shifted_spectral_coefficient(spectral, d, a, m)
                assert (m < cutoff) == (a * m < d), (d, a, m, cutoff)
                if m < cutoff:
                    assert got == expected, ("spectral cutoff failed", d, a, m, cutoff,
                                             got, expected)
                    exact_below_cutoff += 1
                else:
                    occupancies += 1
                    assert got != expected, ("unexpected equality outside exact range",
                                             d, a, m, cutoff, got)
                if a * m >= d:
                    assert got != expected, ("unexpected equality for Am>=D",
                                             d, a, m, got)
                if got == expected and a * m >= d:
                    equality_outside_cutoff += 1
                if got != expected:
                    if first_failure is None:
                        first_failure = (d, a, cutoff, m, got, expected)
                    if 1 <= m < d and first_interior_failure is None:
                        first_interior_failure = (d, a, cutoff, m, got, expected)
                    if m == cutoff:
                        mismatch_at_cutoff += 1
                        if m < d:
                            interior_mismatch_at_cutoff += 1
                    elif m > cutoff:
                        mismatch_after_cutoff += 1
                if a > 1 and m == cutoff:
                    quotient, residue = divmod(d, a)
                    assert cutoff == quotient + 1 and residue > 0
                    # At the first missed cell, G_m=t*B_m+4(A-s)(1-t)^(2m).
                    predicted = shift_t(spectral[m], 1)
                    correction = {
                        j: Fraction(4 * (a - residue) * (-1) ** j * comb(2 * m, j))
                        for j in range(2 * m + 1)
                    }
                    predicted = add_t(predicted, correction)
                    expected_poly = {j: Fraction(value) for j, value in enumerate(masks[m]) if value}
                    assert clean_t(predicted) == expected_poly, (
                        "first-cell correction", d, a, m, predicted, expected)
                    first_cell_corrections += 1
            if (d in (2, 3, 5, 7, 11) and
                    (a == 1 or a == d - 1 or a == 2
                     or a == (d - 1) // 2 or a == (d + 1) // 2)):
                boundary_m = (0, 1, max(0, cutoff - 1), cutoff, d - 1, d)
                boundary_checks = []
                for m in dict.fromkeys(boundary_m):
                    if 0 <= m <= d:
                        expected = trim_int_tuple(masks[m])
                        got = shifted_spectral_coefficient(spectral, d, a, m)
                        boundary_checks.append((m, got == expected))
                cutoff_boundaries.append((d, a, cutoff, boundary_checks))

    print(f"Spectral channel vs state-mask recurrence: {phases} reduced phases through "
          f"D={max_d}; exact in {exact_below_cutoff} coefficients below the scatter cutoff.")
    print(f"First exact-polynomial mismatch: {first_failure}")
    print(f"First mismatch with 1<=m<D: {first_interior_failure}")
    print(f"Beyond-cutoff mismatches at m=cutoff: {mismatch_at_cutoff} "
          f"({interior_mismatch_at_cutoff} interior); "
          f"at m>cutoff: {mismatch_after_cutoff}.")
    print(f"Exact-range equivalence Am<D iff m<cutoff held; equalities for Am>=D: "
          f"{equality_outside_cutoff}; first-cell correction checks: {first_cell_corrections}.")
    print("Boundary samples (D,A,cutoff; m/equality):")
    for sample in cutoff_boundaries:
        print(f"  {sample}")
    print("Scatter spacing examples (D,A,positions,zero-gaps,cutoff):")
    for d, a in ((11, 1), (11, 2), (11, 5), (11, 10)):
        positions, gaps = scatter_gaps(d, a)
        print(f"  ({d},{a},{positions},{gaps},{spectral_cutoff(d, a)})")


def check_mask_oracle(max_d):
    phases = occupancies = 0
    for d in range(2, max_d + 1):
        for a in range(1, d):
            if gcd(a, d) != 1:
                continue
            transfer = state_mask_numerators(d, a)
            oracle = subset_numerators(d, a)
            for m in range(d + 1):
                assert transfer[m] == oracle[m], (d, a, m, transfer[m], oracle[m])
                occupancies += 1
            for m in range(d + 1):
                assert sum(transfer[m]) == 4**m * comb(d, m)
            phases += 1
    print(f"Independent cut-cost subset oracle: {phases} phases and {occupancies} "
          f"occupancies matched; G_m(1)=4^m*C(D,m) at every tested boundary.")


def coefficient_log_concavity_search(max_d):
    phases = occupancies = 0
    first_lc_failure = first_newton_failure = None
    for d in range(2, max_d + 1):
        for a in range(1, d):
            if gcd(a, d) != 1:
                continue
            phases += 1
            rows = state_mask_numerators(d, a)
            for m in range(1, d):
                occupancies += 1
                row = rows[m]
                degree = 2 * m
                while degree and row[degree] == 0:
                    degree -= 1
                for j in range(1, degree):
                    ordinary_slack = row[j] ** 2 - row[j - 1] * row[j + 1]
                    if ordinary_slack < 0 and first_lc_failure is None:
                        first_lc_failure = (d, a, m, j, ordinary_slack, tuple(row[:degree + 1]))
                    if degree > 1:
                        # Newton's necessary inequality for a real-rooted polynomial,
                        # normalized by its actual degree.
                        lhs = row[j] ** 2 * j * (degree - j)
                        rhs = (row[j - 1] * row[j + 1]
                               * (j + 1) * (degree - j + 1))
                        if lhs < rhs and first_newton_failure is None:
                            first_newton_failure = (
                                d, a, m, j, degree, lhs, rhs, tuple(row[:degree + 1]))
    print(f"Coefficient-property search: {phases} phases, {occupancies} occupancies "
          f"through D={max_d}.")
    print(f"  first ordinary coefficient-LC failure: {first_lc_failure or 'none'}")
    print(f"  first stronger Newton/real-rootedness-necessary failure: "
          f"{first_newton_failure or 'none'}")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--max-d", type=int, default=14,
                        help="largest denominator for exact spectral cutoff sweep (cap 24)")
    parser.add_argument("--mask-max-d", type=int, default=9,
                        help="largest denominator for exhaustive subset oracle (cap 14)")
    parser.add_argument("--lc-max-d", type=int, default=32,
                        help="largest denominator for coefficient LC search (cap 40)")
    args = parser.parse_args()
    if not 2 <= args.max_d <= 24:
        parser.error("--max-d must be between 2 and 24")
    if not 2 <= args.mask_max_d <= 14:
        parser.error("--mask-max-d must be between 2 and 14")
    if not 2 <= args.lc_max_d <= 40:
        parser.error("--lc-max-d must be between 2 and 40")

    compare_spectral_cutoffs(args.max_d)
    check_mask_oracle(args.mask_max_d)
    coefficient_log_concavity_search(args.lc_max_d)


if __name__ == "__main__":
    main()
