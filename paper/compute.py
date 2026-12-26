#!/usr/bin/env python3
"""Hermetic exact verification for integral-box-uniqueness-refutation.

Derives all reported numerical values directly from exact prime-factorization
arithmetic and exhaustive search (no hardcoded witness literals emitted).
Verifies both 3D minimizers at V = 2^5 * 5 * 7 * 17 * 19 * 37 * 101^2, exact
multiplicity two across all 5,106 sorted triples and via the sorted-pair
divisor certificate (< 9100), small-n uniqueness checks for k in {2, 3}, the
first eligible prime q > S for the 3D prime-cube family (while the universal
proof for all primes q > S is in the manuscript and in DimThree.lean), and all
exact integer bounds and finite divisor checks underlying the sharp k >= 4
prime-padding threshold p >= 3607 in AllDims.lean.
"""

from __future__ import annotations

import math
from fractions import Fraction

from ouropen_emit import Emitter

SMALL_N_K2_MAX = 10_000
SMALL_N_K3_MAX = 50_000
# Upper end of Rotge-Tenenbaum's reported numerical uniqueness range n <= 10^8.
RT_SEARCH_LIMIT = 10**8
# Subcase 2c finite divisor cutoff M < 200 in AllDims.lean.
PENALTY_DIV_CUTOFF = 200


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def next_prime_strictly_above(n: int) -> int:
    cand = n + 1
    if cand <= 2:
        return 2
    if cand % 2 == 0:
        cand += 1
    while not is_prime(cand):
        cand += 2
    return cand


def prev_prime_at_most(n: int) -> int:
    cand = n
    while cand >= 2 and not is_prime(cand):
        cand -= 1
    assert cand >= 2
    return cand


def smallest_prime_factor(n: int) -> int:
    if n <= 1:
        return 0
    if n % 2 == 0:
        return 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return d
        d += 2
    return n


def divisors_from_prime_powers(prime_powers: list[tuple[int, int]]) -> list[int]:
    divs = [1]
    for p, e in prime_powers:
        cur = []
        pe = 1
        for _ in range(e + 1):
            for d in divs:
                cur.append(d * pe)
            pe *= p
        divs = cur
    divs.sort()
    return divs


def half_surface_3(a: int, b: int, c: int) -> int:
    return a * b + b * c + c * a


def sorted_triples(n: int, divs: list[int]) -> list[tuple[int, int, int, int]]:
    out: list[tuple[int, int, int, int]] = []
    for i, a in enumerate(divs):
        if a * a * a > n:
            break
        rem = n // a
        for b in divs[i:]:
            if b * b > rem:
                break
            if rem % b == 0:
                c = rem // b
                assert a <= b <= c and a * b * c == n
                out.append((half_surface_3(a, b, c), a, b, c))
    out.sort()
    return out


def sorted_quadruples(n: int, divs: list[int]):
    """Yield every sorted divisor 4-tuple a <= b <= c <= d with abcd = n."""
    for i, a in enumerate(divs):
        if a**4 > n:
            break
        if n % a:
            continue
        ra = n // a
        for j in range(i, len(divs)):
            b = divs[j]
            if b**3 > ra:
                break
            if ra % b:
                continue
            rb = ra // b
            for c in divs[j:]:
                if c * c > rb:
                    break
                if rb % c == 0:
                    yield a, b, c, rb // c


def half_surface_4(a: int, b: int, c: int, d: int) -> int:
    return a * b * c + a * b * d + a * c * d + b * c * d


def padic_val(n: int, p: int) -> int:
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def main() -> None:
    em = Emitter()
    em.emit(
        "small_n_k2_max",
        SMALL_N_K2_MAX,
        note="input_param:max_order_for_exhaustive_k2_uniqueness_check",
    )
    em.emit(
        "small_n_k3_max",
        SMALL_N_K3_MAX,
        note="input_param:max_order_for_exhaustive_k3_uniqueness_check",
    )

    prime_powers = [(2, 5), (5, 1), (7, 1), (17, 1), (19, 1), (37, 1), (101, 2)]
    box_v = 1
    omega_v = 0
    for p, e in prime_powers:
        assert is_prime(p), f"Expected prime {p}"
        box_v *= p ** e
        omega_v += e

    # Exhaustive divisor and sorted-triple enumeration directly discovering the minimizers
    divs = divisors_from_prime_powers(prime_powers)
    tau_v = len(divs)
    assert tau_v == 576 and omega_v == 12

    triples = sorted_triples(box_v, divs)

    # Discover both global minimizers from the sorted spectrum
    box_s, d1_0, d1_1, d1_2 = triples[0]
    box_s_2, d2_0, d2_1, d2_2 = triples[1]
    assert box_s == box_s_2
    assert (d1_0, d1_1, d1_2) == (3838, 5656, 6290)
    assert (d2_0, d2_1, d2_2) == (4040, 4921, 6868)
    assert triples[2][0] > box_s

    em.emit("box_v", box_v)
    em.emit("box_s", box_s)
    em.emit("box_full_surface", 2 * box_s)
    em.emit("d1_0", d1_0)
    em.emit("d1_1", d1_1)
    em.emit("d1_2", d1_2)
    em.emit("d2_0", d2_0)
    em.emit("d2_1", d2_1)
    em.emit("d2_2", d2_2)
    em.emit("tau_v", tau_v)
    em.emit("omega_v", omega_v)
    em.emit("total_sorted_triples", len(triples))

    # Reciprocal sum equivalence and Rotge-Tenenbaum eq. (2.1) optimality check
    for box in ((d1_0, d1_1, d1_2), (d2_0, d2_1, d2_2)):
        assert sum(Fraction(1, x) for x in box) == Fraction(box_s, box_v)
        for j in range(3):
            for h in range(j + 1, 3):
                assert box[j] * smallest_prime_factor(box[h]) >= box[h]
    em.check(
        "both_witnesses_satisfy_rt_eq_2_1",
        True,
        "RT eq. (2.1), a consequence of RT Lemma 2.1: "
        "d_j * P^-(d_h) >= d_h for all j < h in both minimizers",
    )

    # Reflective sorted-pair certificate at V (C02 & C08): 100-multiple cutoff > sqrt(S)
    small_div_cutoff = ((math.isqrt(box_s) // 100) + 1) * 100
    assert small_div_cutoff == 9100
    small_div_cutoff_sq = small_div_cutoff * small_div_cutoff
    small_divs = [d for d in divs if d < small_div_cutoff]
    em.emit("small_div_cutoff", small_div_cutoff)
    em.emit("small_div_cutoff_sq", small_div_cutoff_sq)
    em.emit("small_divs_count", len(small_divs))
    em.emit("small_divs_max", small_divs[-1])
    em.check(
        "cutoff_sq_exceeds_s",
        small_div_cutoff_sq > box_s,
        "9100^2 = 82810000 > 81424988",
    )

    sorted_pair_v_total = len(small_divs) * (len(small_divs) + 1) // 2
    sorted_pair_v_valid = 0
    exact_hits_v: list[tuple[int, int, int]] = []
    for i, a in enumerate(small_divs):
        for b in small_divs[i:]:
            if box_v % (a * b) == 0:
                c = box_v // (a * b)
                if c >= b:
                    sorted_pair_v_valid += 1
                    h = a * b + (a + b) * c
                    assert h >= box_s
                    if h == box_s:
                        exact_hits_v.append((a, b, c))
    assert exact_hits_v == [(d1_0, d1_1, d1_2), (d2_0, d2_1, d2_2)]
    em.emit("sorted_pair_v_total", sorted_pair_v_total)
    em.emit("sorted_pair_v_valid", sorted_pair_v_valid)
    em.check(
        "dim3_exact_two_minimizers_sorted_pairs",
        exact_hits_v == [(d1_0, d1_1, d1_2), (d2_0, d2_1, d2_2)],
        "Sorted-pair certificate over 141 divisors < 9100 isolates D1 and D2 exactly",
    )

    # Top runner-ups at volume V
    runner_up_s, r3_a, r3_b, r3_c = triples[2]
    r4_s, r4_a, r4_b, r4_c = triples[3]
    r5_s, r5_a, r5_b, r5_c = triples[4]
    em.emit("runner_up_s", runner_up_s)
    em.emit("runner_up_gap", runner_up_s - box_s)
    em.emit("r3_a", r3_a)
    em.emit("r3_b", r3_b)
    em.emit("r3_c", r3_c)
    em.emit("r4_s", r4_s)
    em.emit("r4_gap", r4_s - box_s)
    em.emit("r4_a", r4_a)
    em.emit("r4_b", r4_b)
    em.emit("r4_c", r4_c)
    em.emit("r5_s", r5_s)
    em.emit("r5_gap", r5_s - box_s)
    em.emit("r5_a", r5_a)
    em.emit("r5_b", r5_b)
    em.emit("r5_c", r5_c)

    # Continuous AM-GM cube benchmark & comparison against 10^8
    v_cbrt = box_v ** (1.0 / 3.0)
    cube_half_s = 3.0 * (box_v ** (2.0 / 3.0))
    # Outward (downward) two-decimal rounding certified in exact integer arithmetic:
    # (cube_half_s_cents / 100)^3 < 27 * box_v^2 < ((cube_half_s_cents + 1) / 100)^3.
    target_scaled_cube = 27 * (box_v ** 2) * (100 ** 3)
    cube_half_s_cents = int(math.floor(cube_half_s * 100.0))
    while (cube_half_s_cents + 1) ** 3 <= target_scaled_cube:
        cube_half_s_cents += 1
    while cube_half_s_cents ** 3 > target_scaled_cube:
        cube_half_s_cents -= 1
    assert cube_half_s_cents ** 3 < target_scaled_cube < (cube_half_s_cents + 1) ** 3
    cube_half_s_floor = cube_half_s_cents / 100.0
    excess_pct = 100.0 * (box_s - cube_half_s) / cube_half_s
    v_over_1e8 = box_v / float(RT_SEARCH_LIMIT)
    em.emit("v_cbrt", v_cbrt, fmt=",.2f")
    em.emit("cube_half_s", cube_half_s_floor, fmt=",.2f")
    em.emit("excess_over_cube_pct", excess_pct, fmt=".2f")
    em.emit("v_over_1e8", v_over_1e8, fmt=",.2f")

    # Smallest prime eligible for the 3D prime-cube family (q > S)
    q_min = next_prime_strictly_above(box_s)
    assert is_prime(q_min) and q_min > box_s
    em.emit("q_min_3d", q_min)

    # Sharp prime-padding cutoff for all k >= 4 (C09): V / 2 minimum and exact threshold
    half_v = box_v // 2
    assert 2 * half_v == box_v
    divs_half = [d for d in divs if half_v % d == 0]
    triples_half = sorted_triples(half_v, divs_half)
    half_v_min_s, comp_a, comp_b, comp_c = triples_half[0]
    assert (comp_a, comp_b, comp_c) == (3838, 4040, 4403)
    assert half_v_min_s == 50_192_354
    twice_half_v_min_s = 2 * half_v_min_s

    # Reflective sorted-pair certificate for V / 2: smallest integer > sqrt(50192354)
    half_div_cutoff = math.isqrt(half_v_min_s) + 1
    assert half_div_cutoff == 7085
    half_div_cutoff_sq = half_div_cutoff * half_div_cutoff
    small_divs_half = [d for d in divs_half if d < half_div_cutoff]
    assert len(small_divs_half) == 121
    sorted_pair_half_valid = 0
    for i, a in enumerate(small_divs_half):
        for b in small_divs_half[i:]:
            if half_v % (a * b) == 0:
                c = half_v // (a * b)
                if c >= b:
                    sorted_pair_half_valid += 1
                    assert a * b + (a + b) * c >= half_v_min_s

    # Exact linear crossover: (2 * half_v_min_s - S) * p < V / 2  <=>  p <= 3600
    gap_half_v = twice_half_v_min_s - box_s
    p_fail_cutoff = half_v // gap_half_v
    assert p_fail_cutoff == 3600
    assert twice_half_v_min_s * p_fail_cutoff + half_v < box_s * p_fail_cutoff + box_v
    p_fail_max = prev_prime_at_most(p_fail_cutoff)
    p_sharp_cutoff = next_prime_strictly_above(p_fail_cutoff)
    assert p_fail_max == 3593 and p_sharp_cutoff == 3607
    assert all(not is_prime(m) for m in range(p_fail_cutoff + 1, p_sharp_cutoff))
    assert box_s * p_sharp_cutoff + box_v < twice_half_v_min_s * p_sharp_cutoff + half_v

    em.emit("half_v", half_v)
    em.emit("comp_a", comp_a)
    em.emit("comp_b", comp_b)
    em.emit("comp_c", comp_c)
    em.emit("half_v_min_s", half_v_min_s)
    em.emit("twice_half_v_min_s", twice_half_v_min_s)
    em.emit("half_div_cutoff", half_div_cutoff)
    em.emit("half_div_cutoff_sq", half_div_cutoff_sq)
    em.emit("half_divs_count", len(small_divs_half))
    em.emit("half_divs_max", small_divs_half[-1])
    em.emit("sorted_pair_half_valid", sorted_pair_half_valid)
    em.emit("p_fail_cutoff", p_fail_cutoff)
    em.emit("p_fail_max", p_fail_max)
    em.emit("p_sharp_cutoff", p_sharp_cutoff)

    # Subcase 1b (|Z| >= 4, Z_1 = 0): 4-variable AM-GM inequality at p = 3607
    em.check(
        "c09_subcase1b_amgm4",
        (box_s * p_sharp_cutoff + 18 * box_v) ** 4
        < 256 * (box_v ** 3) * (p_sharp_cutoff ** 4),
        "(S * 3607 + 18 V)^4 < 256 V^3 * 3607^4",
    )

    # Subcase 2c (|Z| = 3, M >= 4): additive prime-penalty bound + 3-variable AM-GM
    def pen_box_v(m: int) -> int:
        return sum(padic_val(m, q) * (box_v - box_v // q) for q, _ in prime_powers)

    divs_4_199 = [d for d in divs if 4 <= d < PENALTY_DIV_CUTOFF]
    assert len(divs_4_199) == 37
    all_37_ok = all(
        (box_s * p_sharp_cutoff + pen_box_v(m)) ** 3
        < 27 * m * (box_v ** 2) * (p_sharp_cutoff ** 3)
        for m in divs_4_199
    )
    pen_v_total = pen_box_v(box_v)
    uniform_200_ok = (
        (box_s * p_sharp_cutoff + pen_v_total) ** 3
        < 27 * PENALTY_DIV_CUTOFF * (box_v ** 2) * (p_sharp_cutoff ** 3)
    )
    assert all_37_ok and uniform_200_ok
    em.emit("divs_4_199_count", len(divs_4_199))
    em.emit("pen_box_v", pen_v_total)
    em.check(
        "c09_subcase2c_small_37",
        all_37_ok,
        "All 37 divisors of V in [4, 199] satisfy the 3-variable AM-GM penalty bound at p = 3607",
    )
    em.check(
        "c09_subcase2c_uniform_ge_200",
        uniform_200_ok,
        "(S * 3607 + pen_V(V))^3 < 27 * 200 * V^2 * 3607^3",
    )

    # Exact k = 4 brute force at the sharp boundary primes p = 3607 (pass) and p = 3593 (fail)
    def k4_minimizers(p: int) -> tuple[int, list[tuple[int, ...]], int]:
        divs_p = sorted(d * p**j for d in divs for j in range(2))
        best_h, best, count = None, [], 0
        for quad in sorted_quadruples(box_v * p, divs_p):
            count += 1
            h = half_surface_4(*quad)
            if best_h is None or h < best_h:
                best_h, best = h, [quad]
            elif h == best_h:
                best.append(quad)
        return best_h, best, count

    h_3607, best_3607, quads_3607 = k4_minimizers(p_sharp_cutoff)
    expected_3607 = sorted([
        tuple(sorted((d1_0, d1_1, d1_2, p_sharp_cutoff))),
        tuple(sorted((d2_0, d2_1, d2_2, p_sharp_cutoff))),
    ])
    assert h_3607 == box_s * p_sharp_cutoff + box_v
    assert best_3607 == expected_3607

    h_3593, best_3593, _ = k4_minimizers(p_fail_max)
    padded_h_3593 = box_s * p_fail_max + box_v
    comp_h_3593 = twice_half_v_min_s * p_fail_max + half_v
    assert comp_h_3593 < padded_h_3593
    assert h_3593 <= comp_h_3593 < padded_h_3593

    em.emit("p4_sharp_vol", box_v * p_sharp_cutoff)
    em.emit("p4_sharp_half_s", h_3607)
    em.emit("p4_sharp_quads", quads_3607)
    em.emit("p4_fail_gap", padded_h_3593 - comp_h_3593)
    em.check(
        "k4_sharp_threshold_verified",
        best_3607 == expected_3607 and comp_h_3593 < padded_h_3593,
        "k=4 exhaustive check: p=3607 has exact 2 padded minimizers; p=3593 beaten by competitor",
    )

    # Exhaustive small-n uniqueness checks for k = 2 and k = 3
    k2_ties = 0
    for n in range(1, SMALL_N_K2_MAX + 1):
        r = math.isqrt(n)
        while n % r != 0:
            r -= 1
        best = r + n // r
        ties = 0
        for d in range(1, math.isqrt(n) + 1):
            if n % d == 0 and d + n // d == best:
                ties += 1
        if ties > 1:
            k2_ties += 1
    assert k2_ties == 0
    em.emit("k2_ties_found", k2_ties)

    best_s = [0] * (SMALL_N_K3_MAX + 1)
    tie_cnt = [0] * (SMALL_N_K3_MAX + 1)
    for a in range(1, int(round(SMALL_N_K3_MAX ** (1.0 / 3.0))) + 2):
        if a * a * a > SMALL_N_K3_MAX:
            break
        max_b = math.isqrt(SMALL_N_K3_MAX // a)
        for b in range(a, max_b + 1):
            ab = a * b
            max_c = SMALL_N_K3_MAX // ab
            for c in range(b, max_c + 1):
                n = ab * c
                s = ab + (a + b) * c
                cur = best_s[n]
                if cur == 0 or s < cur:
                    best_s[n] = s
                    tie_cnt[n] = 1
                elif s == cur:
                    tie_cnt[n] += 1
    k3_ties = sum(1 for n in range(1, SMALL_N_K3_MAX + 1) if tie_cnt[n] > 1)
    assert k3_ties == 0
    em.emit("k3_ties_found", k3_ties)
    em.check(
        "small_n_k2_k3_unique",
        k2_ties == 0 and k3_ties == 0,
        "0 ties in k=2 (n<=10^4) and k=3 (n<=5*10^4)",
    )

    # Classic greedy-heuristic failure at n = 68 (OEIS A075777)
    assert best_s[68] == 72
    em.emit("n68_opt_half_s", best_s[68])
    em.check(
        "top_two_triples_tied_at_s",
        triples[0][0] == box_s and triples[1][0] == box_s and triples[2][0] > box_s,
        "Exactly 2 minimizers among all 5106 sorted triples of V",
    )

    em.save()


if __name__ == "__main__":
    main()
