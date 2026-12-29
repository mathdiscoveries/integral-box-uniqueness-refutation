/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IntegralBoxUniqueness.DimThree
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Tactic.Linarith

/-!
# All-Dimensions Infinite Counterexample Family (`IntegralBoxUniqueness.AllDims`)

Proves `nonunique_all_dims_infinitely_many`: for EVERY dimension `k ≥ 3` and every threshold `N`,
there exists a volume `n ≥ max(1, N)` with two distinct minimum-surface sorted integral boxes.

- For `k = 3`: uses the prime-cube family `boxV * q^3` for arbitrarily large primes `q > boxS`
  from `IntegralBoxUniqueness.DimThree`.
- For `k ≥ 4`: uses `n = boxV * p^(k - 3)` for arbitrarily large primes `p > max(6868, 8000 * k)`
  with explicit minimizers `(3838, 5656, 6290, p, ..., p)` and `(4040, 4921, 6868, p, ..., p)`,
  proved via pure-integer factorization counting and the algebraic 3-variable AM-GM identity
  `2 * ((x + y + z)^3 - 27 * x * y * z) = (x + y + z) * ((x-y)^2 + (y-z)^2 + (z-x)^2) + ...`.
-/

@[expose] public section

namespace IntegralBoxUniqueness

private lemma amgm_three_nat (x y z : ℕ) : 27 * (x * y * z) ≤ (x + y + z) ^ 3 := by
  have hx : (0 : ℤ) ≤ x := Int.natCast_nonneg x
  have hy : (0 : ℤ) ≤ y := Int.natCast_nonneg y
  have hz : (0 : ℤ) ≤ z := Int.natCast_nonneg z
  have hid :
      2 * (((x : ℤ) + y + z) ^ 3 - 27 * (x * y * z)) =
        ((x : ℤ) + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) +
          6 * (x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2) := by
    ring
  have hnn : (0 : ℤ) ≤ 2 * (((x : ℤ) + y + z) ^ 3 - 27 * (x * y * z)) := by
    rw [hid]
    have h1 : (0 : ℤ) ≤ (x - y) ^ 2 := sq_nonneg _
    have h2 : (0 : ℤ) ≤ (y - z) ^ 2 := sq_nonneg _
    have h3 : (0 : ℤ) ≤ (z - x) ^ 2 := sq_nonneg _
    nlinarith
  have hint : (27 : ℤ) * (x * y * z) ≤ ((x : ℤ) + y + z) ^ 3 := by linarith
  exact_mod_cast hint

private lemma not_dvd_boxV_of_prime_gt {p : ℕ} (hp : p.Prime) (hgt : 101 < p) :
    ¬ p ∣ boxV := by
  intro hdvd
  have hfac : boxV = 2 ^ 5 * 5 * 7 * 17 * 19 * 37 * 101 ^ 2 := by decide
  rw [hfac] at hdvd
  have hle : p ≤ 101 := by
    have hmul : ∀ {x y : ℕ}, p ∣ x * y → p ∣ x ∨ p ∣ y := hp.dvd_mul.mp
    have hpow : ∀ {x k : ℕ}, p ∣ x ^ k → p ∣ x := fun h => hp.dvd_of_dvd_pow h
    rcases hmul hdvd with h1 | h101
    · rcases hmul h1 with h2 | h37
      · rcases hmul h2 with h3 | h19
        · rcases hmul h3 with h4 | h17
          · rcases hmul h4 with h5 | h7
            · rcases hmul h5 with h2p | h5p
              · have := Nat.le_of_dvd (by decide) (hpow h2p); omega
              · have := Nat.le_of_dvd (by decide) h5p; omega
            · have := Nat.le_of_dvd (by decide) h7; omega
          · have := Nat.le_of_dvd (by decide) h17; omega
        · have := Nat.le_of_dvd (by decide) h19; omega
      · have := Nat.le_of_dvd (by decide) h37; omega
    · have := Nat.le_of_dvd (by decide) (hpow h101); omega
  omega

/-- Construct the padded `k`-tuple `(a, b, c, p, ..., p)` in `SideTuple (boxV * p^(k-3)) k`. -/
private def padTuple {k p : ℕ} (hk : 4 ≤ k) (hp : 1 ≤ p)
    (a b c : ℕ) (ha : a ≤ boxV) (hb : b ≤ boxV) (hc : c ≤ boxV) :
    SideTuple (boxV * p ^ (k - 3)) k := fun i =>
  have hpow : 1 ≤ p ^ (k - 3) := one_le_pow₀ hp
  have hp_le : p ≤ boxV * p ^ (k - 3) := by
    have h1 : p ^ 1 ≤ p ^ (k - 3) := Nat.pow_le_pow_right hp (by omega)
    have h2 : 1 ≤ boxV := by decide
    nlinarith [pow_one p]
  if i.1 = 0 then ⟨a, by nlinarith⟩
  else if i.1 = 1 then ⟨b, by nlinarith⟩
  else if i.1 = 2 then ⟨c, by nlinarith⟩
  else ⟨p, by omega⟩

private lemma padTuple_val_0 {k p a b c : ℕ} (hk : 4 ≤ k) (hp : 1 ≤ p)
    (ha : a ≤ boxV) (hb : b ≤ boxV) (hc : c ≤ boxV) :
    (padTuple hk hp a b c ha hb hc ⟨0, by omega⟩ : ℕ) = a := by
  simp [padTuple]

private lemma padTuple_admissible {k p a b c : ℕ} (hk : 4 ≤ k) (hp : 1 ≤ p)
    (ha0 : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hcp : c ≤ p)
    (hv : a * b * c = boxV)
    (ha : a ≤ boxV) (hb : b ≤ boxV) (hc : c ≤ boxV) :
    IsAdmissible (padTuple hk hp a b c ha hb hc) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    show 0 < (padTuple hk hp a b c ha hb hc i : ℕ)
    unfold padTuple
    by_cases h0 : i.1 = 0
    · simp [h0]; omega
    · by_cases h1 : i.1 = 1
      · simp [h1]; omega
      · by_cases h2 : i.1 = 2
        · simp [h2]; omega
        · simp [h0, h1, h2]; omega
  · intro i j hij
    have hij' : i.1 ≤ j.1 := hij
    show (padTuple hk hp a b c ha hb hc i : ℕ) ≤ (padTuple hk hp a b c ha hb hc j : ℕ)
    unfold padTuple
    by_cases hi0 : i.1 = 0 <;> by_cases hi1 : i.1 = 1 <;> by_cases hi2 : i.1 = 2 <;>
      by_cases hj0 : j.1 = 0 <;> by_cases hj1 : j.1 = 1 <;> by_cases hj2 : j.1 = 2 <;>
      simp [hi0, hi1, hi2, hj0, hj1, hj2] <;> omega
  · let t : Finset (Fin k) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
    have ht_prod : ∏ i ∈ t, (padTuple hk hp a b c ha hb hc i : ℕ) = boxV := by
      have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      have h02 : (⟨0, by omega⟩ : Fin k) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
      have h12 : (⟨1, by omega⟩ : Fin k) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
      simp [t, Finset.prod_insert, h01, h02, h12, padTuple, ← Nat.mul_assoc, hv]
    have ht_card : t.card = 3 := by
      have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      have h02 : (⟨0, by omega⟩ : Fin k) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
      have h12 : (⟨1, by omega⟩ : Fin k) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
      simp [t, h01, h02, h12]
    have hc_prod : ∏ i ∈ Finset.univ \ t, (padTuple hk hp a b c ha hb hc i : ℕ) = p ^ (k - 3) := by
      have hconst : ∀ i ∈ Finset.univ \ t, (padTuple hk hp a b c ha hb hc i : ℕ) = p := by
        intro i hi
        have hnot : i ∉ t := (Finset.mem_sdiff.1 hi).2
        have h0 : i.1 ≠ 0 := fun h => hnot (by simp [t, Fin.ext_iff, h])
        have h1 : i.1 ≠ 1 := fun h => hnot (by simp [t, Fin.ext_iff, h])
        have h2 : i.1 ≠ 2 := fun h => hnot (by simp [t, Fin.ext_iff, h])
        simp [padTuple, h0, h1, h2]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const]
      have hcard : (Finset.univ \ t).card = k - 3 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, ht_card]
      rw [hcard]
    have hsplit := (Finset.prod_sdiff (f := fun i => (padTuple hk hp a b c ha hb hc i : ℕ))
      (Finset.subset_univ t)).symm
    rw [hsplit, hc_prod, ht_prod, Nat.mul_comm]

private lemma padTuple_halfSurface {k p a b c : ℕ} (hk : 4 ≤ k) (hp : 1 ≤ p)
    (ha0 : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hcp : c ≤ p)
    (hv : a * b * c = boxV)
    (hS : a * b + (a + b) * c = boxS)
    (ha : a ≤ boxV) (hb : b ≤ boxV) (hc : c ≤ boxV) :
    halfSurfaceArea (padTuple hk hp a b c ha hb hc) =
      boxS * p ^ (k - 3) + (k - 3) * boxV * p ^ (k - 4) := by
  let d := padTuple hk hp a b c ha hb hc
  have hadm := padTuple_admissible hk hp ha0 hab hbc hcp hv ha hb hc
  have hvol : ∏ j : Fin k, (d j : ℕ) = boxV * p ^ (k - 3) := hadm.2.2
  have hterm : ∀ i : Fin k,
      ∏ j ∈ Finset.univ.erase i, (d j : ℕ) = (boxV * p ^ (k - 3)) / (d i : ℕ) := by
    intro i
    have hpos : 0 < (d i : ℕ) := hadm.1 i
    have hmul : (d i : ℕ) * ∏ j ∈ Finset.univ.erase i, (d j : ℕ) = boxV * p ^ (k - 3) := by
      rw [Finset.mul_prod_erase Finset.univ (fun j => (d j : ℕ)) (Finset.mem_univ i), hvol]
    exact (Nat.mul_div_cancel_left _ hpos).symm.trans (congrArg (· / (d i : ℕ)) hmul)
  unfold halfSurfaceArea
  change ∑ i : Fin k, ∏ j ∈ Finset.univ.erase i, (d j : ℕ) = _
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  let t : Finset (Fin k) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
  rw [← Finset.sum_sdiff (Finset.subset_univ t), Nat.add_comm]
  have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have h02 : (⟨0, by omega⟩ : Fin k) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  have h12 : (⟨1, by omega⟩ : Fin k) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  have ht_sum : ∑ i ∈ t, (boxV * p ^ (k - 3)) / (d i : ℕ) = boxS * p ^ (k - 3) := by
    simp only [t, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h01, h02, h12,
      or_self, not_false_eq_true, Finset.sum_singleton]
    have hd0 : (d ⟨0, by omega⟩ : ℕ) = a := by simp [d, padTuple]
    have hd1 : (d ⟨1, by omega⟩ : ℕ) = b := by simp [d, padTuple]
    have hd2 : (d ⟨2, by omega⟩ : ℕ) = c := by simp [d, padTuple]
    rw [hd0, hd1, hd2, ← hv]
    have hdivA : a * b * c * p ^ (k - 3) / a = b * c * p ^ (k - 3) := by
      have : a * b * c * p ^ (k - 3) = a * (b * c * p ^ (k - 3)) := by ring
      rw [this, Nat.mul_div_cancel_left _ ha0]
    have hdivB : a * b * c * p ^ (k - 3) / b = a * c * p ^ (k - 3) := by
      have : a * b * c * p ^ (k - 3) = b * (a * c * p ^ (k - 3)) := by ring
      rw [this, Nat.mul_div_cancel_left _ (lt_of_lt_of_le ha0 hab)]
    have hdivC : a * b * c * p ^ (k - 3) / c = a * b * p ^ (k - 3) := by
      have : a * b * c * p ^ (k - 3) = c * (a * b * p ^ (k - 3)) := by ring
      rw [this, Nat.mul_div_cancel_left _ (lt_of_lt_of_le ha0 (hab.trans hbc))]
    rw [hdivA, hdivB, hdivC, ← hS]
    ring
  have hc_sum : ∑ i ∈ Finset.univ \ t, (boxV * p ^ (k - 3)) / (d i : ℕ) =
      (k - 3) * boxV * p ^ (k - 4) := by
    have hconst : ∀ i ∈ Finset.univ \ t, (boxV * p ^ (k - 3)) / (d i : ℕ) = boxV * p ^ (k - 4) := by
      intro i hi
      have hnot : i ∉ t := (Finset.mem_sdiff.1 hi).2
      have h0 : i.1 ≠ 0 := fun h => hnot (by simp [t, Fin.ext_iff, h])
      have h1 : i.1 ≠ 1 := fun h => hnot (by simp [t, Fin.ext_iff, h])
      have h2 : i.1 ≠ 2 := fun h => hnot (by simp [t, Fin.ext_iff, h])
      have hdi : (d i : ℕ) = p := by simp [d, padTuple, h0, h1, h2]
      rw [hdi]
      have hpow : p ^ (k - 3) = p * p ^ (k - 4) := by
        rw [show k - 3 = (k - 4) + 1 by omega, pow_succ']
      rw [hpow, show boxV * (p * p ^ (k - 4)) = p * (boxV * p ^ (k - 4)) by ring,
        Nat.mul_div_cancel_left _ hp]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    have ht_card : t.card = 3 := by simp [t, h01, h02, h12]
    have hcard : (Finset.univ \ t).card = k - 3 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, ht_card]
    rw [hcard]; ring
  rw [ht_sum, hc_sum]

/-- Lower bound for any admissible box of volume `boxV * p^(k - 3)` in dimension `k ≥ 4` when
`p` is prime with `p > 6868` and `p ≥ 8000 * k`. -/
private theorem pad_surface_lower_bound {k p : ℕ} (hk : 4 ≤ k) (hp : p.Prime)
    (hp6868 : 6868 < p) (hp8000 : 8000 * k ≤ p)
    (e : SideTuple (boxV * p ^ (k - 3)) k) (he : IsAdmissible e) :
    boxS * p ^ (k - 3) + (k - 3) * boxV * p ^ (k - 4) ≤ halfSurfaceArea e := by
  have hppos : 0 < p := hp.pos
  have h101 : 101 < p := by omega
  have hnotdvd : ¬ p ∣ boxV := not_dvd_boxV_of_prime_gt hp h101
  have hvol : ∏ i : Fin k, (e i : ℕ) = boxV * p ^ (k - 3) := he.2.2
  -- Split each edge into p^(r i) * u i where p ∤ u i.
  let r : Fin k → ℕ := fun i => (e i : ℕ).factorization p
  let u : Fin k → ℕ := fun i => (e i : ℕ) / p ^ r i
  have he_eq : ∀ i : Fin k, (e i : ℕ) = u i * p ^ r i := fun i =>
    (Nat.div_mul_cancel (Nat.ordProj_dvd (e i : ℕ) p)).symm
  have hu_pos : ∀ i : Fin k, 0 < u i := fun i =>
    Nat.pos_of_mul_pos_right (he_eq i ▸ he.1 i)
  have hsum_r : ∑ i : Fin k, r i = k - 3 := by
    have hne : ∀ i ∈ (Finset.univ : Finset (Fin k)), (e i : ℕ) ≠ 0 := fun i _ => Nat.ne_of_gt (he.1 i)
    have hfac_prod := Nat.factorization_prod hne
    have hval := congrArg (fun f : ℕ →₀ ℕ => f p) hfac_prod
    rw [hvol, Finsupp.finsetSum_apply,
      Nat.factorization_mul (by decide : boxV ≠ 0) (pow_ne_zero (k - 3) hp.ne_zero),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnotdvd, zero_add,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one] at hval
    exact hval.symm
  have hprod_u : ∏ i : Fin k, u i = boxV := by
    have h1 : (∏ i : Fin k, u i) * p ^ (k - 3) = boxV * p ^ (k - 3) := by
      calc
        (∏ i : Fin k, u i) * p ^ (k - 3)
            = (∏ i : Fin k, u i) * ∏ i : Fin k, p ^ r i := by
              rw [Finset.prod_pow_eq_pow_sum, hsum_r]
        _ = ∏ i : Fin k, (u i * p ^ r i) := (Finset.prod_mul_distrib).symm
        _ = ∏ i : Fin k, (e i : ℕ) := Finset.prod_congr rfl (fun i _ => (he_eq i).symm)
        _ = boxV * p ^ (k - 3) := hvol
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hppos (k - 3)) h1
  let Z : Finset (Fin k) := Finset.univ.filter (fun i => r i = 0)
  have hZc_le : (Finset.univ \ Z).card ≤ k - 3 := by
    have hle : ∀ i ∈ Finset.univ \ Z, 1 ≤ r i := by
      intro i hi
      have : r i ≠ 0 := by
        simpa [Z] using (Finset.mem_sdiff.1 hi).2
      omega
    calc
      (Finset.univ \ Z).card = ∑ _i ∈ Finset.univ \ Z, 1 := by simp
      _ ≤ ∑ i ∈ Finset.univ \ Z, r i := Finset.sum_le_sum hle
      _ ≤ ∑ i : Fin k, r i := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = k - 3 := hsum_r
  have hZ_ge : 3 ≤ Z.card := by
    have htot := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Z)
    rw [Finset.card_univ, Fintype.card_fin] at htot
    omega
  have hpow_step : p ^ (k - 3) = p * p ^ (k - 4) := by
    rw [show k - 3 = (k - 4) + 1 by omega, pow_succ']
  have hpow4_pos : 0 < p ^ (k - 4) := pow_pos hppos (k - 4)
  -- Case 1: Z.card ≥ 4. Some i0 ∈ Z has e i0 = u i0 ≤ 607, so a single facet is at least the target.
  by_cases hZ4 : 4 ≤ Z.card
  · have hZne : Z.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨i0, hi0Z, hi0min⟩ := Finset.exists_min_image Z u hZne
    have hm_le_607 : u i0 ≤ 607 := by
      by_contra! hgt
      have hprodZ_le : ∏ i ∈ Z, u i ≤ boxV := by
        rw [← hprod_u]
        exact Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ Z) (fun i _ _ => hu_pos i)
      have hpow_le : 608 ^ Z.card ≤ ∏ i ∈ Z, u i := by
        calc
          608 ^ Z.card = ∏ _i ∈ Z, 608 := by rw [Finset.prod_const]
          _ ≤ ∏ i ∈ Z, u i := Finset.prod_le_prod
            (fun i hi => le_trans (by omega) (hi0min i hi))
      have h608 : 608 ^ 4 ≤ 608 ^ Z.card := Nat.pow_le_pow_right (by decide) hZ4
      have hboom : boxV < 608 ^ 4 := by decide
      omega
    have hr0 : r i0 = 0 := (Finset.mem_filter.1 hi0Z).2
    have hei0 : (e i0 : ℕ) = u i0 := by simpa [hr0] using he_eq i0
    have hfacet_mul : (e i0 : ℕ) * (∏ j ∈ Finset.univ.erase i0, (e j : ℕ)) = boxV * p ^ (k - 3) := by
      rw [Finset.mul_prod_erase Finset.univ (fun j => (e j : ℕ)) (Finset.mem_univ i0), hvol]
    have hfacet_le : ∏ j ∈ Finset.univ.erase i0, (e j : ℕ) ≤ halfSurfaceArea e := by
      unfold halfSurfaceArea
      exact Finset.single_le_sum (f := fun i => ∏ j ∈ Finset.univ.erase i, (e j : ℕ))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
    have hkey : 607 * (boxS * p + (k - 3) * boxV) ≤ boxV * p := by
      have hV : boxV = 136541609120 := rfl
      have hS : boxS = 81424988 := rfl
      have hk3 : k - 3 ≤ k := Nat.sub_le k 3
      rw [hV, hS]
      nlinarith
    have hkey_pow :
        607 * (boxS * p ^ (k - 3) + (k - 3) * boxV * p ^ (k - 4)) ≤ boxV * p ^ (k - 3) := by
      calc
        607 * (boxS * p ^ (k - 3) + (k - 3) * boxV * p ^ (k - 4))
            = 607 * (boxS * p + (k - 3) * boxV) * p ^ (k - 4) := by rw [hpow_step]; ring
        _ ≤ (boxV * p) * p ^ (k - 4) := Nat.mul_le_mul_right _ hkey
        _ = boxV * p ^ (k - 3) := by rw [hpow_step]; ring
    have h607_le : boxV * p ^ (k - 3) ≤ 607 * (∏ j ∈ Finset.univ.erase i0, (e j : ℕ)) :=
      calc
        boxV * p ^ (k - 3)
            = (e i0 : ℕ) * (∏ j ∈ Finset.univ.erase i0, (e j : ℕ)) := hfacet_mul.symm
        _ ≤ 607 * (∏ j ∈ Finset.univ.erase i0, (e j : ℕ)) :=
          Nat.mul_le_mul_right _ (hei0 ▸ hm_le_607)
    have hgt_facet : boxS * p ^ (k - 3) + (k - 3) * boxV * p ^ (k - 4) ≤
        ∏ j ∈ Finset.univ.erase i0, (e j : ℕ) :=
      Nat.le_of_mul_le_mul_left (hkey_pow.trans h607_le) (by decide : 0 < 607)
    exact hgt_facet.trans hfacet_le
  -- Case 2: Z.card = 3, so every i ∉ Z has r i = 1 exactly.
  · have hZ3 : Z.card = 3 := by omega
    have hZc_card : (Finset.univ \ Z).card = k - 3 := by
      have htot := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Z)
      rw [Finset.card_univ, Fintype.card_fin, hZ3] at htot
      omega
    have hr_one : ∀ i ∈ Finset.univ \ Z, r i = 1 := by
      have hge1 : ∀ i ∈ Finset.univ \ Z, 1 ≤ r i := by
        intro i hi
        have : r i ≠ 0 := by simpa [Z] using (Finset.mem_sdiff.1 hi).2
        omega
      have hsum_Zc : ∑ i ∈ Finset.univ \ Z, r i = k - 3 := by
        have hzero : ∑ i ∈ Z, r i = 0 :=
          Finset.sum_eq_zero (fun i hi => (Finset.mem_filter.1 hi).2)
        have hsplit := Finset.sum_sdiff (f := r) (Finset.subset_univ Z)
        rw [hzero, add_zero] at hsplit
        exact hsplit.trans hsum_r
      intro i hi
      by_contra hne1
      have hge2 : 2 ≤ r i := by have := hge1 i hi; omega
      have hstrict : (Finset.univ \ Z).card < ∑ j ∈ Finset.univ \ Z, r j := by
        rw [show (Finset.univ \ Z).card = ∑ _j ∈ Finset.univ \ Z, 1 by simp]
        exact Finset.sum_lt_sum hge1 ⟨i, hi, by omega⟩
      omega
    -- Extract the 3 distinct elements of Z as x, y, z.
    obtain ⟨x, y, z, hxy, hxz, hyz, hZeq⟩ := Finset.card_eq_three.1 hZ3
    let ux := u x
    let uy := u y
    let uz := u z
    let M := ∏ i ∈ Finset.univ \ Z, u i
    have hMpos : 0 < M :=
      Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.2 (fun i _ => Nat.ne_of_gt (hu_pos i)))
    have hprodZ : ux * uy * uz = ∏ i ∈ Z, u i := by
      rw [hZeq]
      simp [Finset.prod_insert, hxy, hxz, hyz, Nat.mul_assoc, ux, uy, uz]
    have hprod_all : (ux * uy * uz) * M = boxV := by
      rw [hprodZ, Nat.mul_comm]
      exact (Finset.prod_sdiff (f := u) (Finset.subset_univ Z)).trans hprod_u
    -- Exact facet values for i ∈ Z:
    have hfacet_Z : ∀ i ∈ Z, ∏ j ∈ Finset.univ.erase i, (e j : ℕ) =
        (boxV / u i) * p ^ (k - 3) := by
      intro i hi
      have hri : r i = 0 := (Finset.mem_filter.1 hi).2
      have hei : (e i : ℕ) = u i := by simpa [hri] using he_eq i
      have hmul : u i * ∏ j ∈ Finset.univ.erase i, (e j : ℕ) = boxV * p ^ (k - 3) := by
        rw [← hei, Finset.mul_prod_erase Finset.univ (fun j => (e j : ℕ)) (Finset.mem_univ i), hvol]
      have hdvd : u i ∣ boxV := by
        rw [← hprod_u]
        exact Finset.dvd_prod_of_mem u (Finset.mem_univ i)
      have hmul2 : u i * ((boxV / u i) * p ^ (k - 3)) = boxV * p ^ (k - 3) := by
        rw [← Nat.mul_assoc, Nat.mul_div_cancel' hdvd]
      exact Nat.eq_of_mul_eq_mul_left (hu_pos i) (hmul.trans hmul2.symm)
    have hsumZ_eq : ∑ i ∈ Z, ∏ j ∈ Finset.univ.erase i, (e j : ℕ) =
        M * (ux * uy + uy * uz + uz * ux) * p ^ (k - 3) := by
      rw [Finset.sum_congr rfl hfacet_Z, hZeq]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hxy, hxz, hyz,
        or_self, not_false_eq_true, Finset.sum_singleton]
      have hdx : boxV / ux = uy * uz * M := by
        have : boxV = ux * (uy * uz * M) := by rw [← hprod_all]; ring
        rw [this, Nat.mul_div_cancel_left _ (hu_pos x)]
      have hdy : boxV / uy = ux * uz * M := by
        have : boxV = uy * (ux * uz * M) := by rw [← hprod_all]; ring
        rw [this, Nat.mul_div_cancel_left _ (hu_pos y)]
      have hdz : boxV / uz = ux * uy * M := by
        have : boxV = uz * (ux * uy * M) := by rw [← hprod_all]; ring
        rw [this, Nat.mul_div_cancel_left _ (hu_pos z)]
      change (boxV / ux) * p ^ (k - 3) + ((boxV / uy) * p ^ (k - 3) + (boxV / uz) * p ^ (k - 3)) = _
      rw [hdx, hdy, hdz]
      ring
    -- Split by M = 1 vs M ≥ 2.
    by_cases hM1 : M = 1
    · -- Every u i = 1 for i ∈ Zᶜ, so e i = p for every i ∈ Zᶜ, and ux*uy*uz = boxV.
      have hu_one : ∀ i ∈ Finset.univ \ Z, u i = 1 := by
        intro i hi
        have hdvd : u i ∣ M := Finset.dvd_prod_of_mem u hi
        rw [hM1] at hdvd
        exact Nat.eq_one_of_dvd_one hdvd
      have hZc_sum : ∑ i ∈ Finset.univ \ Z, ∏ j ∈ Finset.univ.erase i, (e j : ℕ) =
          (k - 3) * boxV * p ^ (k - 4) := by
        have hconst : ∀ i ∈ Finset.univ \ Z,
            ∏ j ∈ Finset.univ.erase i, (e j : ℕ) = boxV * p ^ (k - 4) := by
          intro i hi
          have hei : (e i : ℕ) = p := by
            rw [he_eq i, hu_one i hi, hr_one i hi, one_mul, pow_one]
          have hmul : p * ∏ j ∈ Finset.univ.erase i, (e j : ℕ) = boxV * p ^ (k - 3) := by
            calc
              p * ∏ j ∈ Finset.univ.erase i, (e j : ℕ)
                  = (e i : ℕ) * ∏ j ∈ Finset.univ.erase i, (e j : ℕ) := by rw [hei]
              _ = boxV * p ^ (k - 3) := by
                rw [Finset.mul_prod_erase Finset.univ (fun j => (e j : ℕ)) (Finset.mem_univ i), hvol]
          have hmul2 : p * (boxV * p ^ (k - 4)) = boxV * p ^ (k - 3) := by
            rw [hpow_step]; ring
          exact Nat.eq_of_mul_eq_mul_left hppos (hmul.trans hmul2.symm)
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hZc_card]; ring
      -- Sort ux, uy, uz to invoke triple_surface_lower_bound.
      have hprod_xyz : ux * uy * uz = boxV := by simpa [hM1] using hprod_all
      have htriple : boxS ≤ ux * uy + uy * uz + uz * ux := by
        have hperm : ∀ {a b c : ℕ}, 0 < a → 0 < b → 0 < c → a ≤ b → b ≤ c →
            a * b * c = boxV → boxS ≤ a * b + b * c + c * a := by
          intro a b c ha hb _ hab hbc hv
          have := triple_surface_lower_bound ha hb hab hbc hv
          linarith
        have hux := hu_pos x; have huy := hu_pos y; have huz := hu_pos z
        rcases le_total ux uy with h1 | h1
        · rcases le_total uy uz with h2 | h2
          · exact hperm hux huy huz h1 h2 hprod_xyz
          · rcases le_total ux uz with h3 | h3
            · have := hperm hux huz huy h3 h2 (by linarith); linarith
            · have := hperm huz hux huy h3 h1 (by linarith); linarith
        · rcases le_total ux uz with h2 | h2
          · have := hperm huy hux huz h1 h2 (by linarith); linarith
          · rcases le_total uy uz with h3 | h3
            · have := hperm huy huz hux h3 h2 (by linarith); linarith
            · have := hperm huz huy hux h3 h1 (by linarith); linarith
      unfold halfSurfaceArea
      rw [← Finset.sum_sdiff (Finset.subset_univ Z), hZc_sum, hsumZ_eq, hM1, one_mul, Nat.add_comm]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ htriple) _
    · -- M ≥ 2: by 3-variable AM-GM, M * (ux*uy + uy*uz + uz*ux) ≥ 10^8, enough for the target.
      have hM2 : 2 ≤ M := by omega
      have hT_gt : 100000000 ≤ M * (ux * uy + uy * uz + uz * ux) := by
        by_contra! hlt
        have hcube_le : (M * (ux * uy + uy * uz + uz * ux)) ^ 3 < 100000000 ^ 3 :=
          Nat.pow_lt_pow_left hlt (by decide)
        have hamgm := amgm_three_nat (ux * uy) (uy * uz) (uz * ux)
        have hcube_ge : 54 * boxV ^ 2 ≤ (M * (ux * uy + uy * uz + uz * ux)) ^ 3 := by
          calc
            54 * boxV ^ 2 = 2 * (27 * boxV ^ 2) := by ring
            _ ≤ M * (27 * boxV ^ 2) := Nat.mul_le_mul_right _ hM2
            _ = 27 * M * ((ux * uy * uz) * M) ^ 2 := by rw [hprod_all]; ring
            _ = M ^ 3 * (27 * (ux * uy * (uy * uz) * (uz * ux))) := by ring
            _ ≤ M ^ 3 * (ux * uy + uy * uz + uz * ux) ^ 3 := Nat.mul_le_mul_left _ hamgm
            _ = (M * (ux * uy + uy * uz + uz * ux)) ^ 3 := by ring
        have hnum : 100000000 ^ 3 ≤ 54 * boxV ^ 2 := by decide
        omega
      have hZ_only : ∑ i ∈ Z, ∏ j ∈ Finset.univ.erase i, (e j : ℕ) ≤ halfSurfaceArea e := by
        unfold halfSurfaceArea
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ Z)
      have hmargin : boxS * p + (k - 3) * boxV ≤ 100000000 * p := by
        have hV : boxV = 136541609120 := rfl
        have hS : boxS = 81424988 := rfl
        have hk3 : k - 3 ≤ k := Nat.sub_le k 3
        rw [hV, hS]
        nlinarith
      calc
        boxS * p ^ (k - 3) + (k - 3) * boxV * p ^ (k - 4)
            = (boxS * p + (k - 3) * boxV) * p ^ (k - 4) := by rw [hpow_step]; ring
        _ ≤ (100000000 * p) * p ^ (k - 4) := Nat.mul_le_mul_right _ hmargin
        _ = 100000000 * p ^ (k - 3) := by rw [hpow_step]; ring
        _ ≤ M * (ux * uy + uy * uz + uz * ux) * p ^ (k - 3) := Nat.mul_le_mul_right _ hT_gt
        _ = ∑ i ∈ Z, ∏ j ∈ Finset.univ.erase i, (e j : ℕ) := hsumZ_eq.symm
        _ ≤ halfSurfaceArea e := hZ_only

/-- Global non-uniqueness in every dimension `k ≥ 3`: for every `k ≥ 3` and every bound `N`,
there is a volume `n ≥ N` (`1 ≤ n`) admitting two distinct minimum-surface integral boxes. -/
theorem nonunique_all_dims_infinitely_many :
    ∀ k : ℕ, 3 ≤ k → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
      ∃ d₁ d₂ : SideTuple n k, d₁ ≠ d₂ ∧ IsMinimizer d₁ ∧ IsMinimizer d₂ := by
  intro k hk N
  by_cases hk3 : k = 3
  · subst hk3
    obtain ⟨q, hqge, hqprime⟩ := Nat.exists_infinite_primes (max (boxS + 1) N)
    have hqgt : boxS < q := lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_left _ _).trans hqge)
    have hqN : N ≤ q := (le_max_right _ _).trans hqge
    obtain ⟨d₁, d₂, hne, h1, h2, _⟩ := counterexample_dim_three_prime_scale q hqprime hqgt
    have hqpos : 1 ≤ q := hqprime.pos
    have hq3 : q ≤ q ^ 3 := by simpa using Nat.pow_le_pow_right hqpos (by decide : 1 ≤ 3)
    have hV1 : 1 ≤ boxV := by decide
    refine ⟨boxV * q ^ 3, by nlinarith, by nlinarith, d₁, d₂, hne, h1, h2⟩
  · have hk4 : 4 ≤ k := by omega
    obtain ⟨p, hpge, hpprime⟩ := Nat.exists_infinite_primes (max (max 6869 (8000 * k)) N)
    have hp6868 : 6868 < p := by
      have : 6869 ≤ p := ((le_max_left _ _).trans (le_max_left _ _)).trans hpge
      omega
    have hp8000 : 8000 * k ≤ p :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans hpge
    have hpN : N ≤ p := (le_max_right _ _).trans hpge
    have hp1 : 1 ≤ p := hpprime.pos
    have hpow_ge : p ≤ p ^ (k - 3) := by
      have := Nat.pow_le_pow_right hp1 (show 1 ≤ k - 3 by omega)
      simpa using this
    have hV1 : 1 ≤ boxV := by decide
    let d₁ := padTuple hk4 hp1 3838 5656 6290 (by decide) (by decide) (by decide)
    let d₂ := padTuple hk4 hp1 4040 4921 6868 (by decide) (by decide) (by decide)
    have hd1_adm : IsAdmissible d₁ :=
      padTuple_admissible hk4 hp1 (by decide) (by decide) (by decide) (by omega)
        (by decide) (by decide) (by decide) (by decide)
    have hd2_adm : IsAdmissible d₂ :=
      padTuple_admissible hk4 hp1 (by decide) (by decide) (by decide) (by omega)
        (by decide) (by decide) (by decide) (by decide)
    have hA1 : halfSurfaceArea d₁ = boxS * p ^ (k - 3) + (k - 3) * boxV * p ^ (k - 4) :=
      padTuple_halfSurface hk4 hp1 (by decide) (by decide) (by decide) (by omega)
        (by decide) (by decide) (by decide) (by decide) (by decide)
    have hA2 : halfSurfaceArea d₂ = boxS * p ^ (k - 3) + (k - 3) * boxV * p ^ (k - 4) :=
      padTuple_halfSurface hk4 hp1 (by decide) (by decide) (by decide) (by omega)
        (by decide) (by decide) (by decide) (by decide) (by decide)
    have hne : d₁ ≠ d₂ := by
      intro heq
      have h0 := congrArg (fun f => (f ⟨0, by omega⟩ : ℕ)) heq
      simp only [d₁, d₂, padTuple_val_0] at h0
      omega
    refine ⟨boxV * p ^ (k - 3), by nlinarith, by nlinarith, d₁, d₂, hne,
      ⟨hd1_adm, fun e he => hA1 ▸ pad_surface_lower_bound hk4 hpprime hp6868 hp8000 e he⟩,
      ⟨hd2_adm, fun e he => hA2 ▸ pad_surface_lower_bound hk4 hpprime hp6868 hp8000 e he⟩⟩

/-! ### Sharp Prime-Padding Cutoff (`p ≥ 3607`) for All `k ≥ 4` -/

private lemma amgm_two_nat (x y : ℕ) : 4 * (x * y) ≤ (x + y) ^ 2 := by
  have h : (4 : ℤ) * (x * y) ≤ ((x : ℤ) + y) ^ 2 := by nlinarith [sq_nonneg ((x : ℤ) - y)]
  exact_mod_cast h

private lemma amgm_four_nat (a b c d : ℕ) :
    256 * (a * b * c * d) ≤ (a + b + c + d) ^ 4 := by
  have h1 : 4 * (a * b) ≤ (a + b) ^ 2 := amgm_two_nat a b
  have h2 : 4 * (c * d) ≤ (c + d) ^ 2 := amgm_two_nat c d
  have h3 : 4 * ((a + b) * (c + d)) ≤ ((a + b) + (c + d)) ^ 2 := amgm_two_nat (a + b) (c + d)
  have h4 : 16 * ((a + b) ^ 2 * (c + d) ^ 2) ≤ (a + b + c + d) ^ 4 := by
    have hsq := Nat.mul_le_mul h3 h3
    calc
      16 * ((a + b) ^ 2 * (c + d) ^ 2)
          = (4 * ((a + b) * (c + d))) * (4 * ((a + b) * (c + d))) := by ring
      _ ≤ (((a + b) + (c + d)) ^ 2) * (((a + b) + (c + d)) ^ 2) := hsq
      _ = (a + b + c + d) ^ 4 := by ring
  have h5 : 16 * (a * b * c * d) ≤ (a + b) ^ 2 * (c + d) ^ 2 := by
    have hm := Nat.mul_le_mul h1 h2
    linarith
  linarith

private lemma prime_le_3600_of_lt_3607 {p : ℕ} (hp : p.Prime) (hlt : p < 3607) : p ≤ 3600 := by
  by_contra! hgt
  have hcases : p = 3601 ∨ p = 3602 ∨ p = 3603 ∨ p = 3604 ∨ p = 3605 ∨ p = 3606 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Nat.not_prime_mul (a := 13) (b := 277) (by decide) (by decide) hp
  · exact Nat.not_prime_mul (a := 2) (b := 1801) (by decide) (by decide) hp
  · exact Nat.not_prime_mul (a := 3) (b := 1201) (by decide) (by decide) hp
  · exact Nat.not_prime_mul (a := 2) (b := 1802) (by decide) (by decide) hp
  · exact Nat.not_prime_mul (a := 5) (b := 721) (by decide) (by decide) hp
  · exact Nat.not_prime_mul (a := 2) (b := 1803) (by decide) (by decide) hp

private lemma paddedEdge_decomp {k p a b c : ℕ} (hk : 4 ≤ k) :
    ∃ i₀ i₁ i₂ : Fin k, i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₁ ≠ i₂ ∧
      paddedEdge k p a b c i₀ = a ∧
      paddedEdge k p a b c i₁ = b ∧
      paddedEdge k p a b c i₂ = c ∧
      ∀ i : Fin k, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → paddedEdge k p a b c i = p := by
  by_cases hpa : p ≤ a
  · refine ⟨⟨k - 3, by omega⟩, ⟨k - 2, by omega⟩, ⟨k - 1, by omega⟩,
      by simp [Fin.ext_iff]; omega, by simp [Fin.ext_iff]; omega, by simp [Fin.ext_iff]; omega,
      ?_, ?_, ?_, ?_⟩
    · unfold paddedEdge; simp [hpa]; split_ifs <;> omega
    · unfold paddedEdge; simp [hpa]; split_ifs <;> omega
    · unfold paddedEdge; simp [hpa]; split_ifs <;> omega
    · intro i hi0 hi1 hi2
      have h0 : i.1 ≠ k - 3 := fun h => hi0 (Fin.ext h)
      have h1 : i.1 ≠ k - 2 := fun h => hi1 (Fin.ext h)
      have h2 : i.1 ≠ k - 1 := fun h => hi2 (Fin.ext h)
      have hik : i.1 < k := i.2
      unfold paddedEdge; simp [hpa]; split_ifs <;> omega
  · by_cases hpb : p ≤ b
    · refine ⟨⟨0, by omega⟩, ⟨k - 2, by omega⟩, ⟨k - 1, by omega⟩,
        by simp [Fin.ext_iff]; omega, by simp [Fin.ext_iff]; omega, by simp [Fin.ext_iff]; omega,
        ?_, ?_, ?_, ?_⟩
      · unfold paddedEdge; simp [hpa, hpb]
      · unfold paddedEdge; simp [hpa, hpb]; split_ifs <;> omega
      · unfold paddedEdge; simp [hpa, hpb]; split_ifs <;> omega
      · intro i hi0 hi1 hi2
        have h0 : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
        have h1 : i.1 ≠ k - 2 := fun h => hi1 (Fin.ext h)
        have h2 : i.1 ≠ k - 1 := fun h => hi2 (Fin.ext h)
        have hik : i.1 < k := i.2
        unfold paddedEdge; simp [hpa, hpb]; split_ifs <;> omega
    · by_cases hpc : p ≤ c
      · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨k - 1, by omega⟩,
          by simp [Fin.ext_iff], by simp [Fin.ext_iff]; omega, by simp [Fin.ext_iff]; omega,
          ?_, ?_, ?_, ?_⟩
        · unfold paddedEdge; simp [hpa, hpb, hpc]
        · unfold paddedEdge; simp [hpa, hpb, hpc]
        · unfold paddedEdge; simp [hpa, hpb, hpc]; split_ifs <;> omega
        · intro i hi0 hi1 hi2
          have h0 : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
          have h1 : i.1 ≠ 1 := fun h => hi1 (Fin.ext h)
          have h2 : i.1 ≠ k - 1 := fun h => hi2 (Fin.ext h)
          have hik : i.1 < k := i.2
          unfold paddedEdge; simp [hpa, hpb, hpc]; split_ifs <;> omega
      · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
          by simp [Fin.ext_iff], by simp [Fin.ext_iff], by simp [Fin.ext_iff],
          ?_, ?_, ?_, ?_⟩
        · unfold paddedEdge; simp [hpa, hpb, hpc]
        · unfold paddedEdge; simp [hpa, hpb, hpc]
        · unfold paddedEdge; simp [hpa, hpb, hpc]
        · intro i hi0 hi1 hi2
          have h0 : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
          have h1 : i.1 ≠ 1 := fun h => hi1 (Fin.ext h)
          have h2 : i.1 ≠ 2 := fun h => hi2 (Fin.ext h)
          unfold paddedEdge; simp [hpa, hpb, hpc]; split_ifs <;> omega

private lemma paddedEdge_monotone {k p a b c : ℕ} (hk : 4 ≤ k)
    (hab : a ≤ b) (hbc : b ≤ c) :
    Monotone (fun i : Fin k => paddedEdge k p a b c i) := by
  intro i j hij
  have hij' : i.1 ≤ j.1 := hij
  have hik : i.1 < k := i.2
  have hjk : j.1 < k := j.2
  by_cases hpa : p ≤ a
  · unfold paddedEdge; simp only [hpa, ↓reduceIte]; split_ifs <;> omega
  · by_cases hpb : p ≤ b
    · unfold paddedEdge; simp only [hpa, hpb, ↓reduceIte]; split_ifs <;> omega
    · by_cases hpc : p ≤ c
      · unfold paddedEdge; simp only [hpa, hpb, hpc, ↓reduceIte]; split_ifs <;> omega
      · unfold paddedEdge; simp only [hpa, hpb, hpc, ↓reduceIte]; split_ifs <;> omega

private lemma paddedEdge_le_vol {k p a b c : ℕ} (hk : 4 ≤ k) (hp : 1 ≤ p)
    (ha : a ≤ boxV) (hb : b ≤ boxV) (hc : c ≤ boxV) (i : ℕ) :
    paddedEdge k p a b c i ≤ boxV * p ^ (k - 3) := by
  have hpow : 1 ≤ p ^ (k - 3) := one_le_pow₀ hp
  have hp_le : p ≤ boxV * p ^ (k - 3) := by
    have h1 : p ^ 1 ≤ p ^ (k - 3) := Nat.pow_le_pow_right hp (by omega)
    have h2 : 1 ≤ boxV := by decide
    nlinarith [pow_one p]
  unfold paddedEdge
  split_ifs <;> nlinarith

/-- For `a ≤ b ≤ c`, the sorted `k`-tuple obtained by inserting `k - 3` copies of `p` into
`(a, b, c)` in `SideTuple (boxV * p^(k - 3)) k`. -/
private def sortedPadTuple {k p : ℕ} (hk : 4 ≤ k) (hp : 1 ≤ p)
    (a b c : ℕ) (ha : a ≤ boxV) (hb : b ≤ boxV) (hc : c ≤ boxV) :
    SideTuple (boxV * p ^ (k - 3)) k := fun i =>
  ⟨paddedEdge k p a b c i.1, Nat.lt_succ_of_le (paddedEdge_le_vol hk hp ha hb hc i.1)⟩

private lemma sortedPadTuple_admissible {k p a b c : ℕ} (hk : 4 ≤ k) (hp : 1 ≤ p)
    (ha0 : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hv : a * b * c = boxV)
    (ha : a ≤ boxV) (hb : b ≤ boxV) (hc : c ≤ boxV) :
    IsAdmissible (sortedPadTuple hk hp a b c ha hb hc) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    show 0 < paddedEdge k p a b c i.1
    unfold paddedEdge
    split_ifs <;> omega
  · intro i j hij
    exact paddedEdge_monotone hk hab hbc hij
  · obtain ⟨i₀, i₁, i₂, h01, h02, h12, hv0, hv1, hv2, hrest⟩ :=
      paddedEdge_decomp (k := k) (p := p) (a := a) (b := b) (c := c) hk
    let t : Finset (Fin k) := {i₀, i₁, i₂}
    have ht_prod : ∏ i ∈ t, (sortedPadTuple hk hp a b c ha hb hc i : ℕ) = boxV := by
      simp [t, Finset.prod_insert, h01, h02, h12, sortedPadTuple, hv0, hv1, hv2,
        ← Nat.mul_assoc, hv]
    have ht_card : t.card = 3 := by simp [t, h01, h02, h12]
    have hc_prod : ∏ i ∈ Finset.univ \ t, (sortedPadTuple hk hp a b c ha hb hc i : ℕ) =
        p ^ (k - 3) := by
      have hconst : ∀ i ∈ Finset.univ \ t,
          (sortedPadTuple hk hp a b c ha hb hc i : ℕ) = p := by
        intro i hi
        have hnot : i ∉ t := (Finset.mem_sdiff.1 hi).2
        have hne0 : i ≠ i₀ := fun h => hnot (by simp [t, h])
        have hne1 : i ≠ i₁ := fun h => hnot (by simp [t, h])
        have hne2 : i ≠ i₂ := fun h => hnot (by simp [t, h])
        exact hrest i hne0 hne1 hne2
      rw [Finset.prod_congr rfl hconst, Finset.prod_const]
      have hcard : (Finset.univ \ t).card = k - 3 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, ht_card]
      rw [hcard]
    have hsplit := (Finset.prod_sdiff (f := fun i => (sortedPadTuple hk hp a b c ha hb hc i : ℕ))
      (Finset.subset_univ t)).symm
    rw [hsplit, hc_prod, ht_prod, Nat.mul_comm]

private lemma sortedPadTuple_halfSurface {k p a b c : ℕ} (hk : 4 ≤ k) (hp : 1 ≤ p)
    (ha0 : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hv : a * b * c = boxV)
    (hS : a * b + (a + b) * c = boxS)
    (ha : a ≤ boxV) (hb : b ≤ boxV) (hc : c ≤ boxV) :
    halfSurfaceArea (sortedPadTuple hk hp a b c ha hb hc) =
      boxS * p ^ (k - 3) + (k - 3) * boxV * p ^ (k - 4) := by
  let d := sortedPadTuple hk hp a b c ha hb hc
  have hadm := sortedPadTuple_admissible hk hp ha0 hab hbc hv ha hb hc
  have hvol : ∏ j : Fin k, (d j : ℕ) = boxV * p ^ (k - 3) := hadm.2.2
  have hterm : ∀ i : Fin k,
      ∏ j ∈ Finset.univ.erase i, (d j : ℕ) = (boxV * p ^ (k - 3)) / (d i : ℕ) := by
    intro i
    have hpos : 0 < (d i : ℕ) := hadm.1 i
    have hmul : (d i : ℕ) * ∏ j ∈ Finset.univ.erase i, (d j : ℕ) = boxV * p ^ (k - 3) := by
      rw [Finset.mul_prod_erase Finset.univ (fun j => (d j : ℕ)) (Finset.mem_univ i), hvol]
    exact (Nat.mul_div_cancel_left _ hpos).symm.trans (congrArg (· / (d i : ℕ)) hmul)
  unfold halfSurfaceArea
  change ∑ i : Fin k, ∏ j ∈ Finset.univ.erase i, (d j : ℕ) = _
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  obtain ⟨i₀, i₁, i₂, h01, h02, h12, hv0, hv1, hv2, hrest⟩ :=
    paddedEdge_decomp (k := k) (p := p) (a := a) (b := b) (c := c) hk
  let t : Finset (Fin k) := {i₀, i₁, i₂}
  rw [← Finset.sum_sdiff (Finset.subset_univ t), Nat.add_comm]
  have ht_sum : ∑ i ∈ t, (boxV * p ^ (k - 3)) / (d i : ℕ) = boxS * p ^ (k - 3) := by
    simp only [t, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h01, h02, h12,
      or_self, not_false_eq_true, Finset.sum_singleton]
    have hd0 : (d i₀ : ℕ) = a := hv0
    have hd1 : (d i₁ : ℕ) = b := hv1
    have hd2 : (d i₂ : ℕ) = c := hv2
    rw [hd0, hd1, hd2, ← hv]
    have hdivA : a * b * c * p ^ (k - 3) / a = b * c * p ^ (k - 3) := by
      have : a * b * c * p ^ (k - 3) = a * (b * c * p ^ (k - 3)) := by ring
      rw [this, Nat.mul_div_cancel_left _ ha0]
    have hdivB : a * b * c * p ^ (k - 3) / b = a * c * p ^ (k - 3) := by
      have : a * b * c * p ^ (k - 3) = b * (a * c * p ^ (k - 3)) := by ring
      rw [this, Nat.mul_div_cancel_left _ (lt_of_lt_of_le ha0 hab)]
    have hdivC : a * b * c * p ^ (k - 3) / c = a * b * p ^ (k - 3) := by
      have : a * b * c * p ^ (k - 3) = c * (a * b * p ^ (k - 3)) := by ring
      rw [this, Nat.mul_div_cancel_left _ (lt_of_lt_of_le ha0 (hab.trans hbc))]
    rw [hdivA, hdivB, hdivC, ← hS]
    ring
  have hc_sum : ∑ i ∈ Finset.univ \ t, (boxV * p ^ (k - 3)) / (d i : ℕ) =
      (k - 3) * boxV * p ^ (k - 4) := by
    have hconst : ∀ i ∈ Finset.univ \ t,
        (boxV * p ^ (k - 3)) / (d i : ℕ) = boxV * p ^ (k - 4) := by
      intro i hi
      have hnot : i ∉ t := (Finset.mem_sdiff.1 hi).2
      have hne0 : i ≠ i₀ := fun h => hnot (by simp [t, h])
      have hne1 : i ≠ i₁ := fun h => hnot (by simp [t, h])
      have hne2 : i ≠ i₂ := fun h => hnot (by simp [t, h])
      have hdi : (d i : ℕ) = p := hrest i hne0 hne1 hne2
      rw [hdi]
      have hpow : p ^ (k - 3) = p * p ^ (k - 4) := by
        rw [show k - 3 = (k - 4) + 1 by omega, pow_succ']
      rw [hpow, show boxV * (p * p ^ (k - 4)) = p * (boxV * p ^ (k - 4)) by ring,
        Nat.mul_div_cancel_left _ hp]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    have ht_card : t.card = 3 := by simp [t, h01, h02, h12]
    have hcard : (Finset.univ \ t).card = k - 3 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, ht_card]
    rw [hcard]; ring
  rw [ht_sum, hc_sum]

private lemma monotone_eq_of_card_le_eq {k : ℕ} {f g : Fin k → ℕ}
    (hf : Monotone f) (hg : Monotone g)
    (hcard : ∀ v : ℕ, (Finset.univ.filter (fun i => f i ≤ v)).card =
      (Finset.univ.filter (fun i => g i ≤ v)).card) :
    ∀ i : Fin k, f i = g i := by
  intro i
  have hiff : ∀ v : ℕ, f i ≤ v ↔ g i ≤ v := fun v => by
    rw [← Tuple.lt_card_le_iff_apply_le_of_monotone hf, hcard v,
      Tuple.lt_card_le_iff_apply_le_of_monotone hg]
  exact le_antisymm ((hiff (g i)).2 le_rfl) ((hiff (f i)).1 le_rfl)

private lemma card_le_of_three_and_const {k p a b c : ℕ} {f : Fin k → ℕ}
    {i₀ i₁ i₂ : Fin k} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (hf0 : f i₀ = a) (hf1 : f i₁ = b) (hf2 : f i₂ = c)
    (hfrest : ∀ i : Fin k, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → f i = p) (v : ℕ) :
    (Finset.univ.filter (fun i => f i ≤ v)).card =
      (if a ≤ v then 1 else 0) + (if b ≤ v then 1 else 0) + (if c ≤ v then 1 else 0) +
        (if p ≤ v then k - 3 else 0) := by
  let t : Finset (Fin k) := {i₀, i₁, i₂}
  have ht_card : t.card = 3 := by simp [t, h01, h02, h12]
  have hcomp_card : (Finset.univ \ t).card = k - 3 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, ht_card]
  have hdisj : Disjoint t (Finset.univ \ t) := Finset.disjoint_sdiff
  have hunion : t ∪ (Finset.univ \ t) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ t)
  rw [← hunion, Finset.filter_union, Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have ht_f : (t.filter (fun i => f i ≤ v)).card =
      (if a ≤ v then 1 else 0) + (if b ≤ v then 1 else 0) + (if c ≤ v then 1 else 0) := by
    simp only [t, Finset.filter_insert, Finset.filter_singleton, hf0, hf1, hf2]
    split_ifs <;> simp [h01, h02, h12]
  have hc_f : ((Finset.univ \ t).filter (fun i => f i ≤ v)).card =
      if p ≤ v then k - 3 else 0 := by
    have hcongr : (Finset.univ \ t).filter (fun i => f i ≤ v) =
        (Finset.univ \ t).filter (fun _ => p ≤ v) := by
      refine Finset.filter_congr fun i hi => ?_
      have hnot : i ∉ t := (Finset.mem_sdiff.1 hi).2
      have hne0 : i ≠ i₀ := fun h => hnot (by simp [t, h])
      have hne1 : i ≠ i₁ := fun h => hnot (by simp [t, h])
      have hne2 : i ≠ i₂ := fun h => hnot (by simp [t, h])
      rw [hfrest i hne0 hne1 hne2]
    rw [hcongr]
    by_cases hpv : p ≤ v
    · simp [hpv, hcomp_card]
    · simp [hpv]
  rw [ht_f, hc_f]

/-- For every `k ≥ 4` and every `1 ≤ p ≤ 3600`, sorting `(3838, 4040, 4403, 2 * p, p, ..., p)`
strictly beats the half-surface area `boxS * p^(k - 3) + (k - 3) * boxV * p^(k - 4)`. -/
private lemma exists_competitor_lt_of_le_3600 {k p : ℕ} (hk : 4 ≤ k)
    (hp1 : 1 ≤ p) (hple : p ≤ 3600) :
    ∃ c : SideTuple (boxV * p ^ (k - 3)) k, IsAdmissible c ∧
      halfSurfaceArea c < boxS * p ^ (k - 3) + (k - 3) * boxV * p ^ (k - 4) := by
  let f : Fin k → ℕ := fun i =>
    if i.1 = 0 then 3838 else if i.1 = 1 then 4040
    else if i.1 = 2 then 4403 else if i.1 = 3 then 2 * p else p
  have hf_pos : ∀ i : Fin k, 0 < f i := by
    intro i; simp only [f]; split_ifs <;> omega
  have hf_le : ∀ i : Fin k, f i ≤ boxV * p ^ (k - 3) := by
    intro i
    have hpow : 1 ≤ p ^ (k - 3) := one_le_pow₀ hp1
    have hp_pow : p ≤ p ^ (k - 3) := by
      simpa [pow_one] using Nat.pow_le_pow_right hp1 (show 1 ≤ k - 3 by omega)
    have hV : boxV = 136541609120 := rfl
    simp only [f]
    split_ifs <;> nlinarith
  let σ : Equiv.Perm (Fin k) := Tuple.sort f
  let comp : SideTuple (boxV * p ^ (k - 3)) k :=
    fun i => ⟨f (σ i), Nat.lt_succ_of_le (hf_le (σ i))⟩
  let t4 : Finset (Fin k) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩}
  have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have h02 : (⟨0, by omega⟩ : Fin k) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  have h03 : (⟨0, by omega⟩ : Fin k) ≠ ⟨3, by omega⟩ := by simp [Fin.ext_iff]
  have h12 : (⟨1, by omega⟩ : Fin k) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  have h13 : (⟨1, by omega⟩ : Fin k) ≠ ⟨3, by omega⟩ := by simp [Fin.ext_iff]
  have h23 : (⟨2, by omega⟩ : Fin k) ≠ ⟨3, by omega⟩ := by simp [Fin.ext_iff]
  have ht4_card : t4.card = 4 := by simp [t4, h01, h02, h03, h12, h13, h23]
  have hcomp4_card : (Finset.univ \ t4).card = k - 4 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, ht4_card]
  have hpow_step : p ^ (k - 3) = p * p ^ (k - 4) := by
    rw [show k - 3 = (k - 4) + 1 by omega, pow_succ']
  have hf_prod : ∏ i : Fin k, f i = boxV * p ^ (k - 3) := by
    have ht_prod : ∏ i ∈ t4, f i = boxV * p := by
      simp only [t4, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
        h01, h02, h03, h12, h13, h23, or_self, not_false_eq_true, Finset.prod_singleton]
      have hf0 : f ⟨0, by omega⟩ = 3838 := by simp [f]
      have hf1 : f ⟨1, by omega⟩ = 4040 := by simp [f]
      have hf2 : f ⟨2, by omega⟩ = 4403 := by simp [f]
      have hf3 : f ⟨3, by omega⟩ = 2 * p := by simp [f]
      rw [hf0, hf1, hf2, hf3]
      have hnum : 3838 * (4040 * (4403 * 2)) = boxV := by decide
      calc
        3838 * (4040 * (4403 * (2 * p))) = (3838 * (4040 * (4403 * 2))) * p := by ring
        _ = boxV * p := by rw [hnum]
    have hc_prod : ∏ i ∈ Finset.univ \ t4, f i = p ^ (k - 4) := by
      have hconst : ∀ i ∈ Finset.univ \ t4, f i = p := by
        intro i hi
        have hnot : i ∉ t4 := (Finset.mem_sdiff.1 hi).2
        have h0 : i.1 ≠ 0 := fun h => hnot (by simp [t4, Fin.ext_iff, h])
        have h1 : i.1 ≠ 1 := fun h => hnot (by simp [t4, Fin.ext_iff, h])
        have h2 : i.1 ≠ 2 := fun h => hnot (by simp [t4, Fin.ext_iff, h])
        have h3 : i.1 ≠ 3 := fun h => hnot (by simp [t4, Fin.ext_iff, h])
        simp [f, h0, h1, h2, h3]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const, hcomp4_card]
    have hsplit := (Finset.prod_sdiff (f := f) (Finset.subset_univ t4)).symm
    rw [hsplit, hc_prod, ht_prod, hpow_step]; ring
  have hcomp_adm : IsAdmissible comp := by
    refine ⟨fun i => hf_pos (σ i), ?_, ?_⟩
    · intro i j hij
      exact Tuple.monotone_sort f hij
    · change ∏ i : Fin k, f (σ i) = boxV * p ^ (k - 3)
      rw [Equiv.prod_comp σ f, hf_prod]
  have hcomp_H : halfSurfaceArea comp =
      100384708 * p ^ (k - 3) + (68270804560 + (k - 4) * boxV) * p ^ (k - 4) := by
    have hterm : ∀ i : Fin k,
        ∏ j ∈ Finset.univ.erase i, (comp j : ℕ) = (boxV * p ^ (k - 3)) / (comp i : ℕ) := by
      intro i
      have hmul : (comp i : ℕ) * ∏ j ∈ Finset.univ.erase i, (comp j : ℕ) = boxV * p ^ (k - 3) := by
        rw [Finset.mul_prod_erase Finset.univ (fun j => (comp j : ℕ)) (Finset.mem_univ i), hcomp_adm.2.2]
      exact (Nat.mul_div_cancel_left _ (hcomp_adm.1 i)).symm.trans (congrArg (· / (comp i : ℕ)) hmul)
    unfold halfSurfaceArea
    change ∑ i : Fin k, ∏ j ∈ Finset.univ.erase i, (comp j : ℕ) = _
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    change ∑ i : Fin k, (boxV * p ^ (k - 3)) / f (σ i) = _
    rw [Equiv.sum_comp σ (fun i => (boxV * p ^ (k - 3)) / f i)]
    rw [← Finset.sum_sdiff (Finset.subset_univ t4), Nat.add_comm]
    have ht_sum : ∑ i ∈ t4, (boxV * p ^ (k - 3)) / f i =
        100384708 * p ^ (k - 3) + 68270804560 * p ^ (k - 4) := by
      simp only [t4, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        h01, h02, h03, h12, h13, h23, or_self, not_false_eq_true, Finset.sum_singleton]
      have hf0 : f ⟨0, by omega⟩ = 3838 := by simp [f]
      have hf1 : f ⟨1, by omega⟩ = 4040 := by simp [f]
      have hf2 : f ⟨2, by omega⟩ = 4403 := by simp [f]
      have hf3 : f ⟨3, by omega⟩ = 2 * p := by simp [f]
      rw [hf0, hf1, hf2, hf3]
      have hd0 : boxV * p ^ (k - 3) / 3838 = 35576240 * p ^ (k - 3) := by
        have h : boxV * p ^ (k - 3) = 3838 * (35576240 * p ^ (k - 3)) := by
          have : boxV = 3838 * 35576240 := by decide
          rw [this]; ring
        rw [h, Nat.mul_div_cancel_left _ (by decide)]
      have hd1 : boxV * p ^ (k - 3) / 4040 = 33797428 * p ^ (k - 3) := by
        have h : boxV * p ^ (k - 3) = 4040 * (33797428 * p ^ (k - 3)) := by
          have : boxV = 4040 * 33797428 := by decide
          rw [this]; ring
        rw [h, Nat.mul_div_cancel_left _ (by decide)]
      have hd2 : boxV * p ^ (k - 3) / 4403 = 31011040 * p ^ (k - 3) := by
        have h : boxV * p ^ (k - 3) = 4403 * (31011040 * p ^ (k - 3)) := by
          have : boxV = 4403 * 31011040 := by decide
          rw [this]; ring
        rw [h, Nat.mul_div_cancel_left _ (by decide)]
      have hd3 : boxV * p ^ (k - 3) / (2 * p) = 68270804560 * p ^ (k - 4) := by
        have h : boxV * p ^ (k - 3) = (2 * p) * (68270804560 * p ^ (k - 4)) := by
          have : boxV = 2 * 68270804560 := by decide
          rw [this, hpow_step]; ring
        rw [h, Nat.mul_div_cancel_left _ (by omega)]
      rw [hd0, hd1, hd2, hd3]
      ring
    have hc_sum : ∑ i ∈ Finset.univ \ t4, (boxV * p ^ (k - 3)) / f i =
        (k - 4) * boxV * p ^ (k - 4) := by
      have hconst : ∀ i ∈ Finset.univ \ t4,
          (boxV * p ^ (k - 3)) / f i = boxV * p ^ (k - 4) := by
        intro i hi
        have hnot : i ∉ t4 := (Finset.mem_sdiff.1 hi).2
        have h0 : i.1 ≠ 0 := fun h => hnot (by simp [t4, Fin.ext_iff, h])
        have h1 : i.1 ≠ 1 := fun h => hnot (by simp [t4, Fin.ext_iff, h])
        have h2 : i.1 ≠ 2 := fun h => hnot (by simp [t4, Fin.ext_iff, h])
        have h3 : i.1 ≠ 3 := fun h => hnot (by simp [t4, Fin.ext_iff, h])
        have hfi : f i = p := by simp [f, h0, h1, h2, h3]
        rw [hfi, hpow_step, show boxV * (p * p ^ (k - 4)) = p * (boxV * p ^ (k - 4)) by ring,
          Nat.mul_div_cancel_left _ hp1]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hcomp4_card]; ring
    rw [ht_sum, hc_sum]; ring
  refine ⟨comp, hcomp_adm, ?_⟩
  rw [hcomp_H]
  have hpow4_pos : 0 < p ^ (k - 4) := pow_pos hp1 (k - 4)
  have hlin : 100384708 * p + 68270804560 < boxS * p + boxV := by
    change 100384708 * p + 68270804560 < 81424988 * p + 136541609120
    omega
  have hk_split : (k - 3) * boxV = boxV + (k - 4) * boxV := by
    rw [show k - 3 = 1 + (k - 4) by omega, Nat.add_mul, one_mul]
  calc
    100384708 * p ^ (k - 3) + (68270804560 + (k - 4) * boxV) * p ^ (k - 4)
        = (100384708 * p + 68270804560 + (k - 4) * boxV) * p ^ (k - 4) := by rw [hpow_step]; ring
    _ < (boxS * p + boxV + (k - 4) * boxV) * p ^ (k - 4) :=
        Nat.mul_lt_mul_of_pos_right (by omega) hpow4_pos
    _ = boxS * p ^ (k - 3) + (k - 3) * boxV * p ^ (k - 4) := by rw [hpow_step, hk_split]; ring

private lemma boxV_factorization_sum : boxV.factorization.sum (fun _ e => e) = 12 := by
  have hfac : boxV = 2 ^ 5 * (5 * (7 * (17 * (19 * (37 * 101 ^ 2))))) := by decide
  rw [hfac]
  have h2 : Nat.Prime 2 := by decide
  have h5 : Nat.Prime 5 := by decide
  have h7 : Nat.Prime 7 := by decide
  have h17 : Nat.Prime 17 := by decide
  have h19 : Nat.Prime 19 := by decide
  have h37 : Nat.Prime 37 := by decide
  have h101 : Nat.Prime 101 := by decide
  have hsum_add : ∀ f g : ℕ →₀ ℕ,
      (f + g).sum (fun _ e => e) = f.sum (fun _ e => e) + g.sum (fun _ e => e) :=
    fun f g => Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
  repeat rw [Nat.factorization_mul (by positivity) (by positivity)]
  repeat rw [Nat.factorization_pow]
  simp only [hsum_add, h2.factorization, h5.factorization, h7.factorization, h17.factorization,
    h19.factorization, h37.factorization, h101.factorization,
    Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum_single_index]

private lemma card_ge_two_le_twelve {k : ℕ} {u : Fin k → ℕ}
    (hu_pos : ∀ i, 0 < u i) (hprod : ∏ i : Fin k, u i = boxV) :
    (Finset.univ.filter (fun i => 2 ≤ u i)).card ≤ 12 := by
  have h1 : ∀ i ∈ Finset.univ.filter (fun i => 2 ≤ u i),
      1 ≤ (u i).factorization.sum (fun _ e => e) := by
    intro i hi
    have hge2 : 2 ≤ u i := (Finset.mem_filter.1 hi).2
    have hne1 : u i ≠ 1 := by omega
    obtain ⟨q, hqprime, hqdvd⟩ := Nat.exists_prime_and_dvd hne1
    have hqpos : 1 ≤ (u i).factorization q :=
      Nat.Prime.factorization_pos_of_dvd hqprime (Nat.ne_of_gt (hu_pos i)) hqdvd
    have hqmem : q ∈ (u i).factorization.support :=
      Finsupp.mem_support_iff.2 (by omega)
    exact hqpos.trans (Finset.single_le_sum (f := fun p => (u i).factorization p)
      (fun _ _ => Nat.zero_le _) hqmem)
  have hsum_eq : ∑ i : Fin k, (u i).factorization.sum (fun _ e => e) =
      boxV.factorization.sum (fun _ e => e) := by
    have hne : ∀ i ∈ (Finset.univ : Finset (Fin k)), u i ≠ 0 := fun i _ => Nat.ne_of_gt (hu_pos i)
    rw [← hprod, Nat.factorization_prod hne]
    rw [Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl)]
  calc
    (Finset.univ.filter (fun i => 2 ≤ u i)).card
        = ∑ _i ∈ Finset.univ.filter (fun i => 2 ≤ u i), 1 := by simp
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i => 2 ≤ u i), (u i).factorization.sum (fun _ e => e) :=
        Finset.sum_le_sum h1
    _ ≤ ∑ i : Fin k, (u i).factorization.sum (fun _ e => e) :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = 12 := hsum_eq.trans boxV_factorization_sum

private def padicExp (p fuel n : ℕ) : ℕ :=
  match fuel with
  | 0 => 0
  | fuel + 1 => if n % p = 0 then 1 + padicExp p fuel (n / p) else 0

private lemma padicExp_eq_factorization {q fuel n : ℕ} (hq : q.Prime) (hn : n ≠ 0)
    (hf : n.factorization q < fuel) :
    padicExp q fuel n = n.factorization q := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    unfold padicExp
    by_cases hdvd : q ∣ n
    · have hmod : n % q = 0 := Nat.mod_eq_zero_of_dvd hdvd
      simp only [hmod, ↓reduceIte]
      have hdiv_ne : n / q ≠ 0 := Nat.div_ne_zero_iff.2 ⟨hq.ne_zero, Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd⟩
      have hfac_div : n.factorization q = 1 + (n / q).factorization q := by
        have hmul : q * (n / q) = n := Nat.mul_div_cancel' hdvd
        conv_lhs => rw [← hmul]
        rw [Nat.factorization_mul hq.ne_zero hdiv_ne, Finsupp.add_apply, hq.factorization_self]
      rw [ih hdiv_ne (by omega), hfac_div]
    · have hmod : n % q ≠ 0 := fun h => hdvd (Nat.dvd_of_mod_eq_zero h)
      simp only [hmod, ↓reduceIte]
      exact (Nat.factorization_eq_zero_of_not_dvd hdvd).symm

/-- Exact additive prime-penalty upper bound `∑_{q^e || m} e * (boxV - boxV / q)` for `m ∣ boxV`. -/
private def penBoxV (m : ℕ) : ℕ :=
  padicExp 2 6 m * (boxV - boxV / 2) +
  padicExp 5 2 m * (boxV - boxV / 5) +
  padicExp 7 2 m * (boxV - boxV / 7) +
  padicExp 17 2 m * (boxV - boxV / 17) +
  padicExp 19 2 m * (boxV - boxV / 19) +
  padicExp 37 2 m * (boxV - boxV / 37) +
  padicExp 101 3 m * (boxV - boxV / 101)

private lemma dvd_boxV_prime_mem {q : ℕ} (hq : q.Prime) (hd : q ∣ boxV) :
    q = 2 ∨ q = 5 ∨ q = 7 ∨ q = 17 ∨ q = 19 ∨ q = 37 ∨ q = 101 := by
  have hfac : boxV = 2 ^ 5 * 5 * 7 * 17 * 19 * 37 * 101 ^ 2 := by decide
  rw [hfac] at hd
  have hmul : ∀ {x y : ℕ}, q ∣ x * y → q ∣ x ∨ q ∣ y := hq.dvd_mul.mp
  have hpow : ∀ {x k : ℕ}, q ∣ x ^ k → q ∣ x := fun h => hq.dvd_of_dvd_pow h
  have hpeq : ∀ {r : ℕ}, r.Prime → q ∣ r → q = r := fun hr h => (Nat.prime_dvd_prime_iff_eq hq hr).1 h
  rcases hmul hd with h1 | h101
  · rcases hmul h1 with h2 | h37
    · rcases hmul h2 with h3 | h19
      · rcases hmul h3 with h4 | h17
        · rcases hmul h4 with h5 | h7
          · rcases hmul h5 with h2p | h5p
            · exact Or.inl (hpeq (by decide) (hpow h2p))
            · exact Or.inr (Or.inl (hpeq (by decide) h5p))
          · exact Or.inr (Or.inr (Or.inl (hpeq (by decide) h7)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (hpeq (by decide) h17))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hpeq (by decide) h19)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hpeq (by decide) h37))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hpeq (by decide) (hpow h101)))))))

private lemma boxV_factorization_bound {m q fuel : ℕ} (hq : q.Prime) (hm : m ≠ 0)
    (hd : m ∣ boxV) (hV : boxV.factorization q < fuel) :
    padicExp q fuel m = m.factorization q := by
  have hle : m.factorization q ≤ boxV.factorization q :=
    (Nat.factorization_le_iff_dvd hm (by decide)).2 hd q
  exact padicExp_eq_factorization hq hm (lt_of_le_of_lt hle hV)

private lemma boxV_fac_vals :
    boxV.factorization 2 = 5 ∧ boxV.factorization 5 = 1 ∧ boxV.factorization 7 = 1 ∧
    boxV.factorization 17 = 1 ∧ boxV.factorization 19 = 1 ∧ boxV.factorization 37 = 1 ∧
    boxV.factorization 101 = 2 := by
  have hfac : boxV = 2 ^ 5 * (5 * (7 * (17 * (19 * (37 * 101 ^ 2))))) := by decide
  have h2 : Nat.Prime 2 := by decide
  have h5 : Nat.Prime 5 := by decide
  have h7 : Nat.Prime 7 := by decide
  have h17 : Nat.Prime 17 := by decide
  have h19 : Nat.Prime 19 := by decide
  have h37 : Nat.Prime 37 := by decide
  have h101 : Nat.Prime 101 := by decide
  rw [hfac]
  repeat rw [Nat.factorization_mul (by positivity) (by positivity)]
  repeat rw [Nat.factorization_pow]
  simp [h2.factorization, h5.factorization, h7.factorization, h17.factorization,
    h19.factorization, h37.factorization, h101.factorization]

private lemma penBoxV_eq_factorization {m : ℕ} (hm : m ≠ 0) (hd : m ∣ boxV) :
    penBoxV m =
      m.factorization 2 * (boxV - boxV / 2) +
      m.factorization 5 * (boxV - boxV / 5) +
      m.factorization 7 * (boxV - boxV / 7) +
      m.factorization 17 * (boxV - boxV / 17) +
      m.factorization 19 * (boxV - boxV / 19) +
      m.factorization 37 * (boxV - boxV / 37) +
      m.factorization 101 * (boxV - boxV / 101) := by
  obtain ⟨f2, f5, f7, f17, f19, f37, f101⟩ := boxV_fac_vals
  unfold penBoxV
  rw [boxV_factorization_bound (by decide) hm hd (by omega),
    boxV_factorization_bound (by decide) hm hd (by omega),
    boxV_factorization_bound (by decide) hm hd (by omega),
    boxV_factorization_bound (by decide) hm hd (by omega),
    boxV_factorization_bound (by decide) hm hd (by omega),
    boxV_factorization_bound (by decide) hm hd (by omega),
    boxV_factorization_bound (by decide) hm hd (by omega)]

private lemma penBoxV_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a * b ∣ boxV) :
    penBoxV (a * b) = penBoxV a + penBoxV b := by
  have ha' : a ∣ boxV := dvd_trans (dvd_mul_right a b) hab
  have hb' : b ∣ boxV := dvd_trans (dvd_mul_left b a) hab
  rw [penBoxV_eq_factorization (mul_ne_zero ha hb) hab,
    penBoxV_eq_factorization ha ha', penBoxV_eq_factorization hb hb',
    Nat.factorization_mul ha hb]
  simp only [Finsupp.add_apply]
  ring

private lemma sub_div_mul_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a * b ∣ boxV) :
    boxV - boxV / (a * b) ≤ (boxV - boxV / a) + (boxV - boxV / b) := by
  rcases hab with ⟨w, hw⟩
  have hdiv_ab : boxV / (a * b) = w := by rw [hw, Nat.mul_div_cancel_left w (Nat.mul_pos ha hb)]
  have hdiv_a : boxV / a = b * w := by
    have : boxV = a * (b * w) := by rw [hw]; ring
    rw [this, Nat.mul_div_cancel_left _ ha]
  have hdiv_b : boxV / b = a * w := by
    have : boxV = b * (a * w) := by rw [hw]; ring
    rw [this, Nat.mul_div_cancel_left _ hb]
  rw [hdiv_ab, hdiv_a, hdiv_b, hw]
  have h1 : w ≤ a * b * w := Nat.le_mul_of_pos_left w (Nat.mul_pos ha hb)
  have h2 : b * w ≤ a * b * w := by
    have : b * w ≤ a * (b * w) := Nat.le_mul_of_pos_left _ ha
    linarith
  have h3 : a * w ≤ a * b * w := by
    have : a * w ≤ b * (a * w) := Nat.le_mul_of_pos_left _ hb
    linarith
  have hkey : a + b ≤ a * b + 1 := by nlinarith
  have hkeyw : a * w + b * w ≤ a * b * w + w := by nlinarith
  omega

private lemma sub_div_le_penBoxV : ∀ {u : ℕ}, 0 < u → u ∣ boxV → boxV - boxV / u ≤ penBoxV u := by
  intro u
  induction u using Nat.strong_induction_on with
  | h u ih =>
    intro hu hd
    by_cases hu1 : u = 1
    · subst hu1; simp
    · obtain ⟨q, hqprime, hqdvd⟩ := Nat.exists_prime_and_dvd hu1
      rcases hqdvd with ⟨u', rfl⟩
      have hu'pos : 0 < u' := Nat.pos_of_mul_pos_left hu
      have hu'lt : u' < q * u' := by nlinarith [hqprime.two_le]
      have hq_boxV : q ∣ boxV := dvd_trans (dvd_mul_right q u') hd
      have hu'_boxV : u' ∣ boxV := dvd_trans (dvd_mul_left u' q) hd
      have hpen_q : boxV - boxV / q = penBoxV q := by
        rcases dvd_boxV_prime_mem hqprime hq_boxV with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hstep := sub_div_mul_le hqprime.pos hu'pos hd
      have hih := ih u' hu'lt hu'pos hu'_boxV
      rw [penBoxV_mul hqprime.ne_zero (Nat.ne_of_gt hu'pos) hd, ← hpen_q]
      omega

private lemma sum_sub_div_le_penBoxV {k : ℕ} (s : Finset (Fin k)) (u : Fin k → ℕ)
    (hu_pos : ∀ i ∈ s, 0 < u i) (hprod_dvd : (∏ i ∈ s, u i) ∣ boxV) :
    ∑ i ∈ s, (boxV - boxV / u i) ≤ penBoxV (∏ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hprod_dvd ⊢
    rw [Finset.sum_insert ha]
    have hapos : 0 < u a := hu_pos a (Finset.mem_insert_self a s)
    have hspos : ∀ i ∈ s, 0 < u i := fun i hi => hu_pos i (Finset.mem_insert_of_mem hi)
    have hsprod_pos : 0 < ∏ i ∈ s, u i :=
      Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.2 fun i hi => Nat.ne_of_gt (hspos i hi))
    have ha_dvd : u a ∣ boxV := dvd_trans (dvd_mul_right _ _) hprod_dvd
    have hs_dvd : (∏ i ∈ s, u i) ∣ boxV := dvd_trans (dvd_mul_left _ _) hprod_dvd
    rw [penBoxV_mul (Nat.ne_of_gt hapos) (Nat.ne_of_gt hsprod_pos) hprod_dvd]
    exact Nat.add_le_add (sub_div_le_penBoxV hapos ha_dvd) (ih hspos hs_dvd)

private def smallDivs200 : List ℕ :=
  [4, 5, 7, 8, 10, 14, 16, 17, 19, 20, 28, 32, 34, 35, 37, 38, 40, 56, 68, 70, 74, 76, 80,
   85, 95, 101, 112, 119, 133, 136, 140, 148, 152, 160, 170, 185, 190]

private theorem smallDivs200_complete :
    ((List.range 200).filter fun x => decide (4 ≤ x ∧ boxV % x = 0)) = smallDivs200 := by
  decide +kernel

private theorem smallDivs200_amgm_check :
    smallDivs200.all (fun m =>
      decide ((boxS * 3607 + penBoxV m) ^ 3 < 27 * m * boxV ^ 2 * 3607 ^ 3)) = true := by
  decide +kernel

private lemma scale_margin_lt {S T C p : ℕ} (hp : 3607 ≤ p)
    (h : S * 3607 + C < T * 3607) : S * p + C < T * p := by
  have hST : S < T := by nlinarith
  nlinarith

private lemma case1a_margin_lt {z1 d p : ℕ} (hz1 : 1 ≤ z1) (hd : d ≤ 2 * z1 + 18)
    (hp : 3607 ≤ p) : boxS * p + d * boxV < z1 * boxV * p := by
  change 81424988 * p + d * 136541609120 < z1 * 136541609120 * p
  nlinarith

private lemma case2b_margin_lt {T p : ℕ} (hT : 100384708 ≤ T) (hp : 3607 ≤ p) :
    boxS * p + boxV < T * p + boxV / 2 := by
  have hV2 : boxV / 2 = 68270804560 := by decide
  rw [hV2]
  change 81424988 * p + 136541609120 < T * p + 68270804560
  nlinarith

set_option maxHeartbeats 800000 in
/-- For `k ≥ 4` and prime `p ≥ 3607`, every admissible box of volume `boxV * p^(k - 3)` satisfies
the sharp lower bound, with equality possible only for the two named padded tuples. -/
private theorem pad_surface_sharp_bound {k p : ℕ} (hk : 4 ≤ k) (hp : p.Prime)
    (hp3607 : 3607 ≤ p)
    (e : SideTuple (boxV * p ^ (k - 3)) k) (he : IsAdmissible e) :
    boxS * p ^ (k - 3) + (k - 3) * boxV * p ^ (k - 4) ≤ halfSurfaceArea e ∧
      (halfSurfaceArea e = boxS * p ^ (k - 3) + (k - 3) * boxV * p ^ (k - 4) →
        (∀ i : Fin k, (e i : ℕ) = paddedEdge k p 3838 5656 6290 i) ∨
        (∀ i : Fin k, (e i : ℕ) = paddedEdge k p 4040 4921 6868 i)) := by
  have hppos : 0 < p := hp.pos
  have h101 : 101 < p := by omega
  have hnotdvd : ¬ p ∣ boxV := not_dvd_boxV_of_prime_gt hp h101
  have hvol : ∏ i : Fin k, (e i : ℕ) = boxV * p ^ (k - 3) := he.2.2
  let r : Fin k → ℕ := fun i => (e i : ℕ).factorization p
  let u : Fin k → ℕ := fun i => (e i : ℕ) / p ^ r i
  have he_eq : ∀ i : Fin k, (e i : ℕ) = u i * p ^ r i := fun i =>
    (Nat.div_mul_cancel (Nat.ordProj_dvd (e i : ℕ) p)).symm
  have hu_pos : ∀ i : Fin k, 0 < u i := fun i =>
    Nat.pos_of_mul_pos_right (he_eq i ▸ he.1 i)
  have hsum_r : ∑ i : Fin k, r i = k - 3 := by
    have hne : ∀ i ∈ (Finset.univ : Finset (Fin k)), (e i : ℕ) ≠ 0 :=
      fun i _ => Nat.ne_of_gt (he.1 i)
    have hfac_prod := Nat.factorization_prod hne
    have hval := congrArg (fun f : ℕ →₀ ℕ => f p) hfac_prod
    rw [hvol, Finsupp.finsetSum_apply,
      Nat.factorization_mul (by decide : boxV ≠ 0) (pow_ne_zero (k - 3) hp.ne_zero),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnotdvd, zero_add,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one] at hval
    exact hval.symm
  have hprod_u : ∏ i : Fin k, u i = boxV := by
    have h1 : (∏ i : Fin k, u i) * p ^ (k - 3) = boxV * p ^ (k - 3) := by
      calc
        (∏ i : Fin k, u i) * p ^ (k - 3)
            = (∏ i : Fin k, u i) * ∏ i : Fin k, p ^ r i := by
              rw [Finset.prod_pow_eq_pow_sum, hsum_r]
        _ = ∏ i : Fin k, (u i * p ^ r i) := (Finset.prod_mul_distrib).symm
        _ = ∏ i : Fin k, (e i : ℕ) := Finset.prod_congr rfl (fun i _ => (he_eq i).symm)
        _ = boxV * p ^ (k - 3) := hvol
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hppos (k - 3)) h1
  let Z : Finset (Fin k) := Finset.univ.filter (fun i => r i = 0)
  let Zc : Finset (Fin k) := Finset.univ \ Z
  let A : Finset (Fin k) := Zc.filter (fun i => r i = 1 ∧ u i = 1)
  let B1 : Finset (Fin k) := Zc.filter (fun i => r i = 1 ∧ 2 ≤ u i)
  let B2 : Finset (Fin k) := Zc.filter (fun i => 2 ≤ r i)
  have hZc_r1 : ∀ i ∈ Zc, 1 ≤ r i := by
    intro i hi
    have : r i ≠ 0 := by simpa [Zc, Z] using (Finset.mem_sdiff.1 hi).2
    omega
  have hZc_le : Zc.card ≤ k - 3 := by
    calc
      Zc.card = ∑ _i ∈ Zc, 1 := by simp
      _ ≤ ∑ i ∈ Zc, r i := Finset.sum_le_sum hZc_r1
      _ ≤ ∑ i : Fin k, r i := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = k - 3 := hsum_r
  have hZ_tot : Zc.card + Z.card = k := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Z)
    simpa [Zc, Finset.card_univ, Fintype.card_fin] using this
  have hZ_ge : 3 ≤ Z.card := by omega
  have hpow_step : p ^ (k - 3) = p * p ^ (k - 4) := by
    rw [show k - 3 = (k - 4) + 1 by omega, pow_succ']
  have hpow4_pos : 0 < p ^ (k - 4) := pow_pos hppos (k - 4)
  -- Partition Zc = A ⊔ B1 ⊔ B2.
  have hAB1 : Disjoint A B1 := Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega
  have hAB2 : Disjoint A B2 := Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega
  have hB1B2 : Disjoint B1 B2 := Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega
  have hZc_part : A ∪ B1 ∪ B2 = Zc := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, A, B1, B2]
    constructor
    · rintro ((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
    · intro hi
      have hri := hZc_r1 i hi
      have hui := hu_pos i
      by_cases hr1 : r i = 1
      · by_cases hu1 : u i = 1
        · exact Or.inl (Or.inl ⟨hi, hr1, hu1⟩)
        · exact Or.inl (Or.inr ⟨hi, hr1, by omega⟩)
      · exact Or.inr ⟨hi, by omega⟩
  have hZc_card_sum : A.card + B1.card + B2.card = Zc.card := by
    rw [← hZc_part, Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hAB2, hB1B2⟩),
      Finset.card_union_of_disjoint hAB1]
  have hB2_le : B2.card ≤ Z.card - 3 := by
    have hsum_Zc : ∑ i ∈ Zc, r i = k - 3 := by
      have hzero : ∑ i ∈ Z, r i = 0 :=
        Finset.sum_eq_zero (fun i hi => (Finset.mem_filter.1 hi).2)
      have hsplit := Finset.sum_sdiff (f := r) (Finset.subset_univ Z)
      rw [hzero, add_zero] at hsplit
      exact hsplit.trans hsum_r
    have hsum_sub : ∑ i ∈ Zc, (r i - 1) = Z.card - 3 := by
      have h1 : (∑ i ∈ Zc, (r i - 1)) + ∑ _i ∈ Zc, 1 = ∑ i ∈ Zc, r i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i hi => Nat.sub_add_cancel (hZc_r1 i hi)
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1
      omega
    have hB2_sub : B2 ⊆ Zc := Finset.filter_subset _ _
    calc
      B2.card = ∑ _i ∈ B2, 1 := by simp
      _ ≤ ∑ i ∈ B2, (r i - 1) := Finset.sum_le_sum fun i hi => by
          have := (Finset.mem_filter.1 hi).2; omega
      _ ≤ ∑ i ∈ Zc, (r i - 1) := Finset.sum_le_sum_of_subset hB2_sub
      _ = Z.card - 3 := hsum_sub
  have hA_le : A.card ≤ k - 3 := by omega
  have hD_eq : (k - 3) - A.card = (Z.card - 3) + B1.card + B2.card := by omega
  have hA_disj_Z : Disjoint A Z :=
    Finset.disjoint_sdiff.symm.mono_left (Finset.filter_subset _ _)
  have hfacet_A : ∑ i ∈ A, ∏ j ∈ Finset.univ.erase i, (e j : ℕ) =
      A.card * boxV * p ^ (k - 4) := by
    have hconst : ∀ i ∈ A, ∏ j ∈ Finset.univ.erase i, (e j : ℕ) = boxV * p ^ (k - 4) := by
      intro i hi
      obtain ⟨_, hr1, hu1⟩ := Finset.mem_filter.1 hi
      have hei : (e i : ℕ) = p := by rw [he_eq i, hu1, hr1, one_mul, pow_one]
      have hmul : p * ∏ j ∈ Finset.univ.erase i, (e j : ℕ) = boxV * p ^ (k - 3) := by
        calc
          p * ∏ j ∈ Finset.univ.erase i, (e j : ℕ)
              = (e i : ℕ) * ∏ j ∈ Finset.univ.erase i, (e j : ℕ) := by rw [hei]
          _ = boxV * p ^ (k - 3) := by
            rw [Finset.mul_prod_erase Finset.univ (fun j => (e j : ℕ)) (Finset.mem_univ i), hvol]
      have hmul2 : p * (boxV * p ^ (k - 4)) = boxV * p ^ (k - 3) := by rw [hpow_step]; ring
      exact Nat.eq_of_mul_eq_mul_left hppos (hmul.trans hmul2.symm)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]; ring
  have hfacet_Z : ∀ i ∈ Z, ∏ j ∈ Finset.univ.erase i, (e j : ℕ) =
      (boxV / u i) * p ^ (k - 3) := by
    intro i hi
    have hri : r i = 0 := (Finset.mem_filter.1 hi).2
    have hei : (e i : ℕ) = u i := by simpa [hri] using he_eq i
    have hmul : u i * ∏ j ∈ Finset.univ.erase i, (e j : ℕ) = boxV * p ^ (k - 3) := by
      rw [← hei, Finset.mul_prod_erase Finset.univ (fun j => (e j : ℕ)) (Finset.mem_univ i), hvol]
    have hdvd : u i ∣ boxV := by
      rw [← hprod_u]; exact Finset.dvd_prod_of_mem u (Finset.mem_univ i)
    have hmul2 : u i * ((boxV / u i) * p ^ (k - 3)) = boxV * p ^ (k - 3) := by
      rw [← Nat.mul_assoc, Nat.mul_div_cancel' hdvd]
    exact Nat.eq_of_mul_eq_mul_left (hu_pos i) (hmul.trans hmul2.symm)
  have hge2_le12 := card_ge_two_le_twelve hu_pos hprod_u
  have htarget_split :
      boxS * p ^ (k - 3) + (k - 3) * boxV * p ^ (k - 4) =
        (boxS * p + ((k - 3) - A.card) * boxV) * p ^ (k - 4) + A.card * boxV * p ^ (k - 4) := by
    have hsub : ((k - 3) - A.card) + A.card = k - 3 := Nat.sub_add_cancel hA_le
    calc
      boxS * p ^ (k - 3) + (k - 3) * boxV * p ^ (k - 4)
          = boxS * (p * p ^ (k - 4)) + (((k - 3) - A.card) + A.card) * boxV * p ^ (k - 4) := by
            rw [hpow_step, hsub]
      _ = (boxS * p + ((k - 3) - A.card) * boxV) * p ^ (k - 4) + A.card * boxV * p ^ (k - 4) := by
            ring
  -- Helper: strict inequality closes both conjuncts immediately.
  have hstrict_done :
      boxS * p ^ (k - 3) + (k - 3) * boxV * p ^ (k - 4) < halfSurfaceArea e →
      boxS * p ^ (k - 3) + (k - 3) * boxV * p ^ (k - 4) ≤ halfSurfaceArea e ∧
        (halfSurfaceArea e = boxS * p ^ (k - 3) + (k - 3) * boxV * p ^ (k - 4) →
          (∀ i : Fin k, (e i : ℕ) = paddedEdge k p 3838 5656 6290 i) ∨
          (∀ i : Fin k, (e i : ℕ) = paddedEdge k p 4040 4921 6868 i)) :=
    fun hlt => ⟨le_of_lt hlt, fun heq => absurd heq (ne_of_gt hlt)⟩
  -- Case 1: Z.card ≥ 4 (strict inequality in both subcases).
  by_cases hZ4 : 4 ≤ Z.card
  · apply hstrict_done
    let Z1 : Finset (Fin k) := Z.filter (fun i => u i = 1)
    let Z2 : Finset (Fin k) := Z.filter (fun i => 2 ≤ u i)
    have hZ_part : Z1.card + Z2.card = Z.card := by
      have hdisj : Disjoint Z1 Z2 := Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega
      have hunion : Z1 ∪ Z2 = Z := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Z1, Z2]
        constructor
        · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
        · intro hi; have := hu_pos i; by_cases h1 : u i = 1 <;> [exact Or.inl ⟨hi, h1⟩; exact Or.inr ⟨hi, by omega⟩]
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hZ2B1_le12 : Z2.card + B1.card ≤ 12 := by
      have hdisj : Disjoint Z2 B1 :=
        Finset.disjoint_sdiff.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hsub : Z2 ∪ B1 ⊆ Finset.univ.filter (fun i => 2 ≤ u i) := by
        intro i hi
        simp only [Finset.mem_union, Finset.mem_filter, Z2, B1] at hi
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rcases hi with ⟨_, h⟩ | ⟨_, _, h⟩ <;> exact h
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_card hsub).trans hge2_le12
    have hZA_le : (∑ i ∈ Z, ∏ j ∈ Finset.univ.erase i, (e j : ℕ)) + A.card * boxV * p ^ (k - 4) ≤
        halfSurfaceArea e := by
      rw [← hfacet_A, ← Finset.sum_union hA_disj_Z.symm]
      unfold halfSurfaceArea
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    by_cases hZ1 : 1 ≤ Z1.card
    · -- Subcase 1a: at least one u_i = 1 in Z.
      have hD_le : (k - 3) - A.card ≤ 2 * Z1.card + 18 := by omega
      have hZ1_sum : Z1.card * boxV * p ^ (k - 3) ≤
          ∑ i ∈ Z, ∏ j ∈ Finset.univ.erase i, (e j : ℕ) := by
        have hconst : ∀ i ∈ Z1, ∏ j ∈ Finset.univ.erase i, (e j : ℕ) = boxV * p ^ (k - 3) := by
          intro i hi
          have hiZ : i ∈ Z := (Finset.mem_filter.1 hi).1
          have hu1 : u i = 1 := (Finset.mem_filter.1 hi).2
          rw [hfacet_Z i hiZ, hu1, Nat.div_one]
        calc
          Z1.card * boxV * p ^ (k - 3)
              = ∑ i ∈ Z1, ∏ j ∈ Finset.univ.erase i, (e j : ℕ) := by
                rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]; ring
          _ ≤ ∑ i ∈ Z, ∏ j ∈ Finset.univ.erase i, (e j : ℕ) :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      have hlin : boxS * p + ((k - 3) - A.card) * boxV < Z1.card * boxV * p :=
        case1a_margin_lt hZ1 hD_le hp3607
      rw [htarget_split]
      have hmul : (boxS * p + ((k - 3) - A.card) * boxV) * p ^ (k - 4) <
          Z1.card * boxV * p ^ (k - 3) := by
        calc
          (boxS * p + ((k - 3) - A.card) * boxV) * p ^ (k - 4)
              < (Z1.card * boxV * p) * p ^ (k - 4) := Nat.mul_lt_mul_of_pos_right hlin hpow4_pos
          _ = Z1.card * boxV * p ^ (k - 3) := by rw [hpow_step]; ring
      omega
    · -- Subcase 1b: Z1.card = 0, so Z.card + B1.card ≤ 12 and D ≤ 18; use 4-variable AM-GM.
      have hZ1_zero : Z1.card = 0 := by omega
      have hD_le18 : (k - 3) - A.card ≤ 18 := by omega
      obtain ⟨T4, hT4_sub, hT4_card⟩ := Finset.exists_subset_card_eq hZ4
      obtain ⟨x1, T3, hx1_not, hT4_eq', hT3_card⟩ := Finset.card_eq_succ.1 hT4_card
      obtain ⟨x2, x3, x4, h23, h24, h34, hT3_eq⟩ := Finset.card_eq_three.1 hT3_card
      have h12 : x1 ≠ x2 := fun h => hx1_not (by simp [hT3_eq, h])
      have h13 : x1 ≠ x3 := fun h => hx1_not (by simp [hT3_eq, h])
      have h14 : x1 ≠ x4 := fun h => hx1_not (by simp [hT3_eq, h])
      have hT4_eq : T4 = {x1, x2, x3, x4} := by rw [← hT4_eq', hT3_eq]
      let F1 := boxV / u x1
      let F2 := boxV / u x2
      let F3 := boxV / u x3
      let F4 := boxV / u x4
      have hu_dvd : ∀ i : Fin k, u i ∣ boxV := fun i =>
        hprod_u ▸ Finset.dvd_prod_of_mem u (Finset.mem_univ i)
      have hF1 : u x1 * F1 = boxV := Nat.mul_div_cancel' (hu_dvd x1)
      have hF2 : u x2 * F2 = boxV := Nat.mul_div_cancel' (hu_dvd x2)
      have hF3 : u x3 * F3 = boxV := Nat.mul_div_cancel' (hu_dvd x3)
      have hF4 : u x4 * F4 = boxV := Nat.mul_div_cancel' (hu_dvd x4)
      have hprod4_le : u x1 * u x2 * u x3 * u x4 ≤ boxV := by
        have hprod_T4 : ∏ i ∈ T4, u i = u x1 * (u x2 * (u x3 * u x4)) := by
          rw [hT4_eq]
          simp [Finset.prod_insert, h12, h13, h14, h23, h24, h34]
        have hle : ∏ i ∈ T4, u i ≤ boxV := by
          rw [← hprod_u]
          exact Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ T4) (fun i _ _ => hu_pos i)
        linarith
      have hS4_pow : 256 * boxV ^ 3 ≤ (F1 + F2 + F3 + F4) ^ 4 := by
        have h4 := amgm_four_nat F1 F2 F3 F4
        have hmul : (u x1 * u x2 * u x3 * u x4) * (256 * (F1 * F2 * F3 * F4)) =
            256 * boxV ^ 4 := by
          calc
            (u x1 * u x2 * u x3 * u x4) * (256 * (F1 * F2 * F3 * F4))
                = 256 * ((u x1 * F1) * (u x2 * F2) * (u x3 * F3) * (u x4 * F4)) := by ring
            _ = 256 * boxV ^ 4 := by rw [hF1, hF2, hF3, hF4]; ring
        have hstep : 256 * boxV ^ 4 ≤ boxV * (F1 + F2 + F3 + F4) ^ 4 := by
          calc
            256 * boxV ^ 4
                = (u x1 * u x2 * u x3 * u x4) * (256 * (F1 * F2 * F3 * F4)) := hmul.symm
            _ ≤ boxV * (256 * (F1 * F2 * F3 * F4)) := Nat.mul_le_mul_right _ hprod4_le
            _ ≤ boxV * (F1 + F2 + F3 + F4) ^ 4 := Nat.mul_le_mul_left _ h4
        have hstep' : boxV * (256 * boxV ^ 3) ≤ boxV * (F1 + F2 + F3 + F4) ^ 4 := by
          calc
            boxV * (256 * boxV ^ 3) = 256 * boxV ^ 4 := by ring
            _ ≤ boxV * (F1 + F2 + F3 + F4) ^ 4 := hstep
        exact Nat.le_of_mul_le_mul_left hstep' (by decide : 0 < boxV)
      have hnum_1b : (boxS * 3607 + 18 * boxV) ^ 4 < 256 * boxV ^ 3 * 3607 ^ 4 := by decide
      have hS4_3607 : boxS * 3607 + 18 * boxV < (F1 + F2 + F3 + F4) * 3607 := by
        by_contra! hle
        have hpow_le : ((F1 + F2 + F3 + F4) * 3607) ^ 4 ≤ (boxS * 3607 + 18 * boxV) ^ 4 :=
          Nat.pow_le_pow_left hle 4
        have hpow_ge : 256 * boxV ^ 3 * 3607 ^ 4 ≤ ((F1 + F2 + F3 + F4) * 3607) ^ 4 := by
          calc
            256 * boxV ^ 3 * 3607 ^ 4
                ≤ (F1 + F2 + F3 + F4) ^ 4 * 3607 ^ 4 := Nat.mul_le_mul_right _ hS4_pow
            _ = ((F1 + F2 + F3 + F4) * 3607) ^ 4 := by ring
        omega
      have hS4_p : boxS * p + ((k - 3) - A.card) * boxV < (F1 + F2 + F3 + F4) * p := by
        have h1 := scale_margin_lt hp3607 hS4_3607
        have h2 : ((k - 3) - A.card) * boxV ≤ 18 * boxV := Nat.mul_le_mul_right boxV hD_le18
        omega
      have hT4_sum : (F1 + F2 + F3 + F4) * p ^ (k - 3) ≤
          ∑ i ∈ Z, ∏ j ∈ Finset.univ.erase i, (e j : ℕ) := by
        calc
          (F1 + F2 + F3 + F4) * p ^ (k - 3)
              = ∑ i ∈ T4, ∏ j ∈ Finset.univ.erase i, (e j : ℕ) := by
                rw [Finset.sum_congr rfl (fun i hi => hfacet_Z i (hT4_sub hi)), hT4_eq]
                simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
                  h12, h13, h14, h23, h24, h34, or_self, not_false_eq_true, Finset.sum_singleton]
                change (F1 + F2 + F3 + F4) * p ^ (k - 3) =
                  F1 * p ^ (k - 3) + (F2 * p ^ (k - 3) + (F3 * p ^ (k - 3) + F4 * p ^ (k - 3)))
                ring
          _ ≤ ∑ i ∈ Z, ∏ j ∈ Finset.univ.erase i, (e j : ℕ) := Finset.sum_le_sum_of_subset hT4_sub
      rw [htarget_split]
      have hmul : (boxS * p + ((k - 3) - A.card) * boxV) * p ^ (k - 4) <
          (F1 + F2 + F3 + F4) * p ^ (k - 3) := by
        calc
          (boxS * p + ((k - 3) - A.card) * boxV) * p ^ (k - 4)
              < ((F1 + F2 + F3 + F4) * p) * p ^ (k - 4) := Nat.mul_lt_mul_of_pos_right hS4_p hpow4_pos
          _ = (F1 + F2 + F3 + F4) * p ^ (k - 3) := by rw [hpow_step]; ring
      omega
  -- Case 2: Z.card = 3, so B2 = ∅ and every i ∈ Zc has r i = 1.
  · have hZ3 : Z.card = 3 := by omega
    have hB2_zero : B2.card = 0 := by omega
    have hB2_empty : B2 = ∅ := Finset.card_eq_zero.1 hB2_zero
    have hD_B1 : (k - 3) - A.card = B1.card := by omega
    obtain ⟨x, y, z, hxy, hxz, hyz, hZeq⟩ := Finset.card_eq_three.1 hZ3
    let ux := u x
    let uy := u y
    let uz := u z
    let M := ∏ i ∈ B1, u i
    have hZc_AB1 : A ∪ B1 = Zc := by simpa [hB2_empty] using hZc_part
    have hM_Zc : ∏ i ∈ Zc, u i = M := by
      rw [← hZc_AB1, Finset.prod_union hAB1]
      have hA_one : ∏ i ∈ A, u i = 1 :=
        Finset.prod_eq_one fun i hi => (Finset.mem_filter.1 hi).2.2
      rw [hA_one, one_mul]
    have hprodZ : ux * uy * uz = ∏ i ∈ Z, u i := by
      rw [hZeq]; simp [Finset.prod_insert, hxy, hxz, hyz, Nat.mul_assoc, ux, uy, uz]
    have hprod_all : (ux * uy * uz) * M = boxV := by
      rw [hprodZ, ← hM_Zc, Nat.mul_comm]
      exact (Finset.prod_sdiff (f := u) (Finset.subset_univ Z)).trans hprod_u
    have hM_pos : 0 < M :=
      Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => Nat.ne_of_gt (hu_pos i))
    have hM_dvd : M ∣ boxV := ⟨ux * uy * uz, by rw [Nat.mul_comm]; exact hprod_all.symm⟩
    have hsumZ_eq : ∑ i ∈ Z, ∏ j ∈ Finset.univ.erase i, (e j : ℕ) =
        M * (ux * uy + uy * uz + uz * ux) * p ^ (k - 3) := by
      rw [Finset.sum_congr rfl hfacet_Z, hZeq]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hxy, hxz, hyz,
        or_self, not_false_eq_true, Finset.sum_singleton]
      have hdx : boxV / ux = uy * uz * M := by
        have : boxV = ux * (uy * uz * M) := by rw [← hprod_all]; ring
        rw [this, Nat.mul_div_cancel_left _ (hu_pos x)]
      have hdy : boxV / uy = ux * uz * M := by
        have : boxV = uy * (ux * uz * M) := by rw [← hprod_all]; ring
        rw [this, Nat.mul_div_cancel_left _ (hu_pos y)]
      have hdz : boxV / uz = ux * uy * M := by
        have : boxV = uz * (ux * uy * M) := by rw [← hprod_all]; ring
        rw [this, Nat.mul_div_cancel_left _ (hu_pos z)]
      change (boxV / ux) * p ^ (k - 3) + ((boxV / uy) * p ^ (k - 3) + (boxV / uz) * p ^ (k - 3)) = _
      rw [hdx, hdy, hdz]; ring
    have hfacet_B1 : ∑ i ∈ B1, ∏ j ∈ Finset.univ.erase i, (e j : ℕ) =
        (∑ i ∈ B1, boxV / u i) * p ^ (k - 4) := by
      have hterm : ∀ i ∈ B1, ∏ j ∈ Finset.univ.erase i, (e j : ℕ) = (boxV / u i) * p ^ (k - 4) := by
        intro i hi
        have hr1 : r i = 1 := (Finset.mem_filter.1 hi).2.1
        have hei : (e i : ℕ) = u i * p := by rw [he_eq i, hr1, pow_one]
        have hmul : (u i * p) * ∏ j ∈ Finset.univ.erase i, (e j : ℕ) = boxV * p ^ (k - 3) := by
          rw [← hei, Finset.mul_prod_erase Finset.univ (fun j => (e j : ℕ)) (Finset.mem_univ i), hvol]
        have hdvd : u i ∣ boxV := hprod_u ▸ Finset.dvd_prod_of_mem u (Finset.mem_univ i)
        have hmul2 : (u i * p) * ((boxV / u i) * p ^ (k - 4)) = boxV * p ^ (k - 3) := by
          calc
            (u i * p) * ((boxV / u i) * p ^ (k - 4))
                = (u i * (boxV / u i)) * (p * p ^ (k - 4)) := by ring
            _ = boxV * p ^ (k - 3) := by rw [Nat.mul_div_cancel' hdvd, hpow_step]
        exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (hu_pos i) hppos) (hmul.trans hmul2.symm)
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hH_exact : halfSurfaceArea e =
        (M * (ux * uy + uy * uz + uz * ux) * p + ∑ i ∈ B1, boxV / u i) * p ^ (k - 4) +
          A.card * boxV * p ^ (k - 4) := by
      unfold halfSurfaceArea
      have h1 := (Finset.sum_sdiff (f := fun i => ∏ j ∈ Finset.univ.erase i, (e j : ℕ))
        (Finset.subset_univ Z)).symm
      rw [h1]
      change (∑ i ∈ Zc, ∏ j ∈ Finset.univ.erase i, (e j : ℕ)) +
          ∑ i ∈ Z, ∏ j ∈ Finset.univ.erase i, (e j : ℕ) = _
      rw [← hZc_AB1, Finset.sum_union hAB1, hfacet_A, hfacet_B1, hsumZ_eq, hpow_step]
      ring
    -- Split by M = 1 vs M = 2 vs M ≥ 4 (note 3 ∤ boxV so M ≠ 3).
    by_cases hM1 : M = 1
    · -- Subcase 2a: M = 1, so B1 = ∅ and ux * uy * uz = boxV.
      have hB1_empty : B1 = ∅ := by
        by_contra hne
        obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hne
        have hge2 : 2 ≤ u i := (Finset.mem_filter.1 hi).2.2
        have hdvd : u i ∣ M := Finset.dvd_prod_of_mem u hi
        rw [hM1] at hdvd
        have := Nat.eq_one_of_dvd_one hdvd
        omega
      have hB1_zero : B1.card = 0 := by simp [hB1_empty]
      have hprod_xyz : ux * uy * uz = boxV := by simpa [hM1] using hprod_all
      have hH_M1 : halfSurfaceArea e =
          (ux * uy + uy * uz + uz * ux) * p ^ (k - 3) + (k - 3) * boxV * p ^ (k - 4) := by
        rw [hH_exact, hM1, one_mul, hB1_empty, Finset.sum_empty, add_zero]
        have hA_eq : A.card = k - 3 := by omega
        rw [hA_eq, hpow_step]; ring
      -- Helper for a sorted positive triple a ≤ b ≤ c of product boxV.
      have hperm : ∀ {a b c : ℕ}, 0 < a → 0 < b → 0 < c → a ≤ b → b ≤ c →
          a * b * c = boxV →
          boxS ≤ a * b + b * c + c * a ∧
            (a * b + b * c + c * a = boxS →
              (a = 3838 ∧ b = 5656 ∧ c = 6290) ∨ (a = 4040 ∧ b = 4921 ∧ c = 6868)) := by
        intro a b c ha hb _ hab hbc hv
        have := triple_surface_lower_and_exact ha hb hab hbc hv
        exact ⟨by linarith [this.1], fun heq => this.2 (by linarith)⟩
      -- Show e equals paddedEdge on matching sorted triple.
      have hmatch : ∀ {a b c : ℕ}, a ≤ b → b ≤ c →
          ∀ {i₀ i₁ i₂ : Fin k}, i₀ ≠ i₁ → i₀ ≠ i₂ → i₁ ≠ i₂ →
          (e i₀ : ℕ) = a → (e i₁ : ℕ) = b → (e i₂ : ℕ) = c →
          (∀ i : Fin k, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → (e i : ℕ) = p) →
          ∀ i : Fin k, (e i : ℕ) = paddedEdge k p a b c i := by
        intro a b c hab hbc i₀ i₁ i₂ h01 h02 h12 he0 he1 he2 herest
        obtain ⟨j₀, j₁, j₂, hj01, hj02, hj12, hp0, hp1, hp2, hprest⟩ :=
          paddedEdge_decomp (k := k) (p := p) (a := a) (b := b) (c := c) hk
        refine monotone_eq_of_card_le_eq (fun i j hij => he.2.1 hij)
          (paddedEdge_monotone hk hab hbc) fun v => ?_
        rw [card_le_of_three_and_const h01 h02 h12 he0 he1 he2 herest v,
          card_le_of_three_and_const hj01 hj02 hj12 hp0 hp1 hp2 hprest v]
      have hex_e : ∀ i ∈ Z, (e i : ℕ) = u i := fun i hi => by
        simpa [(Finset.mem_filter.1 hi).2] using he_eq i
      have hex_rest : ∀ i : Fin k, i ≠ x → i ≠ y → i ≠ z → (e i : ℕ) = p := by
        intro i hix hiy hiz
        have hiZc : i ∈ Zc := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, by simp [hZeq, hix, hiy, hiz]⟩
        have hiA : i ∈ A := by
          rw [← hZc_AB1, hB1_empty, Finset.union_empty] at hiZc
          exact hiZc
        obtain ⟨_, hr1, hu1⟩ := Finset.mem_filter.1 hiA
        rw [he_eq i, hu1, hr1, one_mul, pow_one]
      have hux_e : (e x : ℕ) = ux := hex_e x (by simp [hZeq])
      have huy_e : (e y : ℕ) = uy := hex_e y (by simp [hZeq])
      have huz_e : (e z : ℕ) = uz := hex_e z (by simp [hZeq])
      have hclose_perm : ∀ {i₀ i₁ i₂ : Fin k}, i₀ ≠ i₁ → i₀ ≠ i₂ → i₁ ≠ i₂ →
          (∀ i : Fin k, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → (e i : ℕ) = p) →
          (e i₀ : ℕ) ≤ (e i₁ : ℕ) → (e i₁ : ℕ) ≤ (e i₂ : ℕ) →
          (e i₀ : ℕ) * (e i₁ : ℕ) * (e i₂ : ℕ) = boxV →
          (e i₀ : ℕ) * (e i₁ : ℕ) + (e i₁ : ℕ) * (e i₂ : ℕ) + (e i₂ : ℕ) * (e i₀ : ℕ) =
            ux * uy + uy * uz + uz * ux →
          boxS * p ^ (k - 3) + (k - 3) * boxV * p ^ (k - 4) ≤ halfSurfaceArea e ∧
            (halfSurfaceArea e = boxS * p ^ (k - 3) + (k - 3) * boxV * p ^ (k - 4) →
              (∀ i : Fin k, (e i : ℕ) = paddedEdge k p 3838 5656 6290 i) ∨
              (∀ i : Fin k, (e i : ℕ) = paddedEdge k p 4040 4921 6868 i)) := by
        intro i₀ i₁ i₂ h01 h02 h12 hrest hle01 hle12 hpr hsm
        obtain ⟨hge, hex⟩ := hperm (he.1 i₀) (he.1 i₁) (he.1 i₂) hle01 hle12 hpr
        rw [hH_M1]
        refine ⟨Nat.add_le_add_right (Nat.mul_le_mul_right _ (hsm ▸ hge)) _, fun heq => ?_⟩
        have hmul_eq : (ux * uy + uy * uz + uz * ux) * p ^ (k - 3) = boxS * p ^ (k - 3) := by omega
        have hs_eq : ux * uy + uy * uz + uz * ux = boxS :=
          Nat.eq_of_mul_eq_mul_right (pow_pos hppos (k - 3)) hmul_eq
        rcases hex (hsm.trans hs_eq) with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
        · exact Or.inl (hmatch (by decide) (by decide) h01 h02 h12 ha hb hc hrest)
        · exact Or.inr (hmatch (by decide) (by decide) h01 h02 h12 ha hb hc hrest)
      rcases le_total ux uy with h1 | h1
      · rcases le_total uy uz with h2 | h2
        · exact hclose_perm hxy hxz hyz hex_rest (by omega) (by omega)
            (by rw [hux_e, huy_e, huz_e]; exact hprod_xyz) (by rw [hux_e, huy_e, huz_e])
        · rcases le_total ux uz with h3 | h3
          · exact hclose_perm hxz hxy hyz.symm (fun i a b c => hex_rest i a c b) (by omega) (by omega)
              (by rw [hux_e, huy_e, huz_e, ← hprod_xyz]; ring) (by rw [hux_e, huy_e, huz_e]; ring)
          · exact hclose_perm hxz.symm hyz.symm hxy (fun i a b c => hex_rest i b c a) (by omega) (by omega)
              (by rw [hux_e, huy_e, huz_e, ← hprod_xyz]; ring) (by rw [hux_e, huy_e, huz_e]; ring)
      · rcases le_total ux uz with h2 | h2
        · exact hclose_perm hxy.symm hyz hxz (fun i a b c => hex_rest i b a c) (by omega) (by omega)
            (by rw [hux_e, huy_e, huz_e, ← hprod_xyz]; ring) (by rw [hux_e, huy_e, huz_e]; ring)
        · rcases le_total uy uz with h3 | h3
          · exact hclose_perm hyz hxy.symm hxz.symm (fun i a b c => hex_rest i c a b) (by omega) (by omega)
              (by rw [hux_e, huy_e, huz_e, ← hprod_xyz]; ring) (by rw [hux_e, huy_e, huz_e]; ring)
          · exact hclose_perm hyz.symm hxz.symm hxy.symm (fun i a b c => hex_rest i c b a) (by omega) (by omega)
              (by rw [hux_e, huy_e, huz_e, ← hprod_xyz]; ring) (by rw [hux_e, huy_e, huz_e]; ring)
    · -- M ≥ 2: strict inequality in both M = 2 and M ≥ 4!
      apply hstrict_done
      rw [htarget_split, hH_exact, hD_B1]
      suffices hcore :
          boxS * p + B1.card * boxV <
            M * (ux * uy + uy * uz + uz * ux) * p + ∑ i ∈ B1, boxV / u i by
        have hmul := Nat.mul_lt_mul_of_pos_right hcore hpow4_pos
        omega
      by_cases hM2 : M = 2
      · -- Subcase 2b: M = 2, so B1 is a singleton with u = 2, and ux*uy*uz = boxV / 2.
        have hB1_card1 : B1.card = 1 := by
          have hge1 : 1 ≤ B1.card := by
            by_contra h0
            have hE : B1 = ∅ := Finset.card_eq_zero.1 (by omega)
            have : M = 1 := by simp [M, hE]
            omega
          have hle1 : B1.card ≤ 1 := by
            by_contra! hge2
            have hpow2 : 2 ^ B1.card ≤ M := by
              calc
                2 ^ B1.card = ∏ _i ∈ B1, 2 := by rw [Finset.prod_const]
                _ ≤ ∏ i ∈ B1, u i := Finset.prod_le_prod (fun i hi => (Finset.mem_filter.1 hi).2.2)
            have h4 : 4 ≤ 2 ^ B1.card := by
              have := Nat.pow_le_pow_right (by decide : 0 < 2) hge2
              omega
            omega
          omega
        obtain ⟨j0, hB1_eq⟩ := Finset.card_eq_one.1 hB1_card1
        have huj0 : u j0 = 2 := by simpa [M, hB1_eq] using hM2
        have hsum_B1 : ∑ i ∈ B1, boxV / u i = boxV / 2 := by simp [hB1_eq, huj0]
        have hprod_half : ux * uy * uz = boxV / 2 := by
          have h2 : (ux * uy * uz) * 2 = boxV := by simpa [hM2] using hprod_all
          omega
        have hhalf_lb : 50192354 ≤ ux * uy + uy * uz + uz * ux := by
          have hperm2 : ∀ {a b c : ℕ}, 0 < a → 0 < b → 0 < c → a ≤ b → b ≤ c →
              a * b * c = boxV / 2 → 50192354 ≤ a * b + b * c + c * a := by
            intro a b c ha hb _ hab hbc hv
            have := triple_half_boxV_lower_bound ha hb hab hbc hv
            linarith
          have hux := hu_pos x; have huy := hu_pos y; have huz := hu_pos z
          rcases le_total ux uy with h1 | h1
          · rcases le_total uy uz with h2 | h2
            · exact hperm2 hux huy huz h1 h2 hprod_half
            · rcases le_total ux uz with h3 | h3
              · have := hperm2 hux huz huy h3 h2 (by linarith); linarith
              · have := hperm2 huz hux huy h3 h1 (by linarith); linarith
          · rcases le_total ux uz with h2 | h2
            · have := hperm2 huy hux huz h1 h2 (by linarith); linarith
            · rcases le_total uy uz with h3 | h3
              · have := hperm2 huy huz hux h3 h2 (by linarith); linarith
              · have := hperm2 huz huy hux h3 h1 (by linarith); linarith
        rw [hB1_card1, one_mul, hsum_B1, hM2]
        have hT : 100384708 ≤ 2 * (ux * uy + uy * uz + uz * ux) := by omega
        exact case2b_margin_lt hT hp3607
      · -- Subcase 2c: M ≥ 4 (since 3 ∤ boxV).
        have hM3 : M ≠ 3 := by
          intro h3; rw [h3] at hM_dvd
          have : ¬ (3 ∣ boxV) := by decide
          exact this hM_dvd
        have hM4 : 4 ≤ M := by omega
        have hpen_bound : B1.card * boxV ≤ penBoxV M + ∑ i ∈ B1, boxV / u i := by
          have hle_each : ∀ i ∈ B1, boxV / u i ≤ boxV := fun i _ => Nat.div_le_self boxV (u i)
          have hadd : (∑ i ∈ B1, (boxV - boxV / u i)) + ∑ i ∈ B1, boxV / u i = B1.card * boxV := by
            rw [← Finset.sum_add_distrib]
            have hcongr : ∀ i ∈ B1, (boxV - boxV / u i) + boxV / u i = boxV :=
              fun i hi => Nat.sub_add_cancel (hle_each i hi)
            rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
          have hpen : ∑ i ∈ B1, (boxV - boxV / u i) ≤ penBoxV M :=
            sum_sub_div_le_penBoxV B1 u (fun i _ => hu_pos i) hM_dvd
          omega
        let T := M * (ux * uy + uy * uz + uz * ux)
        have hamgm_cube : 27 * M * boxV ^ 2 ≤ T ^ 3 := by
          have hamgm := amgm_three_nat (ux * uy) (uy * uz) (uz * ux)
          calc
            27 * M * boxV ^ 2
                = 27 * M * ((ux * uy * uz) * M) ^ 2 := by rw [hprod_all]
            _ = M ^ 3 * (27 * (ux * uy * (uy * uz) * (uz * ux))) := by ring
            _ ≤ M ^ 3 * (ux * uy + uy * uz + uz * ux) ^ 3 := Nat.mul_le_mul_left _ hamgm
            _ = T ^ 3 := by ring
        have hcube_strict : (boxS * 3607 + penBoxV M) ^ 3 < 27 * M * boxV ^ 2 * 3607 ^ 3 := by
          by_cases hM200 : M < 200
          · have hmem : M ∈ smallDivs200 := by
              rw [← smallDivs200_complete, List.mem_filter]
              exact ⟨List.mem_range.mpr hM200,
                decide_eq_true ⟨hM4, Nat.mod_eq_zero_of_dvd hM_dvd⟩⟩
            exact of_decide_eq_true (List.all_eq_true.1 smallDivs200_amgm_check M hmem)
          · have hMge200 : 200 ≤ M := not_lt.1 hM200
            have hpen_le : penBoxV M ≤ penBoxV boxV := by
              rcases hM_dvd with ⟨w, hw⟩
              have hw_ne : w ≠ 0 := by
                intro hw0; rw [hw0, mul_zero] at hw; exact absurd hw (by decide)
              have hpm := penBoxV_mul (Nat.ne_of_gt hM_pos) hw_ne (hw ▸ dvd_refl boxV)
              rw [← hw] at hpm
              omega
            have hnum200 : (boxS * 3607 + penBoxV boxV) ^ 3 < 27 * 200 * boxV ^ 2 * 3607 ^ 3 := by
              decide
            have h1 : (boxS * 3607 + penBoxV M) ^ 3 ≤ (boxS * 3607 + penBoxV boxV) ^ 3 :=
              Nat.pow_le_pow_left (by omega) 3
            have h2 : 27 * 200 * boxV ^ 2 * 3607 ^ 3 ≤ 27 * M * boxV ^ 2 * 3607 ^ 3 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 27 hMge200))
            omega
        have hT_3607 : boxS * 3607 + penBoxV M < T * 3607 := by
          by_contra! hle
          have hpow_le : (T * 3607) ^ 3 ≤ (boxS * 3607 + penBoxV M) ^ 3 :=
            Nat.pow_le_pow_left hle 3
          have hpow_ge : 27 * M * boxV ^ 2 * 3607 ^ 3 ≤ (T * 3607) ^ 3 := by
            calc
              27 * M * boxV ^ 2 * 3607 ^ 3 ≤ T ^ 3 * 3607 ^ 3 := Nat.mul_le_mul_right _ hamgm_cube
              _ = (T * 3607) ^ 3 := by ring
          omega
        have hT_p : boxS * p + penBoxV M < M * (ux * uy + uy * uz + uz * ux) * p :=
          scale_margin_lt hp3607 hT_3607
        omega

private lemma paddedEdge_last {k p a b c : ℕ} (hk : 4 ≤ k) (hpc : p ≤ c) :
    paddedEdge k p a b c (k - 1) = c := by
  unfold paddedEdge
  split_ifs <;> omega

private lemma paddedEdge_zero {k p a b c : ℕ} (hpa : a < p) :
    paddedEdge k p a b c 0 = a := by
  unfold paddedEdge
  have hnot : ¬ p ≤ a := not_le.2 hpa
  simp only [hnot, ↓reduceIte]
  split_ifs <;> rfl

/-- Sharp prime-padding cutoff in every dimension `k ≥ 4`: for every prime `p`, the sorted
tuples `d₁, d₂` obtained by inserting `k - 3` copies of `p` into `boxD1` and `boxD2` are distinct,
each minimizes `halfSurfaceArea` at volume `boxV * p^(k - 3)` if and only if `3607 ≤ p`, and
whenever `3607 ≤ p` they are the unique two minimizers. -/
theorem padded_boxes_minimal_iff_ge_3607 :
    ∀ k p : ℕ, 4 ≤ k → p.Prime →
      ∃ d₁ d₂ : SideTuple (boxV * p ^ (k - 3)) k,
        (∀ i : Fin k, (d₁ i : ℕ) = paddedEdge k p 3838 5656 6290 i) ∧
        (∀ i : Fin k, (d₂ i : ℕ) = paddedEdge k p 4040 4921 6868 i) ∧
        d₁ ≠ d₂ ∧
        (IsMinimizer d₁ ↔ 3607 ≤ p) ∧
        (IsMinimizer d₂ ↔ 3607 ≤ p) ∧
        (3607 ≤ p → ∀ d : SideTuple (boxV * p ^ (k - 3)) k, IsMinimizer d ↔ d = d₁ ∨ d = d₂) := by
  intro k p hk hp
  have hp1 : 1 ≤ p := hp.pos
  let d₁ := sortedPadTuple hk hp1 3838 5656 6290 (by decide) (by decide) (by decide)
  let d₂ := sortedPadTuple hk hp1 4040 4921 6868 (by decide) (by decide) (by decide)
  have hd1_val : ∀ i : Fin k, (d₁ i : ℕ) = paddedEdge k p 3838 5656 6290 i := fun _ => rfl
  have hd2_val : ∀ i : Fin k, (d₂ i : ℕ) = paddedEdge k p 4040 4921 6868 i := fun _ => rfl
  have hd1_adm : IsAdmissible d₁ :=
    sortedPadTuple_admissible hk hp1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hd2_adm : IsAdmissible d₂ :=
    sortedPadTuple_admissible hk hp1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hA1 : halfSurfaceArea d₁ = boxS * p ^ (k - 3) + (k - 3) * boxV * p ^ (k - 4) :=
    sortedPadTuple_halfSurface hk hp1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hA2 : halfSurfaceArea d₂ = boxS * p ^ (k - 3) + (k - 3) * boxV * p ^ (k - 4) :=
    sortedPadTuple_halfSurface hk hp1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hne : d₁ ≠ d₂ := by
    intro heq
    by_cases hp6290 : p ≤ 6290
    · have hlast := congrArg (fun f => (f ⟨k - 1, by omega⟩ : ℕ)) heq
      rw [hd1_val, hd2_val, paddedEdge_last hk hp6290, paddedEdge_last hk (by omega)] at hlast
      omega
    · have hfirst := congrArg (fun f => (f ⟨0, by omega⟩ : ℕ)) heq
      rw [hd1_val, hd2_val, paddedEdge_zero (by omega), paddedEdge_zero (by omega)] at hfirst
      omega
  have hiff1 : IsMinimizer d₁ ↔ 3607 ≤ p := by
    constructor
    · intro hmin
      by_contra! hlt
      have hple : p ≤ 3600 := prime_le_3600_of_lt_3607 hp hlt
      obtain ⟨c, hc_adm, hc_lt⟩ := exists_competitor_lt_of_le_3600 hk hp1 hple
      have hle := hmin.2 c hc_adm
      rw [hA1] at hle
      omega
    · intro hp3607
      exact ⟨hd1_adm, fun e he => hA1 ▸ (pad_surface_sharp_bound hk hp hp3607 e he).1⟩
  have hiff2 : IsMinimizer d₂ ↔ 3607 ≤ p := by
    constructor
    · intro hmin
      by_contra! hlt
      have hple : p ≤ 3600 := prime_le_3600_of_lt_3607 hp hlt
      obtain ⟨c, hc_adm, hc_lt⟩ := exists_competitor_lt_of_le_3600 hk hp1 hple
      have hle := hmin.2 c hc_adm
      rw [hA2] at hle
      omega
    · intro hp3607
      exact ⟨hd2_adm, fun e he => hA2 ▸ (pad_surface_sharp_bound hk hp hp3607 e he).1⟩
  refine ⟨d₁, d₂, hd1_val, hd2_val, hne, hiff1, hiff2, fun hp3607 d => ?_⟩
  constructor
  · intro hd
    have h1 := hiff1.2 hp3607
    have hle : halfSurfaceArea d ≤ boxS * p ^ (k - 3) + (k - 3) * boxV * p ^ (k - 4) :=
      hA1 ▸ hd.2 d₁ h1.1
    obtain ⟨hge, hex⟩ := pad_surface_sharp_bound hk hp hp3607 d hd.1
    rcases hex (le_antisymm hle hge) with h | h
    · exact Or.inl (funext fun i => Fin.ext ((h i).trans (hd1_val i).symm))
    · exact Or.inr (funext fun i => Fin.ext ((h i).trans (hd2_val i).symm))
  · rintro (rfl | rfl)
    · exact hiff1.2 hp3607
    · exact hiff2.2 hp3607

end IntegralBoxUniqueness
