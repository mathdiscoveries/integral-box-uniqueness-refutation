/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IntegralBoxUniqueness.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Three-Dimensional Counterexample and Prime-Cube Family (`IntegralBoxUniqueness.DimThree`)

Certifies the explicit 3-dimensional non-uniqueness counterexample at `boxV = 136541609120`
with `boxD1 = (3838, 5656, 6290)` and `boxD2 = (4040, 4921, 6868)` (both attaining
`halfSurfaceArea = boxS = 81424988`), proving `not_minimum_surface_box_unique`,
`counterexample_dim_three`, and the infinite prime-cube scaling family
`counterexample_dim_three_prime_scale`.
-/

@[expose] public section

namespace IntegralBoxUniqueness

set_option maxRecDepth 50000
set_option maxHeartbeats 0

/-- All divisors of `boxV = 136541609120` strictly below `9100`. -/
private def smallDivs : List ℕ :=
  [1, 2, 4, 5, 7, 8, 10, 14, 16, 17, 19, 20, 28, 32, 34, 35,
   37, 38, 40, 56, 68, 70, 74, 76, 80, 85, 95, 101, 112, 119, 133, 136,
   140, 148, 152, 160, 170, 185, 190, 202, 224, 238, 259, 266, 272, 280, 296, 304,
   323, 340, 370, 380, 404, 476, 505, 518, 532, 544, 560, 592, 595, 608, 629, 646,
   665, 680, 703, 707, 740, 760, 808, 952, 1010, 1036, 1064, 1120, 1184, 1190, 1258, 1292,
   1295, 1330, 1360, 1406, 1414, 1480, 1520, 1615, 1616, 1717, 1904, 1919, 2020, 2072, 2128, 2261,
   2380, 2516, 2584, 2590, 2660, 2720, 2812, 2828, 2960, 3040, 3145, 3230, 3232, 3434, 3515, 3535,
   3737, 3808, 3838, 4040, 4144, 4256, 4403, 4522, 4760, 4921, 5032, 5168, 5180, 5320, 5624, 5656,
   5920, 6290, 6460, 6868, 7030, 7070, 7474, 7676, 8080, 8288, 8585, 8806, 9044]

private theorem smallDivs_complete :
    ((List.range 9100).filter fun x => decide (boxV % x = 0)) = smallDivs := by
  decide +kernel

private lemma smallDivs_pairwise : smallDivs.Pairwise (· ≤ ·) := by
  rw [← smallDivs_complete]
  exact ((List.pairwise_lt_range.filter _).imp Nat.le_of_lt)

/-- Single reflective checker over a sorted divisor list `L` of `V`: certifies that every sorted
triple `(a, b, c)` with `a, b ∈ L`, `a ≤ b ≤ c`, `a * b * c = V` has half-surface strictly above
`target`, except possibly pairs accepted by `isExcept` attaining equality `target`. -/
private def checkSortedPairs (V target : ℕ) (isExcept : ℕ → ℕ → Bool) : List ℕ → Bool
  | [] => true
  | a :: rest =>
    (a :: rest).all (fun b =>
      if V % (a * b) ≠ 0 then true
      else
        let c := V / (a * b)
        if c < b then true
        else
          let h := a * b + (a + b) * c
          decide (target < h) || (decide (h = target) && isExcept a b))
      && checkSortedPairs V target isExcept rest

private lemma checkSortedPairs_sound {V target : ℕ} {isExcept : ℕ → ℕ → Bool}
    {L : List ℕ} (hcheck : checkSortedPairs V target isExcept L = true)
    (hsorted : L.Pairwise (· ≤ ·))
    {a b : ℕ} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≤ b)
    (hdvd : a * b ∣ V) (hbc : b ≤ V / (a * b)) :
    target < a * b + (a + b) * (V / (a * b)) ∨
      (a * b + (a + b) * (V / (a * b)) = target ∧ isExcept a b = true) := by
  induction L with
  | nil => cases ha
  | cons x rest ih =>
    simp only [checkSortedPairs, Bool.and_eq_true] at hcheck
    rcases List.pairwise_cons.1 hsorted with ⟨hxle, hrest⟩
    by_cases hax : a = x
    · subst hax
      have hbody := List.all_eq_true.1 hcheck.1 b hb
      have hmod : V % (a * b) = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hnotlt : ¬ V / (a * b) < b := not_lt.2 hbc
      simp only [hmod, ne_eq, not_true_eq_false, ↓reduceIte, hnotlt, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq] at hbody
      exact hbody
    · have ha_rest : a ∈ rest := (List.mem_cons.1 ha).resolve_left hax
      have hxa : x ≤ a := hxle a ha_rest
      have hbx : b ≠ x := fun h => hax (le_antisymm (h ▸ hab) hxa)
      have hb_rest : b ∈ rest := (List.mem_cons.1 hb).resolve_left hbx
      exact ih hcheck.2 hrest ha_rest hb_rest

private theorem pair_check_exact :
    checkSortedPairs boxV boxS
      (fun a b => (a == 3838 && b == 5656) || (a == 4040 && b == 4921)) smallDivs = true := by
  decide +kernel

private lemma mem_smallDivs {x : ℕ} (hx : x < 9100) (hd : x ∣ boxV) : x ∈ smallDivs := by
  rw [← smallDivs_complete, List.mem_filter]
  exact ⟨List.mem_range.mpr hx, decide_eq_true (Nat.mod_eq_zero_of_dvd hd)⟩

/-- All divisors of `boxV / 2 = 68270804560` strictly below `7085`. -/
private def smallDivsHalf : List ℕ :=
  [1, 2, 4, 5, 7, 8, 10, 14, 16, 17, 19, 20, 28, 34, 35, 37,
   38, 40, 56, 68, 70, 74, 76, 80, 85, 95, 101, 112, 119, 133, 136, 140,
   148, 152, 170, 185, 190, 202, 238, 259, 266, 272, 280, 296, 304, 323, 340, 370,
   380, 404, 476, 505, 518, 532, 560, 592, 595, 629, 646, 665, 680, 703, 707, 740,
   760, 808, 952, 1010, 1036, 1064, 1190, 1258, 1292, 1295, 1330, 1360, 1406, 1414, 1480, 1520,
   1615, 1616, 1717, 1904, 1919, 2020, 2072, 2128, 2261, 2380, 2516, 2584, 2590, 2660, 2812, 2828,
   2960, 3145, 3230, 3434, 3515, 3535, 3737, 3838, 4040, 4144, 4403, 4522, 4760, 4921, 5032, 5168,
   5180, 5320, 5624, 5656, 6290, 6460, 6868, 7030, 7070]

private theorem smallDivsHalf_complete :
    ((List.range 7085).filter fun x => decide ((boxV / 2) % x = 0)) = smallDivsHalf := by
  decide +kernel

private lemma smallDivsHalf_pairwise : smallDivsHalf.Pairwise (· ≤ ·) := by
  rw [← smallDivsHalf_complete]
  exact ((List.pairwise_lt_range.filter _).imp Nat.le_of_lt)

private theorem pair_check_half :
    checkSortedPairs (boxV / 2) 50192353 (fun _ _ => false) smallDivsHalf = true := by
  decide +kernel

private lemma mem_smallDivsHalf {x : ℕ} (hx : x < 7085) (hd : x ∣ boxV / 2) : x ∈ smallDivsHalf := by
  rw [← smallDivsHalf_complete, List.mem_filter]
  exact ⟨List.mem_range.mpr hx, decide_eq_true (Nat.mod_eq_zero_of_dvd hd)⟩

/-- Explicit 3-dimensional half-surface formula `d₀ d₁ + (d₀ + d₁) d₂`. -/
lemma surface_three {n : ℕ} (d : SideTuple n 3) :
    halfSurfaceArea d = (d 0 : ℕ) * (d 1 : ℕ) + ((d 0 : ℕ) + (d 1 : ℕ)) * (d 2 : ℕ) := by
  unfold halfSurfaceArea
  rw [Fin.sum_univ_three,
    show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide,
    show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide,
    show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide]
  simp [Finset.prod_insert, show (1 : Fin 3) ≠ 2 by decide,
    show (0 : Fin 3) ≠ 2 by decide]
  ring

/-- Any sorted triple of positive integers with product `boxV` has half-surface at least `boxS`,
and equality holds only for `(3838, 5656, 6290)` or `(4040, 4921, 6868)`. -/
theorem triple_surface_lower_and_exact {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≤ b) (hbc : b ≤ c) (hv : a * b * c = boxV) :
    boxS ≤ a * b + (a + b) * c ∧
      (a * b + (a + b) * c = boxS →
        (a = 3838 ∧ b = 5656 ∧ c = 6290) ∨ (a = 4040 ∧ b = 4921 ∧ c = 6868)) := by
  have habpos : 0 < a * b := Nat.mul_pos ha hb
  by_cases hgt : boxS < a * b + (a + b) * c
  · exact ⟨le_of_lt hgt, fun heq => by omega⟩
  · have hle : a * b + (a + b) * c ≤ boxS := not_lt.1 hgt
    have hbb : b * b ≤ a * b + (a + b) * c := by
      calc
        b * b ≤ b * c := Nat.mul_le_mul_left b hbc
        _ ≤ a * b + (a + b) * c := by rw [Nat.add_mul]; omega
    have hsmall : b < 9100 := by
      by_contra! hlarge
      have hh : 9100 * 9100 ≤ b * b := Nat.mul_le_mul hlarge hlarge
      change a * b + (a + b) * c ≤ 81424988 at hle
      omega
    have had : a ∣ boxV := ⟨b * c, by simpa [Nat.mul_assoc] using hv.symm⟩
    have hbd : b ∣ boxV := ⟨a * c, by simpa [Nat.mul_assoc, Nat.mul_left_comm] using hv.symm⟩
    have habd : a * b ∣ boxV := ⟨c, hv.symm⟩
    have hc_eq : boxV / (a * b) = c := by rw [← hv, Nat.mul_div_cancel_left c habpos]
    have hres := checkSortedPairs_sound pair_check_exact smallDivs_pairwise
      (mem_smallDivs (hab.trans_lt hsmall) had) (mem_smallDivs hsmall hbd) hab habd
      (hc_eq ▸ hbc)
    rw [hc_eq] at hres
    rcases hres with hstrict | ⟨heqS, hexcept⟩
    · omega
    · refine ⟨le_of_eq heqS.symm, fun _ => ?_⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hexcept
      rcases hexcept with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left
        exact ⟨rfl, rfl, by change 3838 * 5656 * c = 136541609120 at hv; omega⟩
      · right
        exact ⟨rfl, rfl, by change 4040 * 4921 * c = 136541609120 at hv; omega⟩

/-- Any sorted triple of positive integers with product `boxV` has half-surface at least `boxS`. -/
theorem triple_surface_lower_bound {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≤ b) (hbc : b ≤ c) (hv : a * b * c = boxV) :
    boxS ≤ a * b + (a + b) * c :=
  (triple_surface_lower_and_exact ha hb hab hbc hv).1

/-- Any sorted triple of positive integers with product `boxV / 2 = 68270804560` has half-surface
at least `50192354` (attained at `(3838, 4040, 4403)`). -/
theorem triple_half_boxV_lower_bound {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≤ b) (hbc : b ≤ c) (hv : a * b * c = boxV / 2) :
    50192354 ≤ a * b + (a + b) * c := by
  have habpos : 0 < a * b := Nat.mul_pos ha hb
  by_contra! hbad
  have hbb : b * b ≤ a * b + (a + b) * c := by
    calc
      b * b ≤ b * c := Nat.mul_le_mul_left b hbc
      _ ≤ a * b + (a + b) * c := by rw [Nat.add_mul]; omega
  have hsmall : b < 7085 := by
    by_contra! hlarge
    have hh : 7085 * 7085 ≤ b * b := Nat.mul_le_mul hlarge hlarge
    omega
  have had : a ∣ boxV / 2 := ⟨b * c, by simpa [Nat.mul_assoc] using hv.symm⟩
  have hbd : b ∣ boxV / 2 := ⟨a * c, by simpa [Nat.mul_assoc, Nat.mul_left_comm] using hv.symm⟩
  have habd : a * b ∣ boxV / 2 := ⟨c, hv.symm⟩
  have hc_eq : (boxV / 2) / (a * b) = c := by rw [← hv, Nat.mul_div_cancel_left c habpos]
  have hres := checkSortedPairs_sound pair_check_half smallDivsHalf_pairwise
    (mem_smallDivsHalf (hab.trans_lt hsmall) had) (mem_smallDivsHalf hsmall hbd) hab habd
    (hc_eq ▸ hbc)
  rw [hc_eq] at hres
  rcases hres with hstrict | ⟨_, hfalse⟩
  · omega
  · cases hfalse

/-- Any admissible 3-dimensional box of volume `boxV` has `halfSurfaceArea ≥ boxS`. -/
theorem surface_lower_bound (d : SideTuple boxV 3) (hd : IsAdmissible d) :
    boxS ≤ halfSurfaceArea d := by
  rw [surface_three]
  exact triple_surface_lower_bound (hd.1 0) (hd.1 1)
    (hd.2.1 (show (0 : Fin 3) ≤ 1 by decide))
    (hd.2.1 (show (1 : Fin 3) ≤ 2 by decide))
    (by simpa [Fin.prod_univ_three, Nat.mul_assoc] using hd.2.2)

/-- Explicit 3-dimensional counterexample at volume `boxV = 136541609120`: `boxD1` and `boxD2`
are distinct minimizers, each attaining `halfSurfaceArea = boxS = 81424988`. -/
theorem counterexample_dim_three :
    boxD1 ≠ boxD2 ∧ IsMinimizer boxD1 ∧ IsMinimizer boxD2 ∧
      halfSurfaceArea boxD1 = boxS ∧ halfSurfaceArea boxD2 = boxS := by
  have hA1 : halfSurfaceArea boxD1 = boxS := by decide +kernel
  have hA2 : halfSurfaceArea boxD2 = boxS := by decide +kernel
  have h1 : IsMinimizer boxD1 :=
    ⟨by decide +kernel, fun e he => hA1 ▸ surface_lower_bound e he⟩
  have h2 : IsMinimizer boxD2 :=
    ⟨by decide +kernel, fun e he => hA2 ▸ surface_lower_bound e he⟩
  exact ⟨by decide +kernel, h1, h2, hA1, hA2⟩

/-- Exact minimizer set at volume `boxV = 136541609120` in dimension `k = 3`: `boxD1` and
`boxD2` are distinct and are the only two minimizers in `SideTuple boxV 3`. -/
theorem counterexample_dim_three_exact_minimizers :
    boxD1 ≠ boxD2 ∧ ∀ d : SideTuple boxV 3, IsMinimizer d ↔ d = boxD1 ∨ d = boxD2 := by
  obtain ⟨hne, h1, h2, hA1, _⟩ := counterexample_dim_three
  refine ⟨hne, fun d => ⟨fun hd => ?_, fun h => h.elim (· ▸ h1) (· ▸ h2)⟩⟩
  have hle : halfSurfaceArea d ≤ boxS := hA1 ▸ hd.2 boxD1 h1.1
  have hge : boxS ≤ halfSurfaceArea d := surface_lower_bound d hd.1
  have heq : halfSurfaceArea d = boxS := le_antisymm hle hge
  rw [surface_three] at heq
  have hex := (triple_surface_lower_and_exact (hd.1.1 0) (hd.1.1 1)
    (hd.1.2.1 (show (0 : Fin 3) ≤ 1 by decide))
    (hd.1.2.1 (show (1 : Fin 3) ≤ 2 by decide))
    (by simpa [Fin.prod_univ_three, Nat.mul_assoc] using hd.1.2.2)).2 heq
  rcases hex with ⟨h0, h1', h2'⟩ | ⟨h0, h1', h2'⟩
  · left
    funext i
    fin_cases i
    · exact Fin.ext h0
    · exact Fin.ext h1'
    · exact Fin.ext h2'
  · right
    funext i
    fin_cases i
    · exact Fin.ext h0
    · exact Fin.ext h1'
    · exact Fin.ext h2'

/-- Disproof of the Rotgé–Tenenbaum (2026) uniqueness question for minimum-surface integral boxes
in general dimension `k ≥ 2` and positive volume `n ≥ 1`. -/
theorem not_minimum_surface_box_unique :
    ¬ (∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 2 ≤ k → ∃! d : SideTuple n k, IsMinimizer d) := by
  intro h
  obtain ⟨d, _, hu⟩ := h boxV (by decide) 3 (by decide)
  obtain ⟨hne, h1, h2, _, _⟩ := counterexample_dim_three
  exact hne ((hu _ h1).trans (hu _ h2).symm)

private lemma scale_box_admissible {q a b c : ℕ} (hq : 0 < q)
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hv : a * b * c = boxV) :
    let n := boxV * q ^ 3
    have hq3 : q ≤ q ^ 3 := by simpa using Nat.pow_le_pow_right hq (by decide : 1 ≤ 3)
    have ha' : a * q < n + 1 := by
      have h1 : a ≤ boxV := by
        rw [← hv, Nat.mul_assoc]
        exact Nat.le_mul_of_pos_right a (Nat.mul_pos (lt_of_lt_of_le ha hab)
          (lt_of_lt_of_le ha (hab.trans hbc)))
      exact Nat.lt_succ_of_le (Nat.mul_le_mul h1 hq3)
    have hb' : b * q < n + 1 := by
      have h1 : b ≤ boxV := by
        rw [← hv]
        exact (Nat.le_mul_of_pos_left b ha).trans
          (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le ha (hab.trans hbc)))
      exact Nat.lt_succ_of_le (Nat.mul_le_mul h1 hq3)
    have hc' : c * q < n + 1 := by
      have h1 : c ≤ boxV := by
        rw [← hv]
        exact Nat.le_mul_of_pos_left c (Nat.mul_pos ha (lt_of_lt_of_le ha hab))
      exact Nat.lt_succ_of_le (Nat.mul_le_mul h1 hq3)
    IsAdmissible (n := n) (![⟨a * q, ha'⟩, ⟨b * q, hb'⟩, ⟨c * q, hc'⟩] : SideTuple n 3) := by
  intro n hq3 ha' hb' hc'
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> exact Nat.mul_pos (by omega) hq
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [Fin.le_def] at hij ⊢ <;>
      exact Nat.mul_le_mul_right q (by omega)
  · simp [Fin.prod_univ_three]
    calc
      a * q * (b * q) * (c * q) = (a * b * c) * q ^ 3 := by ring
      _ = boxV * q ^ 3 := by rw [hv]

private lemma coprime_prime_boxV {p : ℕ} (hp : p.Prime) (hgt : 101 < p) :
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

/-- Explicit infinite 3-dimensional prime-cube family: for every prime `q > boxS`, volume
`boxV * q^3` admits two distinct 3-dimensional minimizers with half-surface `boxS * q^2`. -/
theorem counterexample_dim_three_prime_scale :
    ∀ q : ℕ, q.Prime → boxS < q →
      ∃ d₁ d₂ : SideTuple (boxV * q ^ 3) 3,
        d₁ ≠ d₂ ∧ IsMinimizer d₁ ∧ IsMinimizer d₂ ∧ halfSurfaceArea d₁ = boxS * q ^ 2 := by
  intro q hq hqgt
  have hqpos : 0 < q := hq.pos
  have h101 : 101 < q := lt_trans (by decide : 101 < boxS) hqgt
  have hnotdvd : ¬ q ∣ boxV := coprime_prime_boxV hq h101
  have hq3 : q ≤ q ^ 3 := by simpa using Nat.pow_le_pow_right hqpos (by decide : 1 ≤ 3)
  have hlt1 : 3838 * q < boxV * q ^ 3 + 1 :=
    Nat.lt_succ_of_le (Nat.mul_le_mul (by decide : 3838 ≤ boxV) hq3)
  have hlt2 : 5656 * q < boxV * q ^ 3 + 1 :=
    Nat.lt_succ_of_le (Nat.mul_le_mul (by decide : 5656 ≤ boxV) hq3)
  have hlt3 : 6290 * q < boxV * q ^ 3 + 1 :=
    Nat.lt_succ_of_le (Nat.mul_le_mul (by decide : 6290 ≤ boxV) hq3)
  have hlt4 : 4040 * q < boxV * q ^ 3 + 1 :=
    Nat.lt_succ_of_le (Nat.mul_le_mul (by decide : 4040 ≤ boxV) hq3)
  have hlt5 : 4921 * q < boxV * q ^ 3 + 1 :=
    Nat.lt_succ_of_le (Nat.mul_le_mul (by decide : 4921 ≤ boxV) hq3)
  have hlt6 : 6868 * q < boxV * q ^ 3 + 1 :=
    Nat.lt_succ_of_le (Nat.mul_le_mul (by decide : 6868 ≤ boxV) hq3)
  let d₁ : SideTuple (boxV * q ^ 3) 3 :=
    ![⟨3838 * q, hlt1⟩, ⟨5656 * q, hlt2⟩, ⟨6290 * q, hlt3⟩]
  let d₂ : SideTuple (boxV * q ^ 3) 3 :=
    ![⟨4040 * q, hlt4⟩, ⟨4921 * q, hlt5⟩, ⟨6868 * q, hlt6⟩]
  have hd1_adm : IsAdmissible d₁ :=
    scale_box_admissible hqpos (by decide) (by decide) (by decide) (by decide)
  have hd2_adm : IsAdmissible d₂ :=
    scale_box_admissible hqpos (by decide) (by decide) (by decide) (by decide)
  have hA1 : halfSurfaceArea d₁ = boxS * q ^ 2 := by
    rw [surface_three]
    change 3838 * q * (5656 * q) + (3838 * q + 5656 * q) * (6290 * q) = boxS * q ^ 2
    have hc : 3838 * 5656 + (3838 + 5656) * 6290 = boxS := by decide
    rw [← hc]; ring
  have hA2 : halfSurfaceArea d₂ = boxS * q ^ 2 := by
    rw [surface_three]
    change 4040 * q * (4921 * q) + (4040 * q + 4921 * q) * (6868 * q) = boxS * q ^ 2
    have hc : 4040 * 4921 + (4040 + 4921) * 6868 = boxS := by decide
    rw [← hc]; ring
  have hlb : ∀ e : SideTuple (boxV * q ^ 3) 3, IsAdmissible e → boxS * q ^ 2 ≤ halfSurfaceArea e := by
    intro e he
    let a : ℕ := e 0
    let b : ℕ := e 1
    let c : ℕ := e 2
    have hv : a * b * c = boxV * q ^ 3 := by
      simpa [a, b, c, Fin.prod_univ_three, Nat.mul_assoc] using he.2.2
    have ha : 0 < a := he.1 0
    have hb : 0 < b := he.1 1
    have hc : 0 < c := he.1 2
    have hab : a ≤ b := he.2.1 (show (0 : Fin 3) ≤ 1 by decide)
    have hbc : b ≤ c := he.2.1 (show (1 : Fin 3) ≤ 2 by decide)
    rw [surface_three]
    change boxS * q ^ 2 ≤ a * b + (a + b) * c
    by_cases hdiv : q ∣ a ∧ q ∣ b ∧ q ∣ c
    · rcases hdiv with ⟨⟨a', ha_eq⟩, ⟨b', hb_eq⟩, ⟨c', hc_eq⟩⟩
      rw [ha_eq] at hv ha hab ⊢
      rw [hb_eq] at hv hb hab hbc ⊢
      rw [hc_eq] at hv hbc ⊢
      have hq3pos : 0 < q ^ 3 := pow_pos hqpos 3
      have hv' : a' * b' * c' = boxV := by
        have hmul : (a' * b' * c') * q ^ 3 = boxV * q ^ 3 := by
          calc
            (a' * b' * c') * q ^ 3 = q * a' * (q * b') * (q * c') := by ring
            _ = boxV * q ^ 3 := hv
        exact Nat.eq_of_mul_eq_mul_right hq3pos hmul
      have ha' : 0 < a' := Nat.pos_of_mul_pos_left ha
      have hb' : 0 < b' := Nat.pos_of_mul_pos_left hb
      have hab' : a' ≤ b' := Nat.le_of_mul_le_mul_left hab hqpos
      have hbc' : b' ≤ c' := Nat.le_of_mul_le_mul_left hbc hqpos
      have hbase := triple_surface_lower_bound ha' hb' hab' hbc' hv'
      calc
        boxS * q ^ 2 ≤ (a' * b' + (a' + b') * c') * q ^ 2 :=
          Nat.mul_le_mul_right (q ^ 2) hbase
        _ = q * a' * (q * b') + (q * a' + q * b') * (q * c') := by ring
    · -- At least one edge is not divisible by q, so it divides boxV and is <= boxV.
      have hcop : ∀ {x : ℕ}, x ∣ boxV * q ^ 3 → ¬ q ∣ x → x ≤ boxV := by
        intro x hxd hnq
        have hcp : Nat.Coprime x (q ^ 3) := (hq.coprime_iff_not_dvd.2 hnq).symm.pow_right 3
        have hd : x ∣ boxV := hcp.dvd_of_dvd_mul_right hxd
        exact Nat.le_of_dvd (by decide) hd
      have hbound : ∀ {x y : ℕ}, x * y = boxV * q ^ 3 → x ≤ boxV → boxS * q ^ 2 ≤ y := by
        intro x y hxy hxle
        have h1 : x * y ≤ boxV * y := Nat.mul_le_mul_right y hxle
        have h2 : boxV * q ^ 3 ≤ boxV * y := hxy ▸ h1
        have h3 : q ^ 3 ≤ y := Nat.le_of_mul_le_mul_left h2 (by decide : 0 < boxV)
        have h4 : boxS * q ^ 2 ≤ q ^ 3 := by
          calc
            boxS * q ^ 2 ≤ q * q ^ 2 := Nat.mul_le_mul_right _ (le_of_lt hqgt)
            _ = q ^ 3 := by ring
        exact h4.trans h3
      by_cases hqa : q ∣ a
      · by_cases hqb : q ∣ b
        · have hqc : ¬ q ∣ c := fun h => hdiv ⟨hqa, hqb, h⟩
          have hcle : c ≤ boxV := hcop ⟨a * b, by linarith⟩ hqc
          have hab_ge : boxS * q ^ 2 ≤ a * b :=
            hbound (by linarith : c * (a * b) = boxV * q ^ 3) hcle
          omega
        · have hble : b ≤ boxV := hcop ⟨a * c, by linarith⟩ hqb
          have hac_ge : boxS * q ^ 2 ≤ a * c :=
            hbound (by linarith : b * (a * c) = boxV * q ^ 3) hble
          rw [Nat.add_mul]
          omega
      · have hale : a ≤ boxV := hcop ⟨b * c, by linarith⟩ hqa
        have hbc_ge : boxS * q ^ 2 ≤ b * c :=
          hbound (by linarith : a * (b * c) = boxV * q ^ 3) hale
        rw [Nat.add_mul]
        omega
  refine ⟨d₁, d₂, ?_, ⟨hd1_adm, fun e he => hA1 ▸ hlb e he⟩,
    ⟨hd2_adm, fun e he => hA2 ▸ hlb e he⟩, hA1⟩
  intro heq
  have h0 := congrArg (fun f => (f 0 : ℕ)) heq
  simp [d₁, d₂] at h0
  nlinarith

end IntegralBoxUniqueness
