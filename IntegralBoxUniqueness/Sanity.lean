/-
Copyright 2026 The Formal Conjectures Authors.
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Conjectures Authors, Tyler B. Hughes

Notice of modifications (Apache License, Version 2.0, Section 4(b)-(c)):
The five small unit-test statements `sanity_pos_vol4_minimizer`, `sanity_neg_vol4_long_box`,
`sanity_neg_unsorted_excluded`, `sanity_neg_zero_volume`, and `sanity_pos_halfSurfaceArea_small`
are adapted from `google-deepmind/formal-conjectures`
(`FormalConjectures/Arxiv/2602.02349/IntegralBoxUniqueness.lean`, commit
`a61ab09632df039ef8381b6ac8accc5ce4d954d7`, Apache 2.0). Local additions and modifications
in this file place them under `namespace IntegralBoxUniqueness.Sanity` with explicit
`Fin` coercions and add the remaining sanity checks and hypothesis-satisfiability witnesses.
-/
module

public import IntegralBoxUniqueness
public import Mathlib.Tactic.FinCases

/-!
# Sanity Checks and Hypothesis-Satisfiability Witnesses (`IntegralBoxUniqueness.Sanity`)

Affirmative tests, negative tests, and kernel-bound hypothesis-satisfiability witnesses for every
binder-bearing theorem in `Challenge.lean`.
-/

@[expose] public section

namespace IntegralBoxUniqueness.Sanity

open IntegralBoxUniqueness

/-- Affirmative test: `(1, 2, 2)` is a 3D minimizer for volume 4. -/
theorem sanity_pos_vol4_minimizer :
    IsMinimizer (n := 4) (![⟨1, by decide⟩, ⟨2, by decide⟩, ⟨2, by decide⟩] : SideTuple 4 3) := by
  decide +kernel

/-- Negative test: `(1, 1, 4)` is admissible for volume 4 but not a minimizer. -/
theorem sanity_neg_vol4_long_box :
    IsAdmissible (n := 4) (![⟨1, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩] : SideTuple 4 3) ∧
      ¬ IsMinimizer (n := 4) (![⟨1, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩] : SideTuple 4 3) := by
  decide +kernel

/-- Negative test: unsorted permutation `(2, 1, 2)` is excluded by `IsAdmissible`. -/
theorem sanity_neg_unsorted_excluded :
    ¬ IsAdmissible (n := 4) (![⟨2, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] : SideTuple 4 3) := by
  decide +kernel

/-- Negative test: volume 0 admits no positive integer box. -/
theorem sanity_neg_zero_volume :
    ¬ ∃ d : SideTuple 0 3, IsAdmissible d := by
  decide +kernel

/-- Affirmative test: `halfSurfaceArea` values in dimensions 2, 3, and 4. -/
theorem sanity_pos_halfSurfaceArea_small :
    halfSurfaceArea (n := 6) (![⟨2, by decide⟩, ⟨3, by decide⟩] : SideTuple 6 2) = 5 ∧
      halfSurfaceArea (n := 6) (![⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] : SideTuple 6 3) = 11 ∧
      halfSurfaceArea (n := 2) (![⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] : SideTuple 2 4) = 7 := by
  decide +kernel

/-- Negative test: `(1, 1, 4)` is not a minimizer for volume 4. -/
theorem sanity_neg_isMinimizer :
    ¬ IsMinimizer (n := 4) (![1, 1, 4] : SideTuple 4 3) := by
  decide +kernel

/-- Negative test: `halfSurfaceArea (2, 3)` does not equal `6`. -/
theorem sanity_neg_halfSurfaceArea :
    halfSurfaceArea (n := 6) (![2, 3] : SideTuple 6 2) ≠ 6 := by
  decide +kernel

/-- Affirmative test on constants `boxV` and `boxS`. -/
theorem sanity_pos_boxV_boxS :
    boxV = 136541609120 ∧ boxS = 81424988 :=
  ⟨rfl, rfl⟩

/-- Negative test on constants `boxV` and `boxS`: `boxV ≠ boxS`. -/
theorem sanity_neg_boxV_ne_boxS :
    boxV ≠ boxS := by
  decide

/-- Affirmative test on explicit minimizer witnesses `boxD1` and `boxD2`. -/
theorem sanity_pos_boxD1_boxD2 :
    halfSurfaceArea boxD1 = boxS ∧ halfSurfaceArea boxD2 = boxS := by
  decide +kernel

/-- Negative test on explicit minimizer witnesses `boxD1` and `boxD2`: `boxD1 ≠ boxD2`. -/
theorem sanity_neg_boxD1_ne_boxD2 :
    boxD1 ≠ boxD2 := by
  decide +kernel

/-- Hypothesis-satisfiability witness for `nonunique_all_dims_infinitely_many` (`C03`). -/
theorem nonunique_all_dims_infinitely_many_nonvacuous :
    ∃ (k : ℕ) (_ : 3 ≤ k) (_ : ℕ), True :=
  ⟨3, le_rfl, 0, trivial⟩

/-- Hypothesis-satisfiability witness for `unique_dim_two` (`C04`). -/
theorem unique_dim_two_nonvacuous :
    ∃ (n : ℕ) (_ : 1 ≤ n), True :=
  ⟨1, le_rfl, trivial⟩

/-- Hypothesis-satisfiability witness for `halfSurfaceArea_eq_volume_mul_inv_sum` (`C05`). -/
theorem halfSurfaceArea_eq_volume_mul_inv_sum_nonvacuous :
    ∃ (n k : ℕ) (d : SideTuple n k) (_ : IsAdmissible d), True :=
  ⟨4, 3, ![⟨1, by decide⟩, ⟨2, by decide⟩, ⟨2, by decide⟩], by decide +kernel, trivial⟩

/-- Hypothesis-satisfiability witness for `edge_le_volume` (`C06`). -/
theorem edge_le_volume_nonvacuous :
    ∃ (n k : ℕ) (d : Fin k → ℕ) (_ : ∀ i, 0 < d i) (_ : ∏ i, d i = n) (_ : Fin k), True :=
  ⟨4, 3, ![1, 2, 2], fun i => by fin_cases i <;> decide, by decide, ⟨0, by decide⟩, trivial⟩

/-- Hypothesis-satisfiability witness for `counterexample_dim_three_prime_scale` (`C07`). -/
theorem counterexample_dim_three_prime_scale_nonvacuous :
    ∃ (q : ℕ) (_ : q.Prime) (_ : boxS < q), True := by
  obtain ⟨q, hqge, hqp⟩ := Nat.exists_infinite_primes (boxS + 1)
  exact ⟨q, hqp, by omega, trivial⟩

/-- Affirmative test on `paddedEdge`: inserting `p` in all four relative order positions for `k = 4`. -/
theorem sanity_pos_paddedEdge_positions :
    (List.ofFn (fun i : Fin 4 => paddedEdge 4 3607 3838 5656 6290 i) = [3607, 3838, 5656, 6290]) ∧
    (List.ofFn (fun i : Fin 4 => paddedEdge 4 4001 3838 5656 6290 i) = [3838, 4001, 5656, 6290]) ∧
    (List.ofFn (fun i : Fin 4 => paddedEdge 4 6007 3838 5656 6290 i) = [3838, 5656, 6007, 6290]) ∧
    (List.ofFn (fun i : Fin 4 => paddedEdge 4 6869 3838 5656 6290 i) = [3838, 5656, 6290, 6869]) := by
  decide

/-- Negative test on `paddedEdge`: at `p = 3607`, `paddedEdge` places `3607` before `3838`, not last. -/
theorem sanity_neg_paddedEdge_unsorted :
    List.ofFn (fun i : Fin 4 => paddedEdge 4 3607 3838 5656 6290 i) ≠ [3838, 5656, 6290, 3607] := by
  decide

/-- Hypothesis-satisfiability witness for `padded_boxes_minimal_iff_ge_3607` (`C09`). -/
theorem padded_boxes_minimal_iff_ge_3607_nonvacuous :
    ∃ (k p : ℕ) (_ : 4 ≤ k) (_ : p.Prime), True :=
  ⟨4, 2, le_rfl, Nat.prime_two, trivial⟩

end IntegralBoxUniqueness.Sanity
