/-
Copyright 2026 The Formal Conjectures Authors.
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Conjectures Authors, Tyler B. Hughes

Notice of modifications (Apache License, Version 2.0, Section 4(b)-(c)):
The four core definitions (`SideTuple`, `halfSurfaceArea`, `IsAdmissible`, `IsMinimizer`),
their `Decidable` instances, and `edge_le_volume` (with proof adapted from
`Finset.single_le_prod'` to `Finset.single_le_prod`) are adapted from
`google-deepmind/formal-conjectures`
(`FormalConjectures/Arxiv/2602.02349/IntegralBoxUniqueness.lean`, commit
`a61ab09632df039ef8381b6ac8accc5ce4d954d7`, Apache 2.0). Local additions and
modifications in this file place them under `namespace IntegralBoxUniqueness` and
add the package-specific constants/helpers (`boxV`, `boxS`, `boxD1`, `boxD2`,
`paddedEdge`) together with `halfSurfaceArea_eq_volume_mul_inv_sum`.
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.FieldSimp

/-!
# Definitions and Basic Properties (`IntegralBoxUniqueness.Defs`)

The four core definitions (`SideTuple`, `halfSurfaceArea`, `IsAdmissible`, `IsMinimizer`),
their `Decidable` instances, and `edge_le_volume` are adapted from the upstream Google DeepMind
Formal Conjectures specification (`FormalConjectures/Arxiv/2602.02349/IntegralBoxUniqueness.lean`,
commit `a61ab09632df039ef8381b6ac8accc5ce4d954d7`, Apache 2.0) and the four definitions and
statement of `edge_le_volume` match `Challenge.lean`. The two `Decidable` instances are present
here only.
This module also introduces the package-specific constants and helpers (`boxV`, `boxS`, `boxD1`,
`boxD2`, `paddedEdge`) and proves `halfSurfaceArea_eq_volume_mul_inv_sum` certifying the
equivalence between minimizing `halfSurfaceArea` and minimizing `∑ 1 / d_i` in problem `(P_{n,k})`
of Rotgé–Tenenbaum (2026).
-/

@[expose] public section

namespace IntegralBoxUniqueness

/-- A finite domain containing every positive integer edge tuple of volume `n` in dimension `k`. -/
abbrev SideTuple (n k : ℕ) := Fin k → Fin (n + 1)

/-- Half the surface area of a `k`-dimensional box with edge tuple `d`:
`∑ i, ∏ j ≠ i, d j`. Minimizing `halfSurfaceArea` is identical to minimizing the surface
`2 * halfSurfaceArea` and, for fixed positive volume `n`, to minimizing `∑ i, 1 / d i`. -/
def halfSurfaceArea {n k : ℕ} (d : SideTuple n k) : ℕ :=
  ∑ i : Fin k, ∏ j ∈ Finset.univ.erase i, (d j : ℕ)

/-- An edge tuple is admissible for volume `n` if every edge is positive, the tuple is
monotone nondecreasing, and the product of the edges equals `n`. -/
def IsAdmissible {n k : ℕ} (d : SideTuple n k) : Prop :=
  (∀ i, 0 < (d i : ℕ)) ∧ Monotone d ∧ (∏ i, (d i : ℕ)) = n

instance {n k : ℕ} (d : SideTuple n k) : Decidable (IsAdmissible d) := by
  unfold IsAdmissible Monotone
  infer_instance

/-- A tuple is a minimizer if and only if it is admissible and its `halfSurfaceArea` is at most
that of every admissible tuple of the same volume and dimension. -/
def IsMinimizer {n k : ℕ} (d : SideTuple n k) : Prop :=
  IsAdmissible d ∧
    ∀ e : SideTuple n k, IsAdmissible e → halfSurfaceArea d ≤ halfSurfaceArea e

instance {n k : ℕ} (d : SideTuple n k) : Decidable (IsMinimizer d) := by
  unfold IsMinimizer
  infer_instance

/-- Explicit 3-dimensional counterexample volume `V = 136541609120`. -/
def boxV : ℕ := 136541609120

/-- Common minimal half-surface area `S = 81424988` at volume `boxV` in dimension 3. -/
def boxS : ℕ := 81424988

/-- First minimizing 3-dimensional box `(3838, 5656, 6290)` of volume `boxV`. -/
def boxD1 : SideTuple boxV 3 := ![3838, 5656, 6290]

/-- Second minimizing 3-dimensional box `(4040, 4921, 6868)` of volume `boxV`. -/
def boxD2 : SideTuple boxV 3 := ![4040, 4921, 6868]

/-- Entry `i` of the sorted `k`-tuple obtained by inserting `k - 3` copies of `p` into a sorted
triple `(a, b, c)` (`a ≤ b ≤ c`, `k ≥ 4`). -/
def paddedEdge (k p a b c : ℕ) (i : ℕ) : ℕ :=
  if p ≤ a then
    if i + 3 < k then p else if i + 3 = k then a else if i + 2 = k then b else c
  else if p ≤ b then
    if i = 0 then a else if i + 2 < k then p else if i + 2 = k then b else c
  else if p ≤ c then
    if i = 0 then a else if i = 1 then b else if i + 1 < k then p else c
  else
    if i = 0 then a else if i = 1 then b else if i = 2 then c else p

/-- Every positive integer edge tuple of product `n` has all coordinates bounded above by `n`,
justifying `SideTuple n k`. -/
theorem edge_le_volume {n k : ℕ} (d : Fin k → ℕ)
    (hpos : ∀ i, 0 < d i) (hvol : ∏ i, d i = n) (i : Fin k) : d i ≤ n := by
  calc
    d i ≤ ∏ j : Fin k, d j :=
      Finset.single_le_prod (fun j _ => hpos j) (Finset.mem_univ i)
    _ = n := hvol

/-- Objective equivalence with problem `(P_{n,k})`: for every admissible box `d` of volume `n`,
`halfSurfaceArea d = n * ∑ i, 1 / d i` over `ℚ`. -/
theorem halfSurfaceArea_eq_volume_mul_inv_sum {n k : ℕ} (d : SideTuple n k)
    (hd : IsAdmissible d) :
    (halfSurfaceArea d : ℚ) = (n : ℚ) * ∑ i : Fin k, (1 : ℚ) / (d i : ℚ) := by
  unfold halfSurfaceArea
  rw [Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpos : (d i : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hd.1 i))
  have hprod : (d i : ℕ) * ∏ j ∈ Finset.univ.erase i, (d j : ℕ) = n := by
    rw [Finset.mul_prod_erase Finset.univ (fun j => (d j : ℕ)) (Finset.mem_univ i), hd.2.2]
  have hprodQ : (d i : ℚ) * ∏ j ∈ Finset.univ.erase i, (d j : ℚ) = (n : ℚ) := by
    exact_mod_cast hprod
  field_simp [hpos]
  rw [mul_comm]
  exact hprodQ

end IntegralBoxUniqueness
