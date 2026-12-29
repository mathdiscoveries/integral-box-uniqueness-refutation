/-
Copyright 2026 The Formal Conjectures Authors.
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Conjectures Authors, Tyler B. Hughes

Notice of modifications (Apache License, Version 2.0, Section 4(b)-(c)):
The four core definitions (`SideTuple`, `halfSurfaceArea`, `IsAdmissible`, `IsMinimizer`),
the statement of `edge_le_volume`, and the uniqueness proposition negated by
`not_minimum_surface_box_unique` are adapted from `google-deepmind/formal-conjectures`
(`FormalConjectures/Arxiv/2602.02349/IntegralBoxUniqueness.lean`, commit
`a61ab09632df039ef8381b6ac8accc5ce4d954d7`, Apache 2.0). Local additions and
modifications in this file place them under `namespace IntegralBoxUniqueness`,
negate `Arxiv.«2602.02349».minimum_surface_box_unique` as
`not_minimum_surface_box_unique`, and add the package-specific constants/helpers
(`boxV`, `boxS`, `boxD1`, `boxD2`, `paddedEdge`) together with the remaining
compared theorem statements.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Defs

/-!
# Palomar Challenge: Disproof of Uniqueness of Minimum-Surface Integral Boxes (`IntegralBoxUniqueness`)

Standalone statement-first specification for the disproof of the uniqueness question for
minimum-surface integral boxes $(P_{n,k})$ posed by Jonathan Rotgé and Gérald Tenenbaum,
*On integral boxes of minimal surface*, arXiv:2602.02349v1 (2026) and
*Journal of Number Theory* 289 (2026), 85–95, Section 1.

The four problem definitions (`SideTuple`, `halfSurfaceArea`, `IsAdmissible`, `IsMinimizer`),
the statement of `edge_le_volume`, and the uniqueness statement negated by
`not_minimum_surface_box_unique` are adapted from the upstream Google DeepMind Formal Conjectures
specification (`FormalConjectures/Arxiv/2602.02349/IntegralBoxUniqueness.lean`, commit
`a61ab09632df039ef8381b6ac8accc5ce4d954d7`, Apache 2.0) encoding problem $(P_{n,k})$.
The five constants and helpers (`boxV`, `boxS`, `boxD1`, `boxD2`, `paddedEdge`) and the
remaining compared theorem statements are introduced by this package.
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

/-- A tuple is a minimizer if and only if it is admissible and its `halfSurfaceArea` is at most
that of every admissible tuple of the same volume and dimension. -/
def IsMinimizer {n k : ℕ} (d : SideTuple n k) : Prop :=
  IsAdmissible d ∧
    ∀ e : SideTuple n k, IsAdmissible e → halfSurfaceArea d ≤ halfSurfaceArea e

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

/-- Disproof of the Rotgé–Tenenbaum (2026) uniqueness question for minimum-surface integral boxes
in general dimension `k ≥ 2` and positive volume `n ≥ 1`. -/
theorem not_minimum_surface_box_unique :
    ¬ (∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 2 ≤ k → ∃! d : SideTuple n k, IsMinimizer d) := by
  sorry

/-- Explicit 3-dimensional counterexample at volume `boxV = 136541609120`: `boxD1` and `boxD2`
are distinct minimizers, each attaining `halfSurfaceArea = boxS = 81424988`. -/
theorem counterexample_dim_three :
    boxD1 ≠ boxD2 ∧ IsMinimizer boxD1 ∧ IsMinimizer boxD2 ∧
      halfSurfaceArea boxD1 = boxS ∧ halfSurfaceArea boxD2 = boxS := by
  sorry

/-- Global non-uniqueness in every dimension `k ≥ 3`: for every `k ≥ 3` and every bound `N`,
there is a volume `n ≥ N` (`1 ≤ n`) admitting two distinct minimum-surface integral boxes. -/
theorem nonunique_all_dims_infinitely_many :
    ∀ k : ℕ, 3 ≤ k → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
      ∃ d₁ d₂ : SideTuple n k, d₁ ≠ d₂ ∧ IsMinimizer d₁ ∧ IsMinimizer d₂ := by
  sorry

/-- Complete dimension dichotomy: in dimension `k = 2`, every positive volume `n ≥ 1` has a
unique minimum-surface sorted integral rectangle. -/
theorem unique_dim_two :
    ∀ n : ℕ, 1 ≤ n → ∃! d : SideTuple n 2, IsMinimizer d := by
  sorry

/-- Objective equivalence with problem `(P_{n,k})`: for every admissible box `d` of volume `n`,
`halfSurfaceArea d = n * ∑ i, 1 / d i` over `ℚ`. -/
theorem halfSurfaceArea_eq_volume_mul_inv_sum {n k : ℕ} (d : SideTuple n k)
    (hd : IsAdmissible d) :
    (halfSurfaceArea d : ℚ) = (n : ℚ) * ∑ i : Fin k, (1 : ℚ) / (d i : ℚ) := by
  sorry

/-- Every positive integer edge tuple of product `n` has all coordinates bounded above by `n`,
justifying `SideTuple n k`. -/
theorem edge_le_volume {n k : ℕ} (d : Fin k → ℕ)
    (hpos : ∀ i, 0 < d i) (hvol : ∏ i, d i = n) (i : Fin k) : d i ≤ n := by
  sorry

/-- Explicit infinite 3-dimensional prime-cube family: for every prime `q > boxS`, volume
`boxV * q^3` admits two distinct 3-dimensional minimizers with half-surface `boxS * q^2`. -/
theorem counterexample_dim_three_prime_scale :
    ∀ q : ℕ, q.Prime → boxS < q →
      ∃ d₁ d₂ : SideTuple (boxV * q ^ 3) 3,
        d₁ ≠ d₂ ∧ IsMinimizer d₁ ∧ IsMinimizer d₂ ∧ halfSurfaceArea d₁ = boxS * q ^ 2 := by
  sorry

/-- Exact minimizer set at volume `boxV = 136541609120` in dimension `k = 3`: `boxD1` and
`boxD2` are distinct and are the only two minimizers in `SideTuple boxV 3`. -/
theorem counterexample_dim_three_exact_minimizers :
    boxD1 ≠ boxD2 ∧ ∀ d : SideTuple boxV 3, IsMinimizer d ↔ d = boxD1 ∨ d = boxD2 := by
  sorry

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
  sorry

end IntegralBoxUniqueness
