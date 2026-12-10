/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IntegralBoxUniqueness.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-!
# Dimension Two Uniqueness (`IntegralBoxUniqueness.DimTwo`)

Proves `unique_dim_two`: for every positive integer `n ≥ 1`, the minimum-surface 2-dimensional
integral rectangle `(d₀, d₁)` with `d₀ ≤ d₁` and `d₀ * d₁ = n` is unique (the uniqueness
consequence of equation (1.1) in Rotgé–Tenenbaum 2026 / Tenenbaum 1976; the explicit
divisor characterization is not stated here).
-/

@[expose] public section

namespace IntegralBoxUniqueness

private lemma halfSurfaceArea_two {n : ℕ} (d : SideTuple n 2) :
    halfSurfaceArea d = (d 0 : ℕ) + (d 1 : ℕ) := by
  unfold halfSurfaceArea
  rw [Fin.sum_univ_two,
    show Finset.univ.erase (0 : Fin 2) = {1} by decide,
    show Finset.univ.erase (1 : Fin 2) = {0} by decide]
  simp [Nat.add_comm]

private lemma sum_eq_of_prod_eq_of_le {a b c d : ℕ}
    (hab : a ≤ b) (hcd : c ≤ d) (hprod : a * b = c * d) (hsum : a + b = c + d) :
    a = c ∧ b = d := by
  have hsq : ((b : ℤ) - a) ^ 2 = ((d : ℤ) - c) ^ 2 := by
    have h1 : (a : ℤ) + b = c + d := by exact_mod_cast hsum
    have h2 : (a : ℤ) * b = c * d := by exact_mod_cast hprod
    nlinarith
  have hba : (0 : ℤ) ≤ (b : ℤ) - a := by omega
  have hdc : (0 : ℤ) ≤ (d : ℤ) - c := by omega
  have hdiff : (b : ℤ) - a = (d : ℤ) - c := by nlinarith
  omega

/-- Complete dimension dichotomy: in dimension `k = 2`, every positive volume `n ≥ 1` has a
unique minimum-surface sorted integral rectangle. -/
theorem unique_dim_two :
    ∀ n : ℕ, 1 ≤ n → ∃! d : SideTuple n 2, IsMinimizer d := by
  intro n hn
  let S : Finset (SideTuple n 2) := Finset.univ.filter IsAdmissible
  have hne : S.Nonempty := by
    let d0 : SideTuple n 2 := ![⟨1, by omega⟩, ⟨n, by omega⟩]
    refine ⟨d0, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_⟩⟩
    · intro i
      fin_cases i <;> simp [d0]
      omega
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [d0, Fin.le_def] at hij ⊢
      omega
    · simp [d0, Fin.prod_univ_two]
  obtain ⟨d, hdS, hmin⟩ := Finset.exists_min_image S halfSurfaceArea hne
  have hdAdm : IsAdmissible d := (Finset.mem_filter.1 hdS).2
  have hdMin : IsMinimizer d :=
    ⟨hdAdm, fun e he => hmin e (Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩)⟩
  refine ⟨d, hdMin, ?_⟩
  intro e heMin
  have hle1 : halfSurfaceArea d ≤ halfSurfaceArea e := hdMin.2 e heMin.1
  have hle2 : halfSurfaceArea e ≤ halfSurfaceArea d := heMin.2 d hdMin.1
  have heqArea : halfSurfaceArea e = halfSurfaceArea d := le_antisymm hle2 hle1
  rw [halfSurfaceArea_two, halfSurfaceArea_two] at heqArea
  have hprod_d : (d 0 : ℕ) * (d 1 : ℕ) = n := by
    simpa [Fin.prod_univ_two] using hdAdm.2.2
  have hprod_e : (e 0 : ℕ) * (e 1 : ℕ) = n := by
    simpa [Fin.prod_univ_two] using heMin.1.2.2
  have hle_d : (d 0 : ℕ) ≤ (d 1 : ℕ) := hdAdm.2.1 (show (0 : Fin 2) ≤ 1 by decide)
  have hle_e : (e 0 : ℕ) ≤ (e 1 : ℕ) := heMin.1.2.1 (show (0 : Fin 2) ≤ 1 by decide)
  obtain ⟨h0, h1⟩ := sum_eq_of_prod_eq_of_le hle_e hle_d (hprod_e.trans hprod_d.symm) heqArea
  funext i
  fin_cases i
  · exact Fin.ext h0
  · exact Fin.ext h1

end IntegralBoxUniqueness
