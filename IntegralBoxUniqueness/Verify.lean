/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IntegralBoxUniqueness

/-!
# Axiom Verification (`IntegralBoxUniqueness.Verify`)

Audits every public theorem and lemma in `IntegralBoxUniqueness` via `#print axioms`.
-/

#print axioms IntegralBoxUniqueness.edge_le_volume
#print axioms IntegralBoxUniqueness.halfSurfaceArea_eq_volume_mul_inv_sum
#print axioms IntegralBoxUniqueness.unique_dim_two
#print axioms IntegralBoxUniqueness.surface_three
#print axioms IntegralBoxUniqueness.triple_surface_lower_and_exact
#print axioms IntegralBoxUniqueness.triple_surface_lower_bound
#print axioms IntegralBoxUniqueness.triple_half_boxV_lower_bound
#print axioms IntegralBoxUniqueness.surface_lower_bound
#print axioms IntegralBoxUniqueness.counterexample_dim_three
#print axioms IntegralBoxUniqueness.counterexample_dim_three_exact_minimizers
#print axioms IntegralBoxUniqueness.not_minimum_surface_box_unique
#print axioms IntegralBoxUniqueness.counterexample_dim_three_prime_scale
#print axioms IntegralBoxUniqueness.nonunique_all_dims_infinitely_many
#print axioms IntegralBoxUniqueness.padded_boxes_minimal_iff_ge_3607
