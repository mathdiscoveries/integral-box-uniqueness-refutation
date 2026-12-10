/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IntegralBoxUniqueness

/-!
# Palomar Solution: Disproof of Uniqueness of Minimum-Surface Integral Boxes (`IntegralBoxUniqueness`)

Re-exports all definitions and the 9 proved theorems matching `Challenge.lean` and
`comparator.json`.
-/

@[expose] public section

namespace IntegralBoxUniqueness

-- All 9 compared theorems are exported directly via `public import IntegralBoxUniqueness`:
-- 1. `IntegralBoxUniqueness.not_minimum_surface_box_unique`
-- 2. `IntegralBoxUniqueness.counterexample_dim_three`
-- 3. `IntegralBoxUniqueness.nonunique_all_dims_infinitely_many`
-- 4. `IntegralBoxUniqueness.unique_dim_two`
-- 5. `IntegralBoxUniqueness.halfSurfaceArea_eq_volume_mul_inv_sum`
-- 6. `IntegralBoxUniqueness.edge_le_volume`
-- 7. `IntegralBoxUniqueness.counterexample_dim_three_prime_scale`
-- 8. `IntegralBoxUniqueness.counterexample_dim_three_exact_minimizers`
-- 9. `IntegralBoxUniqueness.padded_boxes_minimal_iff_ge_3607`

end IntegralBoxUniqueness
