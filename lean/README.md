# CurveDML (Lean 4)

Lean `v4.35.0` (`module` mode) formalization of the unconditional combinatorial, monodromy-tower, orbifold, polynomial, height, and semigroup core engines together with the conditional paper-level assemblies for *Dynamical Mordell–Lang for curves in products of independent rational orbits and the common iterate conjecture*.

All 8 unconditional core engines (`lem_2_1_persistent_family_and_reciprocal_cycle_bound`, `sec_3_tree_transitions_prefix_bound_and_kernel_stabilization`, `lem_4_1_determinism_four_point_bound_and_postcritical_finiteness`, `lem_5_1_and_sec_6_orbifold_euler_gap_and_block_contradiction`, `sec_6_special_classification_monomial_and_signed_chebyshev`, `sec_7_fibre_square_degree_sum_bound`, `sec_8_and_9_heights_finiteness_and_dml_structure`, `sec_10_semigroup_reversibility_and_special_counterexample`), 2 constructive consistency witnesses (`nv_individual_curve_dml_interfaces`, `nv_joint_curve_dml_framework`), and 7 unconditional supporting deepening modules (`HeightComparison`, `ShiftedHits`, `InversePeriod`, `FibreRamification`, `BoundedFamilies`, `AnalyticTimes`, `CompactPowers`) are proved from Lean's three standard axioms alone; the 4 top-level assemblies for Theorems D, B, A, and C (`thm_D_uniform_self_fibre_product_genus_growth`, `thm_B_geometric_characterization_of_periodic_curves`, `thm_A_independent_time_and_single_time_dml`, `thm_C_common_iterate_and_pakovich_semigroup_equivalences`) are proved conditional on explicit typed interfaces (`CurveDML/Defs/Core.lean`) with zero custom axioms.

See `WHAT_TO_READ.md` for the full scope guide, cited external sources, and verification record, and `CLAIM_MAP.tsv` for the declaration-to-paper table.

## How to Verify

Install Lean `v4.35.0` (via `elan`) and Mathlib `v4.35.0` cache, then run from `lean/`:

```sh
lake build CurveDML && lake env lean PrintAxioms.lean
```

A clean run completes with exit code `0`, zero warnings, zero `sorry`, and prints only subsets of `[propext, Classical.choice, Quot.sound]` for all 14 declarations.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
