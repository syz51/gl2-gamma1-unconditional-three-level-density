/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Lean
import Solution

/-!
# Standard-Axiom Audit (`VerifyAxioms.lean`)

Prints and strictly verifies (exiting non-zero on any extra axiom) the exact axiom footprint
of all 4 Table-A comparator-verified theorems/propositions across the three shards, all 3
raw-Mathlib Table-A headline exports, and all 4 strictly segregated Table-B formalized
classical prerequisites (expected subset of `{propext, Classical.choice, Quot.sound}`).
-/

-- Table A — Shard 1: Unconditional (-3, 3) One-Level Density & Multi-Divisor Parseval
#print axioms Gamma1Density.Paper.thm1_one_level_density_sigma_three
#print axioms Gamma1Density.Paper.prop_multi_divisor_parseval_and_shell_l2

-- Table A — Shard 2: Unconditional All-n Bilinear Off-Diagonal Decay on R_n^{ALS}
#print axioms Gamma1Density.Paper.thm2_all_n_als_polytope

-- Table A — Shard 3: Exact Near-Diagonal Twisted Kloosterman Kernel Evaluation
#print axioms Gamma1Density.Paper.thm3_near_diagonal_kernel_eval

-- Table A — Raw-Mathlib Headline Showcase
#print axioms Gamma1Density.Headline.headline_thm1_one_level_density_sigma_three
#print axioms Gamma1Density.Headline.headline_thm2_all_n_als_polytope
#print axioms Gamma1Density.Headline.headline_thm3_near_diagonal_kernel_eval

-- Table B — Formalized Classical Prerequisites (strictly excluded from Table A)
#print axioms Gamma1Density.known_stepanov_harcos_weil
#print axioms Gamma1Density.known_montgomery_vaughan_als
#print axioms Gamma1Density.known_atkin_lehner_li_and_petersson
#print axioms Gamma1Density.known_zero_deligne_explicit_formula

#eval show Lean.CoreM Unit from do
  let allowed : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]
  let decls : List Lean.Name := [
    ``Gamma1Density.Paper.thm1_one_level_density_sigma_three,
    ``Gamma1Density.Paper.prop_multi_divisor_parseval_and_shell_l2,
    ``Gamma1Density.Paper.thm2_all_n_als_polytope,
    ``Gamma1Density.Paper.thm3_near_diagonal_kernel_eval,
    ``Gamma1Density.Headline.headline_thm1_one_level_density_sigma_three,
    ``Gamma1Density.Headline.headline_thm2_all_n_als_polytope,
    ``Gamma1Density.Headline.headline_thm3_near_diagonal_kernel_eval,
    ``Gamma1Density.known_stepanov_harcos_weil,
    ``Gamma1Density.known_montgomery_vaughan_als,
    ``Gamma1Density.known_atkin_lehner_li_and_petersson,
    ``Gamma1Density.known_zero_deligne_explicit_formula
  ]
  for d in decls do
    let axs ← Lean.collectAxioms d
    let bad := axs.toList.filter (fun a => !allowed.contains a)
    if !bad.isEmpty then
      throwError "Declaration {d} depends on forbidden axioms: {bad}"
