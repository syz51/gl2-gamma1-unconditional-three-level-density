/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Foundations.LibGL2.Weight2Petersson.BruhatIntegralBounds
import Foundations.LibGL2.Weight2Petersson.BruhatIntegralS
import Foundations.LibGL2.Weight2Petersson.CuspedKloostermanWeil
import Foundations.LibGL2.Weight2Petersson.DivisorAndKloostermanCRT
import Foundations.LibGL2.Weight2Petersson.HeckePoincareCont
import Foundations.LibGL2.Weight2Petersson.HeckePoincareFourier
import Foundations.LibGL2.Weight2Petersson.HeckePoincareSeries
import Foundations.LibGL2.Weight2Petersson.HeckePoincareZero
import Foundations.LibGL2.Weight2Petersson.TwistedKloostermanLocal
import Foundations.LibGL2.Weight2Petersson.TwistedKloostermanWeil
import Foundations.LibGL2.Weight2Petersson.Weight2CuspForm
import Foundations.LibGL2.Weight2Petersson.Weight2FamilyALS
import Foundations.LibGL2.Weight2Petersson.Weight2TraceFormula
import Foundations.LibGL2.Weight2Petersson.Weight2Unfolding

/-!
# Master Barrel: Weight `k = 2` Hecke `s`-Continued Petersson Trace & Unconditional `Γ₁(q)` Family ALS

Clean barrel re-exporting all `14` modules of `Foundations.LibGL2.Weight2Petersson`
:

1. **Unconditional Twisted & Cusped Kloosterman Weil Bounds** (`DivisorAndKloostermanCRT`,
   `TwistedKloostermanLocal`, `TwistedKloostermanWeil`, `CuspedKloostermanWeil`):
   pure-Mathlib divisor bound `τ(c) ≤ 729 c^{1/4}`, CRT + Hensel–Salié local prime-power bounds,
   and `StepanovWeil`-backed `‖S_χ(m, n; c)‖ ≤ q² m² τ(c) √c` & `‖S_χ^{(α)}(m, n; c)‖ ≤ q³ m² τ(c) √c`,
   yielding unconditional absolute convergence of the weight-`2` Dirichlet/Bessel series past `Re(s) > -1/4`.
2. **Hecke `s`-Analytic Continuation of Weight-`2` Poincaré Series** (`BruhatIntegralS`,
   `BruhatIntegralBounds`, `HeckePoincareSeries`, `HeckePoincareFourier`, `HeckePoincareCont`,
   `HeckePoincareZero`): exact cusp-`α` Bruhat Fourier expansion, twice-IBP uniform bounds,
   holomorphic continuation to `Re(s) > -1/4`, identity-theorem `Γ₀(q)`-transformation, and
   holomorphic cusp form realization at `s = 0` with exact `J₁` Kloosterman–Bessel `q`-expansion.
3. **Petersson Unfolding & Trace Formulas on BOTH Spaces** (`Weight2CuspForm`, `Weight2Unfolding`,
   `Weight2TraceFormula`): `s → 0⁺` dominated-convergence reproducing formulas and exact weight-`2`
   Petersson trace formulas on BOTH `nebentypusSubmodule q (2 : ℤ) χ` AND `CuspForm (Gamma0 q) (2 : ℤ)`
   (plus `CuspForm (Gamma1 q) (2 : ℤ)`), discharging `Weight2Gamma1PeterssonInput` unconditionally
   (`weight2Gamma1PeterssonInput_unconditional`).
4. **Unconditional `k = 2` Family Off-Diagonal ALS + Region III Weil Tail** (`Weight2FamilyALS`):
   zero-hypothesis `gamma1_weight2_cutoff_als_bound_unconditional`,
   `bessel_region3_weight2_coprime_weil_and_tail_unconditional`,
   `gamma1_weight2_family_offdiag_als_bound_unconditional`, and
   `gamma1_weight2_dyadic_prime_offdiag_bound_unconditional`.
-/

set_option autoImplicit false

namespace Foundations.LibGL2.Weight2Petersson

open Complex Real Filter CongruenceSubgroup
open FormalMath.ModularForms Foundations.LibGL2
open Foundations.LibGL2Gamma1
open scoped Real BigOperators Classical ComplexConjugate

/-- Master barrel non-vacuity witness (`non-vacuity witness check`): simultaneously verifies
(1) `legendreChar5 ∈ primParityChars 5 2` (genuinely nonempty primitive even character at `q = 5`),
(2) unconditional `Weight2Gamma1PeterssonInput` discharge + `k = 2` family off-diagonal ALS bound
on `Qset = {5}`,
(3) exact weight-`2` Petersson reproducing formula on `CuspForm (Gamma0 11) (2 : ℤ)`, and
(4) exact level-1 weight-`2` Kloosterman–Bessel cancellation `1 - 2π ∑' (S(1,1;c)/c) J₁(4π/c) = 0`. -/
example (B5 : Gamma1CuspBasis 2 {5}) (f11 : CuspForm (Gamma0 11) (2 : ℤ)) :
    legendreChar5 ∈ primParityChars 5 2 ∧
    Weight2Gamma1PeterssonInput {5} B5 ∧
    (peterssonInner (Gamma0 11) (2 : ℤ) (poincareSeriesWeight2Gamma0 11 1 le_rfl) f11 =
      (1 / (4 * π * (1 : ℂ))) * RamanujanPeterssonGeneral.coeff f11 1) ∧
    (1 - 2 * π * ∑' c : PosMult 1,
      (kloostermanSum 1 1 c.1 / (c.1 : ℂ)) *
        Complex.besselJ ((1 : ℕ) : ℂ) ((4 * π / (c.1 : ℝ) : ℝ) : ℂ) = 0) :=
  ⟨legendreChar5_mem_primParityChars,
   weight2Gamma1PeterssonInput_unconditional {5} (by decide) B5,
   peterssonInner_poincareSeriesWeight2Gamma0_eq 11 le_rfl f11,
   petersson_trace_level1_weight2⟩

end Foundations.LibGL2.Weight2Petersson
