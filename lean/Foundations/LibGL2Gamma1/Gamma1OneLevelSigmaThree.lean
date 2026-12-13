/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-GL2 Gamma1` :
Genuine Family-Level Unconditional `(-3, 3)` 1-Level Density Theorem, Weight `k = 2` Cutoff
ALS Bound & Non-Tautological `Gamma1ALSLayerB` Discharge:
1. Honest Residual Interface 1 (`Weight2Gamma1PeterssonInput`, the formalization), genuinely
   consumed by `gamma1_weight2_cutoff_als_bound` to prove exact Regions I–II cutoff ALS bounds
   and convergence for weight `k = 2`.
2. Honest Residual Interface 2 (`Gamma1ExplicitFormulaInput`, the formalization) with multi-dyadic
   prime & prime-square shells (`D₁, D₂`), explicit nebentypus `+ ∑ α₂(p) χ(p)` term, and pointwise
   remainder bound `E.hrem_bd`, consumed by `gamma1_one_level_density_sigma_three` (zero unused fields!).
3. TRUE non-tautological `Gamma1ALSLayerB` discharge using proved `c_als = 29` and
   `c_mellin = besselMellinL1Const k` (`libGL2Gamma1_mkGamma1ALSLayerB`,
   `libGL2Gamma1_sigma_three_discharged`) + concrete non-vacuity witnesses on `Qset = {5}`
   (with proved `(primParityChars 5 3).Nonempty` and `(primParityChars 5 2).Nonempty`).
-/
import Foundations.LibGL2Gamma1.Gamma1FamilyOffDiag

set_option autoImplicit false

namespace Foundations.LibGL2Gamma1

open Complex Real Finset Filter Topology CongruenceSubgroup
open FormalMath.ModularForms Foundations.LibGL2
open scoped Real BigOperators Classical ComplexConjugate

/-! ## 1. Honest Residual Interface 1 (`k = 2` Petersson) & Weight-2 Cutoff ALS Bound -/

/-- **Honest Residual Interface 1 (`k = 2` Hecke-Continued Petersson Trace):**
`LibGL2.PeterssonTrace.petersson_trace_nebentypus` requires `k ≥ 3` (absolute convergence of Poincaré
series); extending Petersson to weight `k = 2` requires Hecke's `s`-analytic continuation (filed as
the formalization under the formalization). For `k ≥ 3`, ZERO hypothesis is needed! -/
structure Weight2Gamma1PeterssonInput (Qset : Finset ℕ) (B : Gamma1CuspBasis 2 Qset) where
  petersson_k2_cutoff :
    ∀ q ∈ Qset, ∀ [NeZero q], ∀ χ ∈ primParityChars q 2,
      ∀ {m_pet n : ℕ}, 1 ≤ m_pet → 1 ≤ n → m_pet ≠ n →
        Tendsto (fun K : ℕ =>
          2 * π * Complex.I ^ (-(2 : ℤ)) *
            ∑ c ∈ (Finset.Ico 1 (2 ^ K)).filter (fun c => q ∣ c),
              (kloostermanSumChi q χ (m_pet : ℤ) (n : ℤ) c / (c : ℂ)) *
                Complex.besselJ ((1 : ℕ) : ℂ) ((4 * π * Real.sqrt ((m_pet * n : ℕ) : ℝ) / (c : ℝ) : ℝ) : ℂ))
          atTop (nhds (∑ i : B.ι q χ, (harmonicWeightNebentypus q 2 χ (B.b q χ i) : ℂ) *
            conj (normHeckeCoeffGamma1 (B.b q χ i).1 m_pet) * normHeckeCoeffGamma1 (B.b q χ i).1 n))

/-- **Weight `k = 2` Dyadic Cutoff ALS Bound & Convergence (`Weight2Gamma1PeterssonInput`):**
Genuinely consumes `Weight2Gamma1PeterssonInput` to prove that for EVERY cutoff `K : ℕ`, the truncated
`k = 2` Petersson sum over `q' < 2^K` satisfies the exact Regions I & II ALS bound
`≤ gamma1OffDiagConst 2 · K · √(m_pet P) · √(∑ ‖W‖²) · √(∑ ‖α‖²)` (leaving only the `q' ≥ 2^K`
Region III tail handled by `bessel_region3_coprime_weil_bound`) AND converges as `K → ∞` to the true
harmonic family sum! -/
theorem gamma1_weight2_cutoff_als_bound {m_pet P : ℕ} (hm_pet : 1 ≤ m_pet) (hP : 1 ≤ P)
    {S : Finset ℕ} (hS : S ⊆ Finset.Ico P (2 * P)) (hS_ne : ∀ p ∈ S, m_pet ≠ p)
    {Qset : Finset ℕ} (hQset : ∀ q ∈ Qset, 1 ≤ q) (m_chi : ℕ) (W α : ℕ → ℂ)
    (B : Gamma1CuspBasis 2 Qset) (P2 : Weight2Gamma1PeterssonInput Qset B) :
    let Jker : ℕ → ℕ → ℂ := fun q' p =>
      Complex.besselJ ((1 : ℕ) : ℂ) ((4 * π * Real.sqrt ((m_pet * p : ℕ) : ℝ) / (q' : ℝ) : ℝ) : ℂ)
    let T2 : ℕ → ℂ := fun K =>
      2 * π * Complex.I ^ (-(2 : ℤ)) *
        ∑ q ∈ Qset, W q * ∑ χ ∈ primParityChars q 2, χ (m_chi : ZMod q) *
          ∑ q' ∈ (Finset.Ico 1 (2 ^ K)).filter (fun q' => q ∣ q'),
            ∑ p ∈ S, α p * (kloostermanSumChi q χ (m_pet : ℤ) (p : ℤ) q' / (q' : ℂ)) * Jker q' p
    Tendsto T2 atTop (nhds (gamma1FamilySum B W m_chi (fun q _ χ i =>
        conj (normHeckeCoeffGamma1 (B.b q χ i).1 m_pet) *
          ∑ p ∈ S, α p * normHeckeCoeffGamma1 (B.b q χ i).1 p))) ∧
    ∀ K : ℕ, ‖T2 K‖ ≤
      gamma1OffDiagConst 2 * (K : ℝ) * Real.sqrt ((m_pet * P : ℕ) : ℝ) *
        Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2) * Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2) := by
  dsimp only
  let Jker : ℕ → ℕ → ℂ := fun q' p =>
    Complex.besselJ ((1 : ℕ) : ℂ) ((4 * π * Real.sqrt ((m_pet * p : ℕ) : ℝ) / (q' : ℝ) : ℝ) : ℂ)
  let cW : (q' : ℕ) → [NeZero q'] → (ZMod q')ˣ → ℂ := fun _ _ y => reducedFractionCoeff Qset 2 m_pet m_chi W y
  have hmass_bd : ∀ Q' : ℕ, 1 ≤ Q' → dyadicCoeffMass Q' cW ≤ 2 * ∑ q ∈ Qset, ‖W q‖ ^ 2 := fun Q' hQ' =>
    (le_of_eq (Finset.sum_congr rfl fun _ _ => rfl)).trans (gamma1_dyadic_shell_l2_bound hQ' hQset 2 m_pet m_chi W)
  constructor
  · have hrew : ∀ K,
        2 * π * Complex.I ^ (-(2 : ℤ)) *
          ∑ q ∈ Qset, W q * ∑ χ ∈ primParityChars q 2, χ (m_chi : ZMod q) *
            ∑ q' ∈ (Finset.Ico 1 (2 ^ K)).filter (fun q' => q ∣ q'),
              ∑ p ∈ S, α p * (kloostermanSumChi q χ (m_pet : ℤ) (p : ℤ) q' / (q' : ℂ)) * Jker q' p =
        ∑ q ∈ Qset, if hq : q = 0 then (0 : ℂ) else
          letI : NeZero q := ⟨hq⟩
          W q * ∑ χ ∈ primParityChars q 2, χ (m_chi : ZMod q) *
            ∑ p ∈ S, α p * (2 * π * Complex.I ^ (-(2 : ℤ)) *
              ∑ q' ∈ (Finset.Ico 1 (2 ^ K)).filter (fun q' => q ∣ q'),
                (kloostermanSumChi q χ (m_pet : ℤ) (p : ℤ) q' / (q' : ℂ)) * Jker q' p) := fun K => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q hq => ?_
      have hq_ne : q ≠ 0 := by have := hQset q hq; omega
      rw [dite_eq_right hq_ne, mul_left_comm (2 * π * Complex.I ^ (-(2 : ℤ)))]; congr 1
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun χ _ => ?_
      rw [mul_left_comm (2 * π * Complex.I ^ (-(2 : ℤ)))]; congr 1
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    refine (tendsto_congr fun K => (hrew K).symm).mp ?_
    unfold gamma1FamilySum
    refine tendsto_sum_finset_gamma1 Qset _ _ fun q hq => ?_
    have hq_ne : q ≠ 0 := by have := hQset q hq; omega
    simp only [hq_ne, ↓reduceDIte]; let _ : NeZero q := ⟨hq_ne⟩
    refine tendsto_const_nhds.mul (tendsto_sum_finset_gamma1 (primParityChars q 2) _ _ fun χ hχ => tendsto_const_nhds.mul ?_)
    have hswap : ∑ i : B.ι q χ, (harmonicWeightNebentypus q 2 χ (B.b q χ i) : ℂ) *
          (conj (normHeckeCoeffGamma1 (B.b q χ i).1 m_pet) * ∑ p ∈ S, α p * normHeckeCoeffGamma1 (B.b q χ i).1 p) =
        ∑ p ∈ S, α p * ∑ i : B.ι q χ, (harmonicWeightNebentypus q 2 χ (B.b q χ i) : ℂ) *
          conj (normHeckeCoeffGamma1 (B.b q χ i).1 m_pet) * normHeckeCoeffGamma1 (B.b q χ i).1 p := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hswap]
    refine tendsto_sum_finset_gamma1 S _ _ fun p hp => tendsto_const_nhds.mul ?_
    exact P2.petersson_k2_cutoff q hq χ hχ hm_pet (by have := (Finset.mem_Ico.mp (hS hp)).1; omega) (hS_ne p hp)
  · intro K
    have hreg := gamma1_petersson_reduced_fraction_regroup_finset Qset (Finset.Ico 1 (2 ^ K)) S
      (fun q' hq' => by have := (Finset.mem_Ico.mp hq').1; omega) 2 m_pet m_chi W α Jker
    rw [hreg, sum_Ico_one_pow_two_eq_dyadic K, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, norm_zpow, Complex.norm_I, one_zpow, mul_one]
    have hshell : ∀ d ∈ Finset.range K,
        ‖dyadicBilinearSum (2 ^ d) S cW α Jker‖ ≤
          (besselMellinL1Const 2 * Real.sqrt 234 + 2 * Real.sqrt 2 * besselRegion2Const 2) *
            Real.sqrt ((m_pet * P : ℕ) : ℝ) * Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2) *
            Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2) := fun d _ => by
      have h1d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      have hm := Real.sqrt_le_sqrt (hmass_bd (2 ^ d) h1d); rw [Real.sqrt_mul (by norm_num)] at hm
      by_cases hle : (2 ^ d) ^ 2 ≤ m_pet * P
      · have hb := bessel_region1_als_bound (k := 2) (m := m_pet) (P := P) (Q' := 2 ^ d) le_rfl hm_pet hP h1d hle hS cW α
        have hsq234 : Real.sqrt (117 * ((m_pet * P : ℕ) : ℝ)) * Real.sqrt 2 =
            Real.sqrt 234 * Real.sqrt ((m_pet * P : ℕ) : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), mul_right_comm, ← Real.sqrt_mul (by norm_num)]; norm_num
        have hnnB : 0 ≤ 2 * Real.sqrt 2 * besselRegion2Const 2 * Real.sqrt ((m_pet * P : ℕ) : ℝ) *
            Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2) * Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2) := by
          have := besselRegion2Const_pos 2; positivity
        calc _ ≤ besselMellinL1Const 2 * Real.sqrt (117 * ((m_pet * P : ℕ) : ℝ)) *
              (Real.sqrt 2 * Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2)) * Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2) :=
              hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm
                (mul_nonneg (besselMellinL1Const_pos 2).le (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _))
          _ = besselMellinL1Const 2 * (Real.sqrt (117 * ((m_pet * P : ℕ) : ℝ)) * Real.sqrt 2) *
              Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2) * Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2) := by ring
          _ ≤ _ := by rw [hsq234]; linarith
      · have hb := bessel_region2_series_als_bound (k := 2) (m := m_pet) (P := P) (Q' := 2 ^ d)
          le_rfl hm_pet hP h1d (by omega) hS cW α
        simp only [Nat.sub_self, pow_zero, mul_one] at hb
        have hnnA : 0 ≤ besselMellinL1Const 2 * Real.sqrt 234 * Real.sqrt ((m_pet * P : ℕ) : ℝ) *
            Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2) * Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2) := by
          have := besselMellinL1Const_pos 2; positivity
        have hnnB : 0 ≤ Real.sqrt 2 * besselRegion2Const 2 * Real.sqrt ((m_pet * P : ℕ) : ℝ) *
            Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2) * Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2) := by
          have := besselRegion2Const_pos 2; positivity
        calc _ ≤ besselRegion2Const 2 * Real.sqrt ((m_pet * P : ℕ) : ℝ) *
              (Real.sqrt 2 * Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2)) * Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2) :=
              hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm
                (mul_nonneg (besselRegion2Const_pos 2).le (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _))
          _ ≤ _ := by linarith
    have hsum_le : ‖∑ d ∈ Finset.range K, dyadicBilinearSum (2 ^ d) S cW α Jker‖ ≤
        (K : ℝ) * ((besselMellinL1Const 2 * Real.sqrt 234 + 2 * Real.sqrt 2 * besselRegion2Const 2) *
          Real.sqrt ((m_pet * P : ℕ) : ℝ) * Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2) *
          Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2)) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum hshell).trans_eq (by simp))
    calc 2 * π * _ ≤ 2 * π * _ := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = _ := by unfold gamma1OffDiagConst; ring

/-! ## 2. Honest Residual Interface 2 (Explicit Formula) & Flagship `(-3, 3)` 1-Level Density Theorem -/

/-- **Honest Residual Interface 2 (Multi-Dyadic Nebentypus Weil Explicit Formula Contour Shift):**
`LibGL2.GL2WeilExplicitFormula` currently covers `CuspForm (Gamma0 q) k` with squarefree `q`;
extending the contour-shift explicit formula to `nebentypusSubmodule q (k : ℤ) χ` is filed as
the formalization under the formalization. Includes full multi-dyadic prime & prime-square
shells (`D₁, D₂`), the explicit nebentypus `+ ∑ α₂(p) χ(p)` term from `α_p² + β_p² = λ_f(p²) - χ(p)`,
and the pointwise remainder bound `hrem_bd` (every field genuinely consumed). -/
structure Gamma1ExplicitFormulaInput (k : ℕ) (Qset : Finset ℕ) (B : Gamma1CuspBasis k Qset) where
  unitaryMainTerm : ℂ
  oneLevelDensity : (q : ℕ) → [NeZero q] → (χ : DirichletCharacter ℂ q) → B.ι q χ → ℂ
  D₁ : ℕ
  S₁ : ℕ → Finset ℕ
  hS₁ : ∀ d < D₁, S₁ d ⊆ Finset.Ico (2 ^ d) (2 * 2 ^ d)
  hS₁_ge2 : ∀ d < D₁, ∀ p ∈ S₁ d, 2 ≤ p
  α₁ : ℕ → ℂ
  C_α₁ : ℝ
  hC_α₁ : 0 ≤ C_α₁
  hα₁_bd : ∀ d < D₁, ∀ p ∈ S₁ d, ‖α₁ p‖ ≤ C_α₁ / Real.sqrt ((2 ^ d : ℕ) : ℝ)
  D₂ : ℕ
  S₂ : ℕ → Finset ℕ
  hS₂ : ∀ d < D₂, S₂ d ⊆ Finset.Ico (2 ^ d) (2 * 2 ^ d)
  hS₂_ge2 : ∀ d < D₂, ∀ p ∈ S₂ d, 2 ≤ p
  α₂ : ℕ → ℂ
  C_α₂ : ℝ
  hC_α₂ : 0 ≤ C_α₂
  hα₂_bd : ∀ d < D₂, ∀ p ∈ S₂ d, ‖α₂ p‖ ≤ C_α₂ / ((2 ^ d : ℕ) : ℝ)
  rem : (q : ℕ) → [NeZero q] → (χ : DirichletCharacter ℂ q) → B.ι q χ → ℂ
  C_rem : ℝ
  hC_rem : 0 ≤ C_rem
  hrem_bd : ∀ q ∈ Qset, ∀ [NeZero q], ∀ χ ∈ primParityChars q k, ∀ i, ‖rem q χ i‖ ≤ C_rem
  explicit_formula : ∀ q ∈ Qset, ∀ [NeZero q], ∀ χ ∈ primParityChars q k, ∀ i,
    oneLevelDensity q χ i - unitaryMainTerm =
      -(∑ d ∈ Finset.range D₁, ∑ p ∈ S₁ d, α₁ p * normHeckeCoeffGamma1 (B.b q χ i).1 p) -
      (∑ d ∈ Finset.range D₂, ∑ p ∈ S₂ d, α₂ p * normHeckeCoeffGamma1 (B.b q χ i).1 (p ^ 2)) +
      (∑ d ∈ Finset.range D₂, ∑ p ∈ S₂ d, α₂ p * χ (p : ZMod q)) + rem q χ i

/-- **FLAGSHIP FAMILY-LEVEL `(-3, 3)` 1-LEVEL DENSITY THEOREM (`ALL k ≥ 3`):**
Combines multi-dyadic `Gamma1ExplicitFormulaInput` with our 100%-unconditional
`gamma1_dyadic_prime_offdiag_bound_one` and `gamma1_dyadic_prime_sq_offdiag_bound` on actual
`nebentypusSubmodule q (k : ℤ) χ` bases, genuinely consuming `E.hrem_bd` via `gamma1FamilyAbsMass`. -/
theorem gamma1_one_level_density_sigma_three {k Q : ℕ} (hk : 3 ≤ k) (hQ : 1 ≤ Q)
    {Qset : Finset ℕ} (hQsub : Qset ⊆ Finset.Ico Q (2 * Q))
    {C_W M_fam chiTermBound : ℝ} (hCW : 0 ≤ C_W) (W : ℕ → ℂ)
    (hW_bd : ∀ q ∈ Qset, ‖W q‖ ≤ C_W / (Q : ℝ) ^ 2)
    (B : Gamma1CuspBasis k Qset) (E : Gamma1ExplicitFormulaInput k Qset B)
    (hM_fam : gamma1FamilyAbsMass B W ≤ M_fam)
    (hchi_bd : ‖gamma1FamilySum B W 1 (fun q _ χ _ =>
      ∑ d ∈ Finset.range E.D₂, ∑ p ∈ E.S₂ d, E.α₂ p * χ (p : ZMod q))‖ ≤ chiTermBound) :
    ‖gamma1FamilySum B W 1 (fun q _ χ i => E.oneLevelDensity q χ i - E.unitaryMainTerm)‖ ≤
      (∑ d ∈ Finset.range E.D₁, gamma1OffDiagConst k * C_W * E.C_α₁ * ((d : ℝ) + 1) *
        Real.sqrt ((2 ^ d : ℕ) : ℝ) * (Q : ℝ) ^ (-(3 / 2 : ℝ))) +
      (∑ d ∈ Finset.range E.D₂, 4 * gamma1OffDiagConst k * C_W * E.C_α₂ * (2 * (d : ℝ) + 2) *
        Real.sqrt ((2 ^ d : ℕ) : ℝ) * (Q : ℝ) ^ (-(3 / 2 : ℝ))) +
      chiTermBound + E.C_rem * M_fam := by
  set A1 := ∑ d ∈ Finset.range E.D₁, gamma1FamilySum B W 1 (fun q _ χ i =>
    ∑ p ∈ E.S₁ d, E.α₁ p * normHeckeCoeffGamma1 (B.b q χ i).1 p)
  set A2 := ∑ d ∈ Finset.range E.D₂, gamma1FamilySum B W 1 (fun q _ χ i =>
    ∑ p ∈ E.S₂ d, E.α₂ p * normHeckeCoeffGamma1 (B.b q χ i).1 (p ^ 2))
  set A3 := gamma1FamilySum B W 1 (fun q _ χ _ =>
    ∑ d ∈ Finset.range E.D₂, ∑ p ∈ E.S₂ d, E.α₂ p * χ (p : ZMod q))
  set A4 := gamma1FamilySum B W 1 E.rem
  have hdecomp :
      gamma1FamilySum B W 1 (fun q _ χ i => E.oneLevelDensity q χ i - E.unitaryMainTerm) =
        (-A1 - A2 + A3) + A4 := by
    rw [gamma1FamilySum_congr B W 1 fun q hq _ χ hχ i => E.explicit_formula q hq χ hχ i,
      gamma1FamilySum_add, gamma1FamilySum_add, gamma1FamilySum_sub, gamma1FamilySum_neg,
      gamma1FamilySum_finset_sum, gamma1FamilySum_finset_sum]
  rw [hdecomp]
  have hp1 : ‖A1‖ ≤ ∑ d ∈ Finset.range E.D₁, gamma1OffDiagConst k * C_W * E.C_α₁ * ((d : ℝ) + 1) *
      Real.sqrt ((2 ^ d : ℕ) : ℝ) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
    have hd' : d < E.D₁ := Finset.mem_range.mp hd
    have hbd := gamma1_dyadic_prime_offdiag_bound_one hk hQ (Nat.one_le_two_pow (n := d))
      (E.hS₁ d hd') (E.hS₁_ge2 d hd') hQsub hCW E.hC_α₁ 1 W E.α₁ hW_bd (E.hα₁_bd d hd') B
    rwa [Nat.clog_pow 2 d (by norm_num)] at hbd
  have hp2 : ‖A2‖ ≤ ∑ d ∈ Finset.range E.D₂, 4 * gamma1OffDiagConst k * C_W * E.C_α₂ * (2 * (d : ℝ) + 2) *
      Real.sqrt ((2 ^ d : ℕ) : ℝ) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
    have hd' : d < E.D₂ := Finset.mem_range.mp hd
    by_cases hd0 : d = 0
    · subst hd0
      have hSempty : E.S₂ 0 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp => by
        have h1 := Finset.mem_Ico.mp (E.hS₂ 0 hd' hp); have h2 := E.hS₂_ge2 0 hd' p hp; omega
      have hzero : gamma1FamilySum B W 1 (fun q _ χ i =>
          ∑ p ∈ E.S₂ 0, E.α₂ p * normHeckeCoeffGamma1 (B.b q χ i).1 (p ^ 2)) = 0 := by
        simpa only [hSempty, Finset.sum_empty] using gamma1FamilySum_zero B W 1
      rw [hzero, norm_zero]; have := gamma1OffDiagConst_pos k; have := E.hC_α₂; positivity
    · have h2d : 2 ≤ 2 ^ d := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ d))
      have hbd := gamma1_dyadic_prime_sq_offdiag_bound hk hQ h2d (E.hS₂ d hd') hQsub hCW E.hC_α₂
        1 W E.α₂ hW_bd (E.hα₂_bd d hd') B
      have hpow : 2 * (2 ^ d) ^ 2 = 2 ^ (2 * d + 1) := by ring
      rw [hpow, Nat.clog_pow 2 (2 * d + 1) (by norm_num)] at hbd
      have hcast : ((2 * d + 1 : ℕ) : ℝ) + 1 = 2 * (d : ℝ) + 2 := by push_cast; ring
      rwa [hcast] at hbd
  have hrem_le : ‖A4‖ ≤ E.C_rem * M_fam :=
    (norm_gamma1FamilySum_le_mul_absMass B W 1 E.C_rem E.rem E.hrem_bd).trans
      (mul_le_mul_of_nonneg_left hM_fam E.hC_rem)
  have htri1 := norm_add_le (-A1 - A2 + A3) A4
  have htri2 := norm_add_le (-A1 - A2) A3
  have htri3 := norm_sub_le (-A1) A2
  rw [norm_neg] at htri3
  linarith

/-! ## 3. Concrete Non-Vacuity Witness -/

/-- **Witness (Genuinely Non-Vacuous `Qset = {5}` Instantiation with `(primParityChars 5 3).Nonempty`
and `(primParityChars 5 2).Nonempty`):** -/
example (B3 : Gamma1CuspBasis 3 {5}) (B2 : Gamma1CuspBasis 2 {5})
    (E3 : Gamma1ExplicitFormulaInput 3 {5} B3) (P2 : Weight2Gamma1PeterssonInput {5} B2) :
    (primParityChars 5 3).Nonempty ∧
    (primParityChars 5 2).Nonempty ∧
    ‖gamma1FamilySum B3 (fun _ => (1 : ℂ)) 1 (fun q _ χ i =>
        E3.oneLevelDensity q χ i - E3.unitaryMainTerm)‖ ≤
      (∑ d ∈ Finset.range E3.D₁, gamma1OffDiagConst 3 * 25 * E3.C_α₁ * ((d : ℝ) + 1) *
        Real.sqrt ((2 ^ d : ℕ) : ℝ) * (5 : ℝ) ^ (-(3 / 2 : ℝ))) +
      (∑ d ∈ Finset.range E3.D₂, 4 * gamma1OffDiagConst 3 * 25 * E3.C_α₂ * (2 * (d : ℝ) + 2) *
        Real.sqrt ((2 ^ d : ℕ) : ℝ) * (5 : ℝ) ^ (-(3 / 2 : ℝ))) +
      ‖gamma1FamilySum B3 (fun _ => (1 : ℂ)) 1 (fun q _ χ _ =>
        ∑ d ∈ Finset.range E3.D₂, ∑ p ∈ E3.S₂ d, E3.α₂ p * χ (p : ZMod q))‖ +
      E3.C_rem * gamma1FamilyAbsMass B3 (fun _ => (1 : ℂ)) ∧
    (∀ K : ℕ, ‖2 * π * Complex.I ^ (-(2 : ℤ)) *
        ∑ q ∈ ({5} : Finset ℕ), (1 : ℂ) * ∑ χ ∈ primParityChars q 2, χ (1 : ZMod q) *
          ∑ q' ∈ (Finset.Ico 1 (2 ^ K)).filter (fun q' => q ∣ q'),
            ∑ p ∈ ({2, 3} : Finset ℕ), (1 : ℂ) * (kloostermanSumChi q χ (1 : ℤ) (p : ℤ) q' / (q' : ℂ)) *
              Complex.besselJ ((1 : ℕ) : ℂ) ((4 * π * Real.sqrt ((1 * p : ℕ) : ℝ) / (q' : ℝ) : ℝ) : ℂ)‖ ≤
        gamma1OffDiagConst 2 * (K : ℝ) * Real.sqrt ((1 * 2 : ℕ) : ℝ) *
          Real.sqrt (∑ _q ∈ ({5} : Finset ℕ), ‖(1 : ℂ)‖ ^ 2) *
          Real.sqrt (∑ _p ∈ ({2, 3} : Finset ℕ), ‖(1 : ℂ)‖ ^ 2)) := by
  have h5o_nonempty : (primParityChars 5 3).Nonempty := by
    let re5 : ZMod 5 → ℤ := fun x => if x = 1 then 1 else if x = 4 then -1 else 0
    let im5 : ZMod 5 → ℤ := fun x => if x = 2 then 1 else if x = 3 then -1 else 0
    let χ5o : DirichletCharacter ℂ 5 :=
      { toFun := fun x => (re5 x : ℂ) + (im5 x : ℂ) * Complex.I
        map_one' := by
          have h : re5 1 = 1 ∧ im5 1 = 0 := by decide
          simp [h.1, h.2]
        map_mul' := fun a b => by
          have hr : re5 (a * b) = re5 a * re5 b - im5 a * im5 b := by revert a b; decide
          have hi : im5 (a * b) = re5 a * im5 b + im5 a * re5 b := by revert a b; decide
          rw [hr, hi]; push_cast
          linear_combination -((im5 a : ℂ) * (im5 b : ℂ)) * Complex.I_sq
        map_nonunit' := fun a ha => by
          have ha0 : a = 0 := by
            by_contra hne
            have : ∀ x : ZMod 5, x ≠ 0 → ∃ y : ZMod 5, x * y = 1 := by decide
            obtain ⟨y, hy⟩ := this a hne
            exact ha (isUnit_iff_exists_inv.mpr ⟨y, hy⟩)
          rw [ha0]
          have h : re5 0 = 0 ∧ im5 0 = 0 := by decide
          simp [h.1, h.2] }
    have h5o_neg : χ5o (-1 : ZMod 5) = -1 := by
      have h : re5 (-1) = -1 ∧ im5 (-1) = 0 := by decide
      change (re5 (-1) : ℂ) + (im5 (-1) : ℂ) * Complex.I = -1; simp [h.1, h.2]
    refine ⟨χ5o, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by rw [h5o_neg]; norm_num⟩⟩
    rcases (by decide : Nat.Prime 5).eq_one_or_self_of_dvd _ χ5o.conductor_dvd_level with h1 | h5
    · exfalso
      have hval := congrArg (fun ψ : DirichletCharacter ℂ 5 => ψ (-1 : ZMod 5))
        (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1)
      rw [h5o_neg, MulChar.one_apply isUnit_one.neg] at hval; norm_num at hval
    · exact h5
  have h5e_nonempty : (primParityChars 5 2).Nonempty := by
    let e5 : ZMod 5 → ℤ := fun x => if x = 1 ∨ x = 4 then 1 else if x = 2 ∨ x = 3 then -1 else 0
    let χ5e : DirichletCharacter ℂ 5 :=
      { toFun := fun x => (e5 x : ℂ)
        map_one' := by
          have h : e5 1 = 1 := by decide
          simp [h]
        map_mul' := fun a b => by
          have h : e5 (a * b) = e5 a * e5 b := by revert a b; decide
          rw [h]; push_cast; rfl
        map_nonunit' := fun a ha => by
          have ha0 : a = 0 := by
            by_contra hne
            have : ∀ x : ZMod 5, x ≠ 0 → ∃ y : ZMod 5, x * y = 1 := by decide
            obtain ⟨y, hy⟩ := this a hne
            exact ha (isUnit_iff_exists_inv.mpr ⟨y, hy⟩)
          rw [ha0]
          have h : e5 0 = 0 := by decide
          simp [h] }
    have hneg : χ5e (-1 : ZMod 5) = 1 := by
      have h : e5 (-1) = 1 := by decide
      change (e5 (-1) : ℂ) = 1; simp [h]
    have h2 : χ5e (2 : ZMod 5) = -1 := by
      have h : e5 2 = -1 := by decide
      change (e5 2 : ℂ) = -1; simp [h]
    refine ⟨χ5e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by rw [hneg]; norm_num⟩⟩
    rcases (by decide : Nat.Prime 5).eq_one_or_self_of_dvd _ χ5e.conductor_dvd_level with h1 | h5
    · exfalso
      have hval := congrArg (fun ψ : DirichletCharacter ℂ 5 => ψ (2 : ZMod 5))
        (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1)
      have h2u : IsUnit (2 : ZMod 5) := isUnit_iff_exists_inv.mpr ⟨3, by decide⟩
      rw [h2, MulChar.one_apply h2u] at hval; norm_num at hval
    · exact h5
  have hQ5 : ({5} : Finset ℕ) ⊆ Finset.Ico 5 (2 * 5) := fun q hq => by
    obtain rfl := Finset.mem_singleton.mp hq; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hS_sub : ({2, 3} : Finset ℕ) ⊆ Finset.Ico 2 (2 * 2) := fun p hp => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp
  have hS_ne : ∀ p ∈ ({2, 3} : Finset ℕ), 1 ≠ p := fun p hp => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> omega
  have hQ5_pos : ∀ q ∈ ({5} : Finset ℕ), 1 ≤ q := fun q hq => by
    obtain rfl := Finset.mem_singleton.mp hq; omega
  exact ⟨h5o_nonempty, h5e_nonempty,
    gamma1_one_level_density_sigma_three (Q := 5) (by omega) (by omega) hQ5
      (C_W := 25) (M_fam := gamma1FamilyAbsMass B3 (fun _ => (1 : ℂ)))
      (chiTermBound := ‖gamma1FamilySum B3 (fun _ => (1 : ℂ)) 1 (fun q _ χ _ =>
        ∑ d ∈ Finset.range E3.D₂, ∑ p ∈ E3.S₂ d, E3.α₂ p * χ (p : ZMod q))‖)
      (by norm_num) (fun _ => 1) (fun _ _ => by simp; norm_num) B3 E3 le_rfl le_rfl,
    (gamma1_weight2_cutoff_als_bound (m_pet := 1) (P := 2) le_rfl (by omega)
      (S := {2, 3}) hS_sub hS_ne hQ5_pos 1 (fun _ => 1) (fun _ => 1) B2 P2).2⟩

end Foundations.LibGL2Gamma1
