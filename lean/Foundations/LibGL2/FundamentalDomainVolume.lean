/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
SPDX-License-Identifier: Apache-2.0

Ported from `anthropics/fermats-last-theorem`@6e837e75355538c7f80bab5b956861e86c4eacc2
(`Definitions/Def_AutomorphicForm_FundamentalDomainExactVolume.lean`, Lean `v4.33.1`)
to Lean `v4.36.0` under `Foundations.LibGL2`, removing unused adelic imports,
bridging directly to `LibGL2.FundamentalDomain.volume_subgroupFD`, and adding concrete
non-vacuity witnesses.
-/
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.NumberTheory.Modular
import Foundations.LibGL2.FundamentalDomain

/-!
# Exact Hyperbolic Volume of `ModularGroup.fd` (`π / 3`) and Congruence Subgroups

Proves the exact hyperbolic volume identity `volume (𝒟 : Set ℍ) = ENNReal.ofReal (Real.pi / 3)`
for the standard `SL(2, ℤ)` fundamental domain `𝒟 = ModularGroup.fd` under Mathlib's hyperbolic
measure `dx dy / y²`, and pairs it with `LibGL2.FundamentalDomain.volume_subgroupFD` to give the
exact congruence-subgroup volume `volume (subgroupFD H) = H.index * (π / 3)` (and Rankin–Selberg
normalization constant `(3 / π) * (volume 𝒟).toReal = 1`).
-/

set_option autoImplicit false

open MeasureTheory Set ModularGroup UpperHalfPlane
open scoped MatrixGroups Modular Pointwise NNReal ENNReal

noncomputable section

namespace Foundations.LibGL2

private lemma fd_density_eq_ofReal_rpow {y : ℝ} (hy : 0 < y) :
    (((1 / ‖y‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (y ^ (-2 : ℝ)) := by
  rw [← ENNReal.ofReal_coe_nnreal]
  congr 1
  push_cast
  rw [Real.norm_eq_abs, abs_of_pos hy,
    show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hy.le, Real.rpow_natCast,
    one_div, inv_pow]

/-- Exact 1D hyperbolic vertical integral `∫⁻_{c}^∞ dy / y² = c⁻¹` for `c > 0`. -/
theorem setLIntegral_Ici_hyperbolic_density {c : ℝ} (hc : 0 < c) :
    ∫⁻ y in Set.Ici c, (((1 / ‖y‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal c⁻¹ := by
  rw [← MeasureTheory.setLIntegral_congr
    (MeasureTheory.Ioi_ae_eq_Ici' (measure_singleton c))]
  rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi
    (fun y (hy : y ∈ Set.Ioi c) => fd_density_eq_ofReal_rpow (hc.trans hy))]
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hc)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall
        (fun y hy => Real.rpow_nonneg (le_of_lt (hc.trans hy)) _)))]
  rw [integral_Ioi_rpow_of_lt (by norm_num) hc]
  norm_num [Real.rpow_neg_one]

private lemma fd_arcsin_one_half : Real.arcsin (1 / 2) = Real.pi / 6 := by
  rw [← Real.sin_pi_div_six]
  exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

private lemma fd_continuousOn_inv_sqrt :
    ContinuousOn (fun x : ℝ => (Real.sqrt (1 - x ^ 2))⁻¹)
      (Set.uIcc (-(1 / 2) : ℝ) (1 / 2)) := by
  apply ContinuousOn.inv₀
  · exact (Real.continuous_sqrt.comp (by fun_prop)).continuousOn
  · intro x hx
    rw [Set.uIcc_of_le (by norm_num : (-(1 / 2) : ℝ) ≤ 1 / 2)] at hx
    have hx2 : x ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      apply sq_le_sq'
      · linarith [hx.1]
      · linarith [hx.2]
    have hpos : (0 : ℝ) < 1 - x ^ 2 := by nlinarith
    exact ne_of_gt (Real.sqrt_pos.mpr hpos)

/-- Exact horizontal integral `∫_{-1/2}^{1/2} (1 - x²)^{-1/2} dx = π / 3`. -/
theorem integral_inv_sqrt_one_sub_sq_fd :
    ∫ x in (-(1 / 2) : ℝ)..(1 / 2), (Real.sqrt (1 - x ^ 2))⁻¹ = Real.pi / 3 := by
  have hderiv : ∀ x ∈ Set.uIcc (-(1 / 2) : ℝ) (1 / 2),
      HasDerivAt Real.arcsin (Real.sqrt (1 - x ^ 2))⁻¹ x := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (-(1 / 2) : ℝ) ≤ 1 / 2)] at hx
    have h₁ : x ≠ -1 := by intro h; rw [h] at hx; have := hx.1; norm_num at this
    have h₂ : x ≠ 1 := by intro h; rw [h] at hx; have := hx.2; norm_num at this
    simpa [one_div] using Real.hasDerivAt_arcsin h₁ h₂
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    fd_continuousOn_inv_sqrt.intervalIntegrable]
  rw [Real.arcsin_neg, fd_arcsin_one_half]
  ring

private def fdLowerArc (x : ℝ) : ℝ := Real.sqrt (1 - x ^ 2)

private lemma fdLowerArc_pos {x : ℝ} (hx : x ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2)) :
    0 < fdLowerArc x := by
  have hx2 : x ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    apply sq_le_sq'
    · linarith [hx.1]
    · linarith [hx.2]
  have hpos : (0 : ℝ) < 1 - x ^ 2 := by nlinarith
  exact Real.sqrt_pos.mpr hpos

private def fdRegionD : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2) ∧ fdLowerArc p.1 ≤ p.2}

private lemma measurableSet_fdRegionD : MeasurableSet fdRegionD := by
  unfold fdRegionD
  rw [Set.ofPred_and]
  apply MeasurableSet.inter
  · exact measurable_fst measurableSet_Icc
  · apply measurableSet_le _ measurable_snd
    have hcont : Continuous fun p : ℝ × ℝ => fdLowerArc p.1 := by
      unfold fdLowerArc
      fun_prop
    exact hcont.measurable

private lemma image_image_fd_eq_regionD :
    Complex.measurableEquivRealProd '' (UpperHalfPlane.coe '' 𝒟) = fdRegionD := by
  ext p
  constructor
  · rintro ⟨w, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨hnorm, hre⟩ := hz
    have him : (0 : ℝ) < z.im := z.im_pos
    have hxIcc : z.re ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2) := by
      rcases abs_le.mp hre with ⟨h₁, h₂⟩
      exact ⟨by linarith, h₂⟩
    refine ⟨?_, ?_⟩
    · simpa only [Complex.measurableEquivRealProd_apply, UpperHalfPlane.coe_re] using hxIcc
    · have hsq : 1 - z.re ^ 2 ≤ z.im ^ 2 := by
        rw [Complex.normSq_apply] at hnorm
        simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at hnorm
        nlinarith
      simp only [Complex.measurableEquivRealProd_apply, UpperHalfPlane.coe_re,
        UpperHalfPlane.coe_im]
      calc fdLowerArc z.re ≤ Real.sqrt (z.im ^ 2) := Real.sqrt_le_sqrt hsq
        _ = z.im := by rw [Real.sqrt_sq him.le]
  · rintro ⟨hx, hy⟩
    have hypos : (0 : ℝ) < p.2 := lt_of_lt_of_le (fdLowerArc_pos hx) hy
    have h1x : (0 : ℝ) ≤ 1 - p.1 ^ 2 := by
      have hx2 : p.1 ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        apply sq_le_sq'
        · linarith [hx.1]
        · linarith [hx.2]
      nlinarith
    have himC : (0 : ℝ) < (Complex.measurableEquivRealProd.symm p).im := by
      rw [Complex.measurableEquivRealProd_symm_apply]
      exact hypos
    refine ⟨Complex.measurableEquivRealProd.symm p,
      ⟨⟨Complex.measurableEquivRealProd.symm p, himC⟩, ⟨?_, ?_⟩, rfl⟩,
      Complex.measurableEquivRealProd.apply_symm_apply p⟩
    · rw [Complex.normSq_apply]
      show (1 : ℝ) ≤ (Complex.measurableEquivRealProd.symm p).re *
        (Complex.measurableEquivRealProd.symm p).re +
        (Complex.measurableEquivRealProd.symm p).im *
        (Complex.measurableEquivRealProd.symm p).im
      rw [Complex.measurableEquivRealProd_symm_apply]
      have hsq : 1 - p.1 ^ 2 ≤ p.2 ^ 2 := by
        calc 1 - p.1 ^ 2 = fdLowerArc p.1 ^ 2 := (Real.sq_sqrt h1x).symm
          _ ≤ p.2 ^ 2 := by
              apply pow_le_pow_left₀ (Real.sqrt_nonneg _) hy
      nlinarith
    · show |(⟨Complex.measurableEquivRealProd.symm p, himC⟩ : ℍ).re| ≤ (1 : ℝ) / 2
      have : (⟨Complex.measurableEquivRealProd.symm p, himC⟩ : ℍ).re = p.1 := by
        show (Complex.measurableEquivRealProd.symm p).re = p.1
        rw [Complex.measurableEquivRealProd_symm_apply]
      rw [this]
      exact abs_le.mpr ⟨by linarith [hx.1], hx.2⟩

private def fdDensityP (p : ℝ × ℝ) : ℝ≥0∞ := (((1 / ‖p.2‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞)

private lemma measurable_fdDensityP : Measurable fdDensityP := by
  unfold fdDensityP
  fun_prop

private lemma fd_inner_slice (x : ℝ) :
    ∫⁻ y, fdRegionD.indicator fdDensityP (x, y) =
      Set.indicator (Set.Icc (-(1 / 2) : ℝ) (1 / 2))
        (fun x' => ENNReal.ofReal (fdLowerArc x')⁻¹) x := by
  by_cases hx : x ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2)
  · rw [Set.indicator_of_mem hx]
    have hslice : (fun y => fdRegionD.indicator fdDensityP (x, y)) =
        (Set.Ici (fdLowerArc x)).indicator
          (fun y => (((1 / ‖y‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞)) := by
      funext y
      by_cases hy : fdLowerArc x ≤ y
      · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hy),
          Set.indicator_of_mem (show (x, y) ∈ fdRegionD from ⟨hx, hy⟩)]
        rfl
      · rw [Set.indicator_of_notMem (fun h => hy (Set.mem_Ici.mp h)),
          Set.indicator_of_notMem (fun (h : (x, y) ∈ fdRegionD) => hy h.2)]
    rw [hslice, lintegral_indicator measurableSet_Ici]
    exact setLIntegral_Ici_hyperbolic_density (fdLowerArc_pos hx)
  · rw [Set.indicator_of_notMem hx]
    have hzero : (fun y => fdRegionD.indicator fdDensityP (x, y)) = fun _ => 0 := by
      funext y
      exact Set.indicator_of_notMem (fun (h : (x, y) ∈ fdRegionD) => hx h.1) _
    rw [hzero, lintegral_zero]

/-- **Exact Hyperbolic Volume of `SL(2, ℤ) \ ℍ`:**
`volume (𝒟 : Set ℍ) = ENNReal.ofReal (Real.pi / 3)` under `dx dy / y²`. -/
theorem volume_fd_eq_pi_div_three : volume (𝒟 : Set ℍ) = ENNReal.ofReal (Real.pi / 3) := by
  rw [UpperHalfPlane.volume_eq_lintegral]
  have hfactor : ∀ z : ℂ, (((1 / ‖z.im‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞) =
      fdDensityP (Complex.measurableEquivRealProd z) := fun _ => rfl
  simp only [hfactor]
  rw [Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_emb
    Complex.measurableEquivRealProd.measurableEmbedding fdDensityP _]
  rw [image_image_fd_eq_regionD]
  rw [show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume from rfl]
  rw [← lintegral_indicator measurableSet_fdRegionD]
  rw [MeasureTheory.lintegral_prod _
    ((measurable_fdDensityP.indicator measurableSet_fdRegionD).aemeasurable)]
  simp only [fd_inner_slice]
  rw [lintegral_indicator measurableSet_Icc]
  have hcont : ContinuousOn (fun x : ℝ => (fdLowerArc x)⁻¹)
      (Set.Icc (-(1 / 2) : ℝ) (1 / 2)) := by
    have := fd_continuousOn_inv_sqrt
    rwa [Set.uIcc_of_le (by norm_num : (-(1 / 2) : ℝ) ≤ 1 / 2)] at this
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (hcont.integrableOn_compact isCompact_Icc)
      ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall
        (fun x _ => inv_nonneg.mpr (Real.sqrt_nonneg _))))]
  congr 1
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-(1 / 2) : ℝ) ≤ 1 / 2)]
  exact integral_inv_sqrt_one_sub_sq_fd

/-- Real-valued hyperbolic volume `(volume 𝒟).toReal = π / 3`. -/
theorem volume_fd_toReal_eq_pi_div_three : (volume (𝒟 : Set ℍ)).toReal = Real.pi / 3 := by
  rw [volume_fd_eq_pi_div_three, ENNReal.toReal_ofReal (by positivity)]

/-- Rankin–Selberg residue normalization `(3 / π) * (volume 𝒟).toReal = 1`. -/
theorem residue_mul_volume_fd_eq_one :
    (3 / (Real.pi : ℂ)) * ((volume (𝒟 : Set ℍ)).toReal : ℂ) = 1 := by
  rw [volume_fd_toReal_eq_pi_div_three]
  push_cast
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/-- Exact hyperbolic volume of the congruence fundamental domain `subgroupFD H`:
`volume (subgroupFD H) = H.index * (π / 3)`. -/
theorem volume_subgroupFD_eq_index_mul_pi_div_three (H : Subgroup PSL2Z) [H.FiniteIndex] :
    volume (subgroupFD H) = (H.index : ℝ≥0∞) * ENNReal.ofReal (Real.pi / 3) := by
  rw [volume_subgroupFD H, volume_fd_eq_pi_div_three]

/-- Real-valued hyperbolic volume of `subgroupFD H`:
`(volume (subgroupFD H)).toReal = H.index * (π / 3)`. -/
theorem volume_subgroupFD_toReal_eq_index_mul_pi_div_three (H : Subgroup PSL2Z) [H.FiniteIndex] :
    (volume (subgroupFD H)).toReal = (H.index : ℝ) * (Real.pi / 3) := by
  rw [volume_subgroupFD_eq_index_mul_pi_div_three H, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)]

/-- Concrete non-vacuity witness: exact hyperbolic volume `π / 3` of `𝒟`, Rankin–Selberg
normalization `3 / π`, and `PSL(2, ℤ)` index-1 congruence volume identity. -/
example :
    (volume (𝒟 : Set ℍ)).toReal = Real.pi / 3 ∧
      (3 / (Real.pi : ℂ)) * ((volume (𝒟 : Set ℍ)).toReal : ℂ) = 1 ∧
      (volume (subgroupFD (⊤ : Subgroup PSL2Z))).toReal = Real.pi / 3 := by
  refine ⟨volume_fd_toReal_eq_pi_div_three, residue_mul_volume_fd_eq_one, ?_⟩
  simpa using volume_subgroupFD_toReal_eq_index_mul_pi_div_three (⊤ : Subgroup PSL2Z)

end Foundations.LibGL2

end
