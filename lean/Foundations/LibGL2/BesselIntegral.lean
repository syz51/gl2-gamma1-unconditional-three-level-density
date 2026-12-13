/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-GL2` :
Exact Bruhat-cell Fourier/Laplace exponential integral identity tying `J_{k-1}(4π√(AB))` to
`∫ u : ℝ, (u + iy)^(-k) exp(-2πi (A/(u+iy) + B(u+iy))) du` (for `B > 0` and vanishing for `B ≤ 0`).
-/
import Foundations.LibGL2.BesselJ
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option autoImplicit false

namespace Foundations.LibGL2

open Complex MeasureTheory Set Filter Topology
open scoped Real FourierTransform BigOperators

/-! ## 1. Laplace-Gamma Integral & Fourier Integral of `(u + iy)^{-M}` -/

/-- Helper: `v ↦ v^n * exp(-(a * v))` is integrable on `(0, ∞)` for `a > 0`. -/
private lemma integrableOn_Ioi_pow_mul_exp_neg (n : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun v : ℝ => v ^ n * Real.exp (-(a * v))) (Ioi (0 : ℝ)) volume := by
  have hG : Integrable ((Ioi (0 : ℝ)).indicator fun x : ℝ => Real.exp (-x) * x ^ (((n : ℝ) + 1) - 1)) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr (Real.GammaIntegral_convergent (s := (n : ℝ) + 1) (by positivity))
  have hscaled : IntegrableOn (fun v : ℝ => Real.exp (-(a * v)) * (a * v) ^ (((n : ℝ) + 1) - 1))
      (Ioi (0 : ℝ)) volume := by
    have h1 := hG.comp_mul_left' ha.ne'
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine h1.congr (Filter.Eventually.of_forall fun v => ?_)
    by_cases hv : 0 < v
    · simp [Set.indicator_of_mem (Set.mem_Ioi.mpr hv),
        Set.indicator_of_mem (Set.mem_Ioi.mpr (mul_pos ha hv))]
    · have hav : ¬ (0 < a * v) := by
        rw [mul_pos_iff_of_pos_left ha]; exact hv
      simp [Set.indicator_of_notMem (by simpa [Set.mem_Ioi] using hv : v ∉ Ioi (0 : ℝ)),
        Set.indicator_of_notMem (by simpa [Set.mem_Ioi] using hav : a * v ∉ Ioi (0 : ℝ))]
  have hmul : IntegrableOn (fun v : ℝ => (a ^ n)⁻¹ * (Real.exp (-(a * v)) * (a * v) ^ (((n : ℝ) + 1) - 1)))
      (Ioi (0 : ℝ)) volume := hscaled.const_mul (a ^ n)⁻¹
  refine IntegrableOn.congr_fun hmul (fun v _ => ?_) measurableSet_Ioi
  rw [add_sub_cancel_right, Real.rpow_natCast, mul_pow]
  have ha_pow : a ^ n ≠ 0 := pow_ne_zero n ha.ne'
  field_simp [ha_pow]

/-- Exact Laplace/Gamma integral for `M ≥ 1` and `Re z > 0`:
`∫ v in Ioi 0, v^(M - 1) * exp(-z * v) = (M - 1)! / z ^ M`. -/
lemma integral_Ioi_pow_mul_exp_neg (M : ℕ) (hM : 1 ≤ M) {z : ℂ} (hz : 0 < z.re) :
    (∫ v in Ioi (0 : ℝ), ((v : ℂ) ^ (M - 1)) * Complex.exp (-z * (v : ℂ))) =
      (((M - 1).factorial : ℂ) / z ^ M) := by
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have hint_k : ∀ n : ℕ, IntegrableOn (fun v : ℝ => (v : ℂ) ^ n * Complex.exp (-z * (v : ℂ)))
      (Ioi (0 : ℝ)) volume := fun n => by
    have hr := integrableOn_Ioi_pow_mul_exp_neg n hz
    refine Integrable.mono' hr ?_ ?_
    · exact ((Complex.continuous_ofReal.pow n).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable.restrict
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hv.le, Complex.norm_exp]
      have hre : (-z * (v : ℂ)).re = -(z.re * v) := by simp
      rw [hre]
  induction M, hM using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, pow_one]
    have hF_deriv : ∀ v ∈ Ici (0 : ℝ),
        HasDerivAt (fun t : ℝ => -(Complex.exp (-z * (t : ℂ)) / z))
          (Complex.exp (-z * (v : ℂ))) v := fun v _ => by
      have hlin : HasDerivAt (fun t : ℝ => -z * (t : ℂ)) (-z) v := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).const_mul (-z)
      have h := ((hlin.cexp).div_const z).neg
      convert h using 1
      field_simp [hz0]
    have htendTop : Tendsto (fun t : ℝ => -(Complex.exp (-z * (t : ℂ)) / z)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hreal : Tendsto (fun t : ℝ => Real.exp (-(z.re * t)) / ‖z‖) atTop (𝓝 0) := by
        have h1 := (Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hz))).div_const ‖z‖
        simpa using h1
      refine squeeze_zero_norm' ?_ hreal
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_neg, norm_div, Complex.norm_exp]
      have hre : (-z * (t : ℂ)).re = -(z.re * t) := by simp
      rw [hre]
    have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv
      (by simpa using hint_k 0) htendTop
    simpa using hftc
  | succ k hk ih =>
    have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
    rw [hsub]
    have hF_deriv : ∀ v ∈ Ici (0 : ℝ),
        HasDerivAt (fun t : ℝ => -((t : ℂ) ^ k * Complex.exp (-z * (t : ℂ)) / z))
          (((v : ℂ) ^ k) * Complex.exp (-z * (v : ℂ)) -
            ((k : ℂ) / z) * ((v : ℂ) ^ (k - 1) * Complex.exp (-z * (v : ℂ)))) v := by
      intro v _
      have hd1 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ k) ((k : ℂ) * (v : ℂ) ^ (k - 1)) v := by
        simpa [Complex.ofReal_pow] using (hasDerivAt_pow k v).ofReal_comp
      have hd2 : HasDerivAt (fun t : ℝ => Complex.exp (-z * (t : ℂ)))
          (Complex.exp (-z * (v : ℂ)) * (-z)) v := by
        have hlin : HasDerivAt (fun t : ℝ => -z * (t : ℂ)) (-z) v := by
          simpa using ((hasDerivAt_id v).ofReal_comp).const_mul (-z)
        simpa using hlin.cexp
      have hprod := ((hd1.mul hd2).div_const z).neg
      convert hprod using 1
      field_simp [hz0]; ring
    have htendTop : Tendsto (fun t : ℝ => -((t : ℂ) ^ k * Complex.exp (-z * (t : ℂ)) / z))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hreal : Tendsto (fun t : ℝ => t ^ k * Real.exp (-(z.re * t))) atTop (𝓝 0) := by
        have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
        have h2 := h1.comp (tendsto_id.const_mul_atTop hz)
        have h3 := h2.div_const (z.re ^ k)
        simp only [zero_div] at h3
        refine h3.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
        simp only [Function.comp_apply, id_eq, mul_pow]
        have hzpow : z.re ^ k ≠ 0 := pow_ne_zero k hz.ne'
        field_simp [hzpow]
      have hdiv := hreal.div_const ‖z‖
      simp only [zero_div] at hdiv
      refine squeeze_zero_norm' ?_ hdiv
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_neg, norm_div, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg ht.le, Complex.norm_exp]
      have hre : (-z * (t : ℂ)).re = -(z.re * t) := by simp
      rw [hre]
    have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv
      ((hint_k k).sub ((hint_k (k - 1)).const_mul ((k : ℂ) / z))) htendTop
    have h0 : -(((0 : ℝ) : ℂ) ^ k * Complex.exp (-z * ((0 : ℝ) : ℂ)) / z) = 0 := by
      simp [zero_pow (by omega : k ≠ 0)]
    rw [h0, sub_self, integral_sub (hint_k k) ((hint_k (k - 1)).const_mul _), integral_const_mul] at hftc
    have heq := sub_eq_zero.mp hftc
    have hfac : k.factorial = k * (k - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
    rw [heq, ih, hfac, pow_succ]
    push_cast; field_simp [hz0]

/-- **Exact Fourier Integral of `(u + iy)^{-M}`** for `M ≥ 2`, `y > 0`, `B : ℝ`:
`∫ u : ℝ, (u + i y)^(-M) exp(-2πi B (u + iy)) du = (-2πi)^M B^(M-1) / (M-1)!` for `B > 0`,
and `0` for `B ≤ 0` (proved directly via Mathlib's `Continuous.fourier_fourierInv_eq`). -/
theorem fourier_inv_pow_add_I_mul {M : ℕ} (hM : 2 ≤ M) {y : ℝ} (hy : 0 < y) (B : ℝ) :
    (∫ u : ℝ, ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(M : ℤ)) *
      Complex.exp (-2 * π * Complex.I * (B : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I))) =
      if 0 < B then (-2 * π * Complex.I) ^ M * ((B : ℂ) ^ (M - 1)) / ((M - 1).factorial : ℂ)
      else 0 := by
  let h : ℝ → ℂ := fun v =>
    if 0 < v then ((v : ℂ) ^ (M - 1)) * Complex.exp (-(2 * π * y : ℝ) * (v : ℂ)) else 0
  have hcont : Continuous h := by
    refine continuous_iff_continuousAt.mpr fun v => ?_
    rcases lt_trichotomy v 0 with hv | rfl | hv
    · have hev : h =ᶠ[𝓝 v] 0 := by
        filter_upwards [Iio_mem_nhds hv] with t ht
        simp only [h, Pi.zero_apply, not_lt.mpr (Set.mem_Iio.mp ht).le, ↓reduceIte]
      exact continuousAt_const.congr hev.symm
    · rw [ContinuousAt]
      have h0 : h 0 = 0 := by simp [h]
      rw [h0, tendsto_zero_iff_norm_tendsto_zero]
      have hcont_pos : Tendsto (fun t : ℝ => ‖((t : ℂ) ^ (M - 1)) * Complex.exp (-(2 * π * y : ℝ) * (t : ℂ))‖)
          (𝓝 0) (𝓝 0) := by
        have hc : Continuous (fun t : ℝ => ‖((t : ℂ) ^ (M - 1)) * Complex.exp (-(2 * π * y : ℝ) * (t : ℂ))‖) := by
          fun_prop
        have hval : ‖(((0 : ℝ) : ℂ) ^ (M - 1)) * Complex.exp (-(2 * π * y : ℝ) * ((0 : ℝ) : ℂ))‖ = 0 := by
          simp [zero_pow (by omega : M - 1 ≠ 0)]
        have ht0 := (hc.continuousAt (x := (0 : ℝ))).tendsto
        rwa [hval] at ht0
      refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) hcont_pos
      by_cases ht : 0 < t
      · simp [h, ht]
      · simp [h, ht]
    · have hev : h =ᶠ[𝓝 v] fun t => ((t : ℂ) ^ (M - 1)) * Complex.exp (-(2 * π * y : ℝ) * (t : ℂ)) := by
        filter_upwards [Ioi_mem_nhds hv] with t ht
        simp only [h, Set.mem_Ioi.mp ht, ↓reduceIte]
      exact (by fun_prop : Continuous fun t : ℝ => ((t : ℂ) ^ (M - 1)) *
        Complex.exp (-(2 * π * y : ℝ) * (t : ℂ))).continuousAt.congr hev.symm
  have hh_int : Integrable h volume := by
    have hpos : IntegrableOn (fun v : ℝ => ((v : ℂ) ^ (M - 1)) * Complex.exp (-(2 * π * y : ℝ) * (v : ℂ)))
        (Ioi (0 : ℝ)) volume := by
      have hr := integrableOn_Ioi_pow_mul_exp_neg (M - 1) (by positivity : 0 < 2 * π * y)
      refine Integrable.mono' hr ?_ ?_
      · exact ((Complex.continuous_ofReal.pow (M - 1)).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable.restrict
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hv.le, Complex.norm_exp]
        have hre : (-((2 * π * y : ℝ) : ℂ) * (v : ℂ)).re = -(2 * π * y * v) := by simp
        rw [hre]
    have heq : h = (Ioi (0 : ℝ)).indicator
        (fun v : ℝ => ((v : ℂ) ^ (M - 1)) * Complex.exp (-(2 * π * y : ℝ) * (v : ℂ))) := by
      ext v; simp [h, Set.indicator, Set.mem_Ioi]
    rw [heq, integrable_indicator_iff measurableSet_Ioi]
    exact hpos
  have hF_eval : ∀ ξ : ℝ, (𝓕 h) ξ =
      ((M - 1).factorial : ℂ) / (((2 * π * y : ℝ) : ℂ) + 2 * π * Complex.I * (ξ : ℂ)) ^ M := by
    intro ξ
    rw [Real.fourier_real_eq]
    have hind : (fun v : ℝ => Real.fourierChar (-(v * ξ)) • h v) =
        (Ioi (0 : ℝ)).indicator (fun v : ℝ =>
          ((v : ℂ) ^ (M - 1)) * Complex.exp (-(((2 * π * y : ℝ) : ℂ) + 2 * π * Complex.I * (ξ : ℂ)) * (v : ℂ))) := by
      ext v
      by_cases hv : 0 < v
      · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hv), h, hv, ↓reduceIte, Real.fourierChar_apply,
          Circle.smul_def, smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_mul]
        rw [mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
      · simp [h, hv]
    rw [hind, integral_indicator measurableSet_Ioi]
    have hz : 0 < ((((2 * π * y : ℝ) : ℂ) + 2 * π * Complex.I * (ξ : ℂ))).re := by
      simp; positivity
    exact integral_Ioi_pow_mul_exp_neg M (by omega) hz
  have hFinv_eval : ∀ u : ℝ, (𝓕⁻ h) u =
      ((M - 1).factorial : ℂ) / ((-2 * π * Complex.I) ^ M * ((u : ℂ) + (y : ℂ) * Complex.I) ^ M) := by
    intro u
    rw [Real.fourierInv_eq_fourier_neg, hF_eval (-u)]
    congr 1; rw [← mul_pow]; congr 1; push_cast
    linear_combination 2 * π * (y : ℂ) * Complex.I_sq
  have hF_int : Integrable (𝓕 h) volume := by
    have hdom : Integrable (fun ξ : ℝ =>
        ((M - 1).factorial : ℝ) / ((2 * π) ^ M * y ^ (M - 2)) * (y ^ 2 + ξ ^ 2)⁻¹) volume := by
      have h1 : Integrable (fun ξ : ℝ => (1 + (ξ / y) ^ 2)⁻¹) volume :=
        integrable_inv_one_add_sq.comp_div hy.ne'
      refine (h1.const_mul (((M - 1).factorial : ℝ) / ((2 * π) ^ M * y ^ M))).congr
        (Filter.Eventually.of_forall fun ξ => ?_)
      have hpow : y ^ M = y ^ (M - 2) * y ^ 2 := by rw [← pow_add, Nat.sub_add_cancel hM]
      rw [hpow]; field_simp [hy.ne']
    have hcontF : Continuous (𝓕 h) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hh_int
    refine Integrable.mono' hdom hcontF.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => ?_)
    rw [hF_eval, norm_div, norm_pow, Complex.norm_natCast]
    have hnorm_z : ‖(((2 * π * y : ℝ) : ℂ) + 2 * π * Complex.I * (ξ : ℂ))‖ =
        2 * π * Real.sqrt (y ^ 2 + ξ ^ 2) := by
      have hrew : (((2 * π * y : ℝ) : ℂ) + 2 * π * Complex.I * (ξ : ℂ)) =
          ((2 * π * y : ℝ) : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hrew, Complex.norm_def, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.I_im, Complex.ofReal_im, mul_one, sub_zero, add_zero, Complex.add_im, zero_add,
        Complex.mul_im]
      have hsq : (2 * π * y) * (2 * π * y) + (2 * π * ξ) * (2 * π * ξ) =
          (2 * π) ^ 2 * (y ^ 2 + ξ ^ 2) := by ring
      rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [hnorm_z, mul_pow]
    have hsqrt_ge : y ≤ Real.sqrt (y ^ 2 + ξ ^ 2) := by
      rw [Real.le_sqrt hy.le (by positivity)]; linarith [sq_nonneg ξ]
    have hpow_ge : y ^ (M - 2) * (y ^ 2 + ξ ^ 2) ≤ Real.sqrt (y ^ 2 + ξ ^ 2) ^ M := by
      have hM_eq : M = (M - 2) + 2 := (Nat.sub_add_cancel hM).symm
      conv_rhs => rw [hM_eq, pow_add, Real.sq_sqrt (by positivity)]
      gcongr
    have hdenom_pos : 0 < (2 * π) ^ M * (y ^ (M - 2) * (y ^ 2 + ξ ^ 2)) := by positivity
    calc ((M - 1).factorial : ℝ) / ((2 * π) ^ M * Real.sqrt (y ^ 2 + ξ ^ 2) ^ M)
        ≤ ((M - 1).factorial : ℝ) / ((2 * π) ^ M * (y ^ (M - 2) * (y ^ 2 + ξ ^ 2))) := by gcongr
      _ = ((M - 1).factorial : ℝ) / ((2 * π) ^ M * y ^ (M - 2)) * (y ^ 2 + ξ ^ 2)⁻¹ := by
          field_simp [hy.ne']
  have hinv := congrFun (hcont.fourier_fourierInv_eq hh_int hF_int) B
  rw [Real.fourier_real_eq] at hinv
  have hfactor : (∫ u : ℝ, Real.fourierChar (-(u * B)) • (𝓕⁻ h) u) =
      (((M - 1).factorial : ℂ) / (-2 * π * Complex.I) ^ M) *
        ∫ u : ℝ, ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(M : ℤ)) *
          Complex.exp (-2 * π * Complex.I * (B : ℂ) * (u : ℂ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    rw [hFinv_eval, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, zpow_neg, zpow_natCast]
    have h1 : Complex.exp (((2 * π * -(u * B) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-2 * π * Complex.I * (B : ℂ) * (u : ℂ)) := by congr 1; push_cast; ring
    rw [h1]; ring
  rw [hfactor] at hinv
  have hI_u : (∫ u : ℝ, ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(M : ℤ)) *
      Complex.exp (-2 * π * Complex.I * (B : ℂ) * (u : ℂ))) =
      ((-2 * π * Complex.I) ^ M / ((M - 1).factorial : ℂ)) * h B := by
    have := congrArg (fun w => ((-2 * π * Complex.I) ^ M / ((M - 1).factorial : ℂ)) * w) hinv
    have hinv_mul : ((-2 * π * Complex.I) ^ M / ((M - 1).factorial : ℂ)) *
        (((M - 1).factorial : ℂ) / (-2 * π * Complex.I) ^ M) = 1 := by
      have h1 : ((M - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2 : (-2 * π * Complex.I : ℂ) ^ M ≠ 0 :=
        pow_ne_zero M (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero)
          (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
      field_simp [h1, h2]
    rwa [← mul_assoc, hinv_mul, one_mul] at this
  have hpull : (∫ u : ℝ, ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(M : ℤ)) *
      Complex.exp (-2 * π * Complex.I * (B : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I))) =
      Complex.exp ((2 * π * y : ℝ) * (B : ℂ)) *
        ∫ u : ℝ, ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(M : ℤ)) *
          Complex.exp (-2 * π * Complex.I * (B : ℂ) * (u : ℂ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    have hexp : Complex.exp (-2 * π * Complex.I * (B : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I)) =
        Complex.exp ((2 * π * y : ℝ) * (B : ℂ)) *
          Complex.exp (-2 * π * Complex.I * (B : ℂ) * (u : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast
      linear_combination -(2 * π * (B : ℂ) * (y : ℂ)) * Complex.I_sq
    rw [hexp]; ring
  rw [hpull, hI_u]
  by_cases hB : 0 < B
  · simp only [h, hB, ↓reduceIte]
    have hcancel : Complex.exp ((2 * π * y : ℝ) * (B : ℂ)) *
        Complex.exp (-((2 * π * y : ℝ) : ℂ) * (B : ℂ)) = 1 := by
      rw [← Complex.exp_add]; convert Complex.exp_zero; ring
    calc Complex.exp ((2 * π * y : ℝ) * (B : ℂ)) *
          ((-2 * π * Complex.I) ^ M / ((M - 1).factorial : ℂ) *
            ((B : ℂ) ^ (M - 1) * Complex.exp (-((2 * π * y : ℝ) : ℂ) * (B : ℂ))))
        = (Complex.exp ((2 * π * y : ℝ) * (B : ℂ)) *
            Complex.exp (-((2 * π * y : ℝ) : ℂ) * (B : ℂ))) *
            ((-2 * π * Complex.I) ^ M * (B : ℂ) ^ (M - 1) / ((M - 1).factorial : ℂ)) := by ring
      _ = _ := by rw [hcancel, one_mul]
  · simp [h, hB]

/-! ## 2. Exact Bruhat-Cell Bessel Integral Identity -/

/-- Shared term-by-term expansion of the Bruhat-cell exponential integral for any `B : ℝ`. -/
private lemma besselJ_bruhat_integral_tsum {k : ℕ} (hk : 2 ≤ k) {A y : ℝ}
    (hA : 0 < A) (B : ℝ) (hy : 0 < y) :
    (∫ u : ℝ, ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(k : ℤ)) *
      Complex.exp (-2 * π * Complex.I *
        ((A : ℂ) / ((u : ℂ) + (y : ℂ) * Complex.I) + (B : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I)))) =
      ∑' r : ℕ, ((-2 * π * Complex.I * (A : ℂ)) ^ r / (r.factorial : ℂ)) *
        (if 0 < B then (-2 * π * Complex.I) ^ (k + r) * ((B : ℂ) ^ (k + r - 1)) /
          ((k + r - 1).factorial : ℂ) else 0) := by
  let gTerm (r : ℕ) (u : ℝ) : ℂ :=
    ((-2 * π * Complex.I * (A : ℂ)) ^ r / (r.factorial : ℂ)) *
      (((u : ℂ) + (y : ℂ) * Complex.I) ^ (-((k + r : ℕ) : ℤ)) *
        Complex.exp (-2 * π * Complex.I * (B : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I)))
  have hbase_int : Integrable (fun u : ℝ => (y ^ 2 + u ^ 2) ^ (-(k : ℝ) / 2)) volume := by
    have hdom : Integrable (fun u : ℝ => y ^ (2 - (k : ℤ)) * (y ^ 2 + u ^ 2)⁻¹) volume := by
      have h1 : Integrable (fun u : ℝ => (1 + (u / y) ^ 2)⁻¹) volume :=
        integrable_inv_one_add_sq.comp_div hy.ne'
      refine (h1.const_mul (y ^ (-(k : ℤ)))).congr (Filter.Eventually.of_forall fun u => ?_)
      rw [show (2 : ℤ) - (k : ℤ) = 2 + -(k : ℤ) by ring, zpow_add₀ hy.ne', zpow_two]
      field_simp [hy.ne']
    have hcont_base : Continuous (fun u : ℝ => (y ^ 2 + u ^ 2) ^ (-(k : ℝ) / 2)) :=
      Continuous.rpow_const (continuous_const.add (continuous_id.pow 2)) fun u => Or.inl (by positivity)
    refine Integrable.mono' hdom hcont_base.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
    have hpos : 0 < y ^ 2 + u ^ 2 := by positivity
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
    have hge : y ^ 2 ≤ y ^ 2 + u ^ 2 := by linarith [sq_nonneg u]
    have hexp : -(k : ℝ) / 2 = -1 + -(((k : ℝ) - 2) / 2) := by ring
    rw [hexp, Real.rpow_add hpos, Real.rpow_neg_one, Real.rpow_neg hpos.le]
    have hpow_le : ((y ^ 2 + u ^ 2) ^ (((k : ℝ) - 2) / 2))⁻¹ ≤ ((y ^ 2) ^ (((k : ℝ) - 2) / 2))⁻¹ := by
      have hnn : 0 ≤ ((k : ℝ) - 2) / 2 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hge hnn)
    have hy_eq : ((y ^ 2) ^ (((k : ℝ) - 2) / 2))⁻¹ = y ^ (2 - (k : ℤ)) := by
      rw [show (y ^ 2) = y ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hy.le,
        show (2 : ℝ) * (((k : ℝ) - 2) / 2) = (k : ℝ) - 2 by ring, ← Real.rpow_neg hy.le,
        show -((k : ℝ) - 2) = ((2 - (k : ℤ) : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast]
    calc (y ^ 2 + u ^ 2)⁻¹ * ((y ^ 2 + u ^ 2) ^ (((k : ℝ) - 2) / 2))⁻¹
        ≤ (y ^ 2 + u ^ 2)⁻¹ * ((y ^ 2) ^ (((k : ℝ) - 2) / 2))⁻¹ := by gcongr
      _ = y ^ (2 - (k : ℤ)) * (y ^ 2 + u ^ 2)⁻¹ := by rw [hy_eq, mul_comm]
  have hnorm_g : ∀ (r : ℕ) (u : ℝ), ‖gTerm r u‖ ≤
      ((2 * π * A / y) ^ r / (r.factorial : ℝ) * Real.exp (2 * π * B * y)) *
        (y ^ 2 + u ^ 2) ^ (-(k : ℝ) / 2) := by
    intro r u
    have hnorm_uy : ‖(u : ℂ) + (y : ℂ) * Complex.I‖ = Real.sqrt (y ^ 2 + u ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]; simp [sq, add_comm]
    have hge_y : y ≤ Real.sqrt (y ^ 2 + u ^ 2) := by
      rw [Real.le_sqrt hy.le (by positivity)]; linarith [sq_nonneg u]
    have hexp_re : (-2 * π * Complex.I * (B : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I)).re =
        2 * π * B * y := by simp [Complex.mul_re, Complex.mul_im]
    simp only [gTerm, norm_mul, norm_div, norm_pow, norm_zpow, Complex.norm_exp, hexp_re,
      hnorm_uy, Complex.norm_natCast, norm_neg, norm_ofNat, Complex.norm_real, Complex.norm_I,
      mul_one, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hA]
    have hzpow : Real.sqrt (y ^ 2 + u ^ 2) ^ (-((k + r : ℕ) : ℤ)) =
        (y ^ 2 + u ^ 2) ^ (-(k : ℝ) / 2) * (Real.sqrt (y ^ 2 + u ^ 2) ^ r)⁻¹ := by
      rw [zpow_neg, zpow_natCast, pow_add, mul_inv]; congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        ← Real.rpow_neg (by positivity)]; congr 1; ring
    rw [hzpow]
    have hinv_le : (Real.sqrt (y ^ 2 + u ^ 2) ^ r)⁻¹ ≤ (y ^ r)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ hy.le hge_y r)
    calc (2 * π * A) ^ r / (r.factorial : ℝ) *
          ((y ^ 2 + u ^ 2) ^ (-(k : ℝ) / 2) * (Real.sqrt (y ^ 2 + u ^ 2) ^ r)⁻¹ *
            Real.exp (2 * π * B * y))
        ≤ (2 * π * A) ^ r / (r.factorial : ℝ) *
          ((y ^ 2 + u ^ 2) ^ (-(k : ℝ) / 2) * (y ^ r)⁻¹ * Real.exp (2 * π * B * y)) := by gcongr
      _ = ((2 * π * A / y) ^ r / (r.factorial : ℝ) * Real.exp (2 * π * B * y)) *
          (y ^ 2 + u ^ 2) ^ (-(k : ℝ) / 2) := by rw [div_pow]; ring
  have hg_int : ∀ r : ℕ, Integrable (gTerm r) volume := fun r =>
    Integrable.mono' (hbase_int.const_mul _) (by
      have hne : ∀ u : ℝ, (u : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun u h => by
        have := congrArg Complex.im h; simp at this; linarith
      exact (continuous_const.mul ((Continuous.zpow₀ (by fun_prop) _ fun u => Or.inl (hne u)).mul
        (by fun_prop))).aestronglyMeasurable) (Filter.Eventually.of_forall (hnorm_g r))
  have hsum_norm : Summable fun r : ℕ => ∫ u : ℝ, ‖gTerm r u‖ := by
    have hdom : Summable fun r : ℕ =>
        ((2 * π * A / y) ^ r / (r.factorial : ℝ) * Real.exp (2 * π * B * y)) *
          ∫ u : ℝ, (y ^ 2 + u ^ 2) ^ (-(k : ℝ) / 2) :=
      ((Real.summable_pow_div_factorial (2 * π * A / y)).mul_right _).mul_right _
    refine Summable.of_nonneg_of_le (fun r => integral_nonneg fun _ => norm_nonneg _) (fun r => ?_) hdom
    rw [← integral_const_mul]
    exact integral_mono (hg_int r).norm (hbase_int.const_mul _) (hnorm_g r)
  have hpt : ∀ u : ℝ, ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(k : ℤ)) *
      Complex.exp (-2 * π * Complex.I *
        ((A : ℂ) / ((u : ℂ) + (y : ℂ) * Complex.I) + (B : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I))) =
      ∑' r : ℕ, gTerm r u := by
    intro u
    have hexp_split : Complex.exp (-2 * π * Complex.I *
        ((A : ℂ) / ((u : ℂ) + (y : ℂ) * Complex.I) + (B : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I))) =
        Complex.exp (-2 * π * Complex.I * (A : ℂ) / ((u : ℂ) + (y : ℂ) * Complex.I)) *
          Complex.exp (-2 * π * Complex.I * (B : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp_split]
    have hser : HasSum
        (fun r : ℕ => (-2 * π * Complex.I * (A : ℂ) / ((u : ℂ) + (y : ℂ) * Complex.I)) ^ r / (r.factorial : ℂ))
        (Complex.exp (-2 * π * Complex.I * (A : ℂ) / ((u : ℂ) + (y : ℂ) * Complex.I))) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp
        (-2 * π * Complex.I * (A : ℂ) / ((u : ℂ) + (y : ℂ) * Complex.I))
    have hmul := (hser.mul_left (((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(k : ℤ)))).mul_right
      (Complex.exp (-2 * π * Complex.I * (B : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I)))
    rw [show (((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(k : ℤ)) *
        Complex.exp (-2 * π * Complex.I * (A : ℂ) / ((u : ℂ) + (y : ℂ) * Complex.I)) *
        Complex.exp (-2 * π * Complex.I * (B : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I))) =
        (((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(k : ℤ)) *
        (Complex.exp (-2 * π * Complex.I * (A : ℂ) / ((u : ℂ) + (y : ℂ) * Complex.I)) *
        Complex.exp (-2 * π * Complex.I * (B : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I)))) by ring] at hmul
    refine (hmul.congr_fun fun r => ?_).tsum_eq.symm
    simp only [gTerm, div_pow, zpow_neg, zpow_natCast, pow_add, mul_inv]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
  rw [MeasureTheory.integral_tsum (fun r => (hg_int r).aestronglyMeasurable) (by
    have hne : (∑' r : ℕ, ENNReal.ofReal (∫ u : ℝ, ‖gTerm r u‖)) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => norm_nonneg _) hsum_norm]
      exact ENNReal.ofReal_ne_top
    simp_rw [← MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm (hg_int _)]
    exact hne)]
  refine tsum_congr fun r => ?_
  simp only [gTerm, integral_const_mul]
  rw [fourier_inv_pow_add_I_mul (by omega : 2 ≤ k + r) hy B]

/-- **Exact Bruhat-Cell Bessel Integral Identity (`B > 0`):**
For `k ≥ 2`, `A > 0`, `B > 0`, `y > 0`:
`∫ u : ℝ, (u + iy)^(-k) exp(-2πi (A/(u+iy) + B(u+iy))) du`
`= 2π i^(-k) (B / A)^((k-1)/2) J_{k-1}(4π √(AB))`. -/
theorem besselJ_bruhat_integral {k : ℕ} (hk : 2 ≤ k) {A B y : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hy : 0 < y) :
    (∫ u : ℝ, ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(k : ℤ)) *
      Complex.exp (-2 * π * Complex.I *
        ((A : ℂ) / ((u : ℂ) + (y : ℂ) * Complex.I) + (B : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I)))) =
      2 * π * Complex.I ^ (-(k : ℤ)) * (((B / A) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) *
        Complex.besselJ ((k - 1 : ℕ) : ℂ) ((4 * π * Real.sqrt (A * B) : ℝ) : ℂ) := by
  rw [besselJ_bruhat_integral_tsum hk hA B hy, besselJ_nat_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun r => ?_
  simp only [hB, ↓reduceIte]
  have hfac_eq : k + r - 1 = r + (k - 1) := by omega
  rw [hfac_eq]
  have hI_pow : (-2 * π * Complex.I) ^ r * (-2 * π * Complex.I) ^ (k + r) =
      (-1 : ℂ) ^ r * (2 * π) * Complex.I ^ (-(k : ℤ)) * (2 * π : ℂ) ^ (2 * r + (k - 1)) := by
    have hnegI : (-Complex.I) ^ k = Complex.I ^ (-(k : ℤ)) := by
      rw [show (-Complex.I : ℂ) = Complex.I⁻¹ by simp, inv_pow, zpow_neg, zpow_natCast]
    have hnegI2 : (-Complex.I : ℂ) ^ 2 = -1 := by simp [sq]
    have h2pi_exp : r + (k + r) = 1 + (2 * r + (k - 1)) := by omega
    calc (-2 * π * Complex.I) ^ r * (-2 * π * Complex.I) ^ (k + r)
        = ((2 * π : ℂ) * (-Complex.I)) ^ r * ((2 * π : ℂ) * (-Complex.I)) ^ (k + r) := by
          rw [show (-2 * π * Complex.I : ℂ) = (2 * π : ℂ) * (-Complex.I) by ring]
      _ = (2 * π : ℂ) ^ (r + (k + r)) * ((-Complex.I : ℂ) ^ 2) ^ r * (-Complex.I : ℂ) ^ k := by
          generalize (2 * π : ℂ) = a
          generalize (-Complex.I : ℂ) = b
          rw [mul_pow, mul_pow, pow_add a, pow_add b, sq, mul_pow]; ring
      _ = (2 * π : ℂ) ^ (1 + (2 * r + (k - 1))) * (-1 : ℂ) ^ r * Complex.I ^ (-(k : ℤ)) := by
          rw [h2pi_exp, hnegI2, hnegI]
      _ = (-1 : ℂ) ^ r * (2 * π) * Complex.I ^ (-(k : ℤ)) * (2 * π : ℂ) ^ (2 * r + (k - 1)) := by
          rw [pow_add, pow_one]; ring
  have hAB_real : ((B / A) ^ (((k : ℝ) - 1) / 2)) * (Real.sqrt (A * B)) ^ (2 * r + (k - 1)) =
      A ^ r * B ^ (r + (k - 1)) := by
    have hAB_pos : 0 < A * B := mul_pos hA hB
    rw [Real.div_rpow hB.le hA.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul hAB_pos.le, Real.mul_rpow hA.le hB.le]
    have h1 : (A ^ (((k : ℝ) - 1) / 2))⁻¹ * A ^ ((1 / 2 : ℝ) * ((2 * r + (k - 1) : ℕ) : ℝ)) = A ^ r := by
      rw [← Real.rpow_neg hA.le, ← Real.rpow_add hA, ← Real.rpow_natCast]
      congr 1; push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; ring
    have h2 : B ^ (((k : ℝ) - 1) / 2) * B ^ ((1 / 2 : ℝ) * ((2 * r + (k - 1) : ℕ) : ℝ)) =
        B ^ (r + (k - 1)) := by
      rw [← Real.rpow_add hB, ← Real.rpow_natCast]
      congr 1; push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; ring
    calc B ^ (((k : ℝ) - 1) / 2) / A ^ (((k : ℝ) - 1) / 2) *
          (A ^ ((1 / 2 : ℝ) * ((2 * r + (k - 1) : ℕ) : ℝ)) *
            B ^ ((1 / 2 : ℝ) * ((2 * r + (k - 1) : ℕ) : ℝ)))
        = ((A ^ (((k : ℝ) - 1) / 2))⁻¹ * A ^ ((1 / 2 : ℝ) * ((2 * r + (k - 1) : ℕ) : ℝ))) *
          (B ^ (((k : ℝ) - 1) / 2) * B ^ ((1 / 2 : ℝ) * ((2 * r + (k - 1) : ℕ) : ℝ))) := by
            rw [div_eq_mul_inv]; ring
      _ = A ^ r * B ^ (r + (k - 1)) := by rw [h1, h2]
  have hAB_C : (((B / A) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) *
      (((Real.sqrt (A * B) : ℝ) : ℂ) ^ (2 * r + (k - 1))) = (A : ℂ) ^ r * (B : ℂ) ^ (r + (k - 1)) := by
    exact_mod_cast hAB_real
  have h4pi : (((4 * π * Real.sqrt (A * B) : ℝ) : ℂ) / 2) =
      (2 * π : ℂ) * ((Real.sqrt (A * B) : ℝ) : ℂ) := by push_cast; ring
  rw [h4pi]
  calc (-2 * π * Complex.I * (A : ℂ)) ^ r / (r.factorial : ℂ) *
        ((-2 * π * Complex.I) ^ (k + r) * (B : ℂ) ^ (r + (k - 1)) / ((r + (k - 1)).factorial : ℂ))
      = ((-2 * π * Complex.I) ^ r * (-2 * π * Complex.I) ^ (k + r)) *
        ((A : ℂ) ^ r * (B : ℂ) ^ (r + (k - 1))) /
        ((r.factorial : ℂ) * ((r + (k - 1)).factorial : ℂ)) := by rw [mul_pow]; ring
    _ = ((-1 : ℂ) ^ r * (2 * π) * Complex.I ^ (-(k : ℤ)) * (2 * π : ℂ) ^ (2 * r + (k - 1))) *
        ((((B / A) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) *
          ((Real.sqrt (A * B) : ℝ) : ℂ) ^ (2 * r + (k - 1))) /
        ((r.factorial : ℂ) * ((r + (k - 1)).factorial : ℂ)) := by rw [hI_pow, ← hAB_C]
    _ = _ := by rw [mul_pow]; ring

/-- **Vanishing of Bruhat-Cell Integral for `B ≤ 0`** (needed for `a_0(P_m) = 0`):
For `k ≥ 2`, `A > 0`, `B ≤ 0`, `y > 0`, the Bruhat-cell integral vanishes identically. -/
theorem besselJ_bruhat_integral_of_nonpos {k : ℕ} (hk : 2 ≤ k) {A B y : ℝ}
    (hA : 0 < A) (hB : B ≤ 0) (hy : 0 < y) :
    (∫ u : ℝ, ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(k : ℤ)) *
      Complex.exp (-2 * π * Complex.I *
        ((A : ℂ) / ((u : ℂ) + (y : ℂ) * Complex.I) + (B : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I)))) = 0 := by
  rw [besselJ_bruhat_integral_tsum hk hA B hy]
  simp [not_lt.mpr hB]

/-! ## 3. Concrete Non-Vacuity Witness (`non-vacuity witness check`) -/

/-- Witness: concrete Bruhat-cell Bessel integral at `k = 4`, `A = B = y = 1`. -/
example :
    (∫ u : ℝ, ((u : ℂ) + Complex.I) ^ (-(4 : ℤ)) *
      Complex.exp (-2 * π * Complex.I * (1 / ((u : ℂ) + Complex.I) + ((u : ℂ) + Complex.I)))) =
      2 * π * Complex.besselJ (3 : ℕ) ((4 * π : ℝ) : ℂ) := by
  have h := besselJ_bruhat_integral (k := 4) (by omega) zero_lt_one zero_lt_one zero_lt_one
  have hI4 : (Complex.I : ℂ) ^ (-(4 : ℤ)) = 1 := by
    rw [zpow_neg, show (4 : ℤ) = (4 : ℕ) by rfl, zpow_natCast, Complex.I_pow_four, inv_one]
  simpa [hI4] using h

end Foundations.LibGL2
