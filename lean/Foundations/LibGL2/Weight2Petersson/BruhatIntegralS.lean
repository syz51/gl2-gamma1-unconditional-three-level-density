/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Foundations.LibGL2.BesselIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Hecke `s`-Regularized Bruhat-Cell Integral `I_B(y, s; A)` (`k = 2`)

Defines and analyzes the weight-`2` Hecke `s`-regularized Bruhat-cell Fourier integral
`bruhatIntegralS y s A B = ∫ u : ℝ, (u + iy)^(-2) (u² + y²)^(-s) exp(-2πi (A/(u+iy) + B u)) du`:

* `bruhatIntegralS_zero_pos` & `bruhatIntegralS_zero_nonpos`: exact `s = 0` evaluation via
  `LibGL2.BesselIntegral.besselJ_bruhat_integral` (`J₁(4π √(AB)) e^{-2π B y}` for `B > 0`, `0` for `B ≤ 0`).
* `integrable_sq_add_rpow_neg` & `integrable_bruhatIntegrandS`: explicit `L¹` integrability and
  quantitative `(u² + y²)^{-p}` integral bound.
* `differentiableOn_bruhatIntegralS`: holomorphicity in `s` on the half-plane `Re(s) > -1/2`.
-/

set_option autoImplicit false

namespace Foundations.LibGL2.Weight2Petersson

open Complex Real MeasureTheory Set Filter Topology
open Foundations.LibGL2
open scoped Real BigOperators

/-! ## 1. Definition, Exact `s = 0` Bessel `J₁` Evaluation & Elementary `L¹` Integrability -/

/-- The `s`-regularized weight-`2` Bruhat-cell integrand on `ℝ`. -/
noncomputable def bruhatIntegrandS (y : ℝ) (s : ℂ) (A B : ℝ) (u : ℝ) : ℂ :=
  ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(2 : ℤ)) *
    (((u ^ 2 + y ^ 2 : ℝ) : ℂ) ^ (-s)) *
    Complex.exp (-2 * π * Complex.I * ((A : ℂ) / ((u : ℂ) + (y : ℂ) * Complex.I) + (B : ℂ) * (u : ℂ)))

/-- The `s`-regularized weight-`2` Bruhat-cell integral `I_B(y, s; A)`. -/
noncomputable def bruhatIntegralS (y : ℝ) (s : ℂ) (A B : ℝ) : ℂ :=
  ∫ u : ℝ, bruhatIntegrandS y s A B u

lemma add_mul_I_ne_zero {y : ℝ} (hy : 0 < y) (u : ℝ) : (u : ℂ) + (y : ℂ) * Complex.I ≠ 0 := by
  intro h; have := congrArg Complex.im h; simp at this; linarith

lemma norm_add_mul_I {y : ℝ} (u : ℝ) : ‖(u : ℂ) + (y : ℂ) * Complex.I‖ = Real.sqrt (u ^ 2 + y ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]

lemma norm_exp_neg_two_pi_I_div_le_one {y A : ℝ} (hy : 0 < y) (hA : 0 ≤ A) (u : ℝ) :
    ‖Complex.exp (-2 * π * Complex.I * ((A : ℂ) / ((u : ℂ) + (y : ℂ) * Complex.I)))‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  have hpos : 0 < u ^ 2 + y ^ 2 := by positivity
  have hdiv : (A : ℂ) / ((u : ℂ) + (y : ℂ) * Complex.I) =
      ((A * u / (u ^ 2 + y ^ 2) : ℝ) : ℂ) + ((-(A * y) / (u ^ 2 + y ^ 2) : ℝ) : ℂ) * Complex.I := by
    have hne := add_mul_I_ne_zero hy u
    have hsq : ((u : ℂ) ^ 2 + (y : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hpos.ne'
    push_cast; field_simp [hne, hsq]
    linear_combination ((A : ℂ) * (y : ℂ) ^ 2) * Complex.I_sq
  rw [hdiv]
  set X : ℝ := A * u / (u ^ 2 + y ^ 2)
  set Y : ℝ := -(A * y) / (u ^ 2 + y ^ 2)
  have hre : (-2 * π * Complex.I * ((X : ℂ) + (Y : ℂ) * Complex.I)).re = 2 * π * Y := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre]
  have hY : Y ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hA hy.le)) hpos.le
  nlinarith [Real.pi_pos]

/-- For any `w : ℂ` with `w.re ≤ 0`, `‖exp w - 1‖ ≤ ‖w‖`. -/
lemma norm_exp_sub_one_le_of_re_nonpos {w : ℂ} (hw : w.re ≤ 0) :
    ‖Complex.exp w - 1‖ ≤ ‖w‖ := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * w)) (w * Complex.exp ((t : ℂ) * w)) t := fun t _ => by
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * w) w t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
    simpa [mul_comm] using h1.cexp
  have hint : IntervalIntegrable (fun t : ℝ => w * Complex.exp ((t : ℂ) * w)) volume 0 1 :=
    (continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hftc
  rw [← hftc]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t : ℝ => w * Complex.exp ((t : ℂ) * w)) (C := ‖w‖) fun t ht => by
    rw [Set.uIoc_of_le zero_le_one] at ht
    rw [norm_mul, Complex.norm_exp]
    have hre : ((t : ℂ) * w).re ≤ 0 := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos ht.1.le hw
    exact mul_le_of_le_one_right (norm_nonneg w) (Real.exp_le_one_iff.mpr hre)
  exact hbd.trans (by norm_num)

/-- Explicit integrability and `L¹` bound for `u ↦ (u² + y²)^(-p)` when `1/2 < p` and `0 < y`. -/
lemma integrable_sq_add_rpow_neg {y p : ℝ} (hy : 0 < y) (hp : 1 / 2 < p) :
    Integrable (fun u : ℝ => (u ^ 2 + y ^ 2) ^ (-p)) volume ∧
      ∫ u : ℝ, (u ^ 2 + y ^ 2) ^ (-p) ≤ 2 * (1 + (2 * p - 1)⁻¹) * y ^ (1 - 2 * p) := by
  have hp2 : 0 < 2 * p - 1 := by linarith
  have hcont : Continuous fun u : ℝ => (u ^ 2 + y ^ 2) ^ (-p) :=
    ((continuous_id.pow 2).add continuous_const).rpow_const fun u =>
      Or.inl (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_pos hy)))
  have hIoi : IntegrableOn (fun u : ℝ => u ^ (-(2 * p))) (Ioi y) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hy
  have hIoi_int : ∫ u in Ioi y, u ^ (-(2 * p)) = (2 * p - 1)⁻¹ * y ^ (1 - 2 * p) := by
    rw [integral_Ioi_rpow_of_lt (by linarith) hy]
    have hden : -(2 * p) + 1 = -(2 * p - 1) := by ring
    rw [hden, neg_div_neg_eq, div_eq_inv_mul]; congr 2; ring
  have hright : IntegrableOn (fun u : ℝ => (u ^ 2 + y ^ 2) ^ (-p)) (Ioi y) volume := by
    refine hIoi.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := lt_trans hy hu
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    calc (u ^ 2 + y ^ 2) ^ (-p) ≤ (u ^ 2) ^ (-p) :=
          Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hu0) (by linarith [sq_nonneg y]) (by linarith)
      _ = u ^ (-(2 * p)) := by rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu0.le]; congr 1; push_cast; ring
  have hleft : IntegrableOn (fun u : ℝ => (u ^ 2 + y ^ 2) ^ (-p)) (Iio (-y)) volume := by
    have hpre : Neg.neg ⁻¹' Ioi y = Iio (-y) := by ext u; simp
    rw [← hpre]
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun u : ℝ => (u ^ 2 + y ^ 2) ^ (-p)) (s := Ioi y) |>.mpr hright
    exact hcomp.congr_fun (fun u _ => by simp) (measurableSet_Iio.congr hpre.symm)
  have hmid : IntegrableOn (fun u : ℝ => (u ^ 2 + y ^ 2) ^ (-p)) (Icc (-y) y) volume :=
    hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hcov : Iio (-y) ∪ Icc (-y) y ∪ Ioi y = Set.univ := by
    ext u; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, Set.mem_univ, iff_true]
    by_cases h1 : u < -y
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : u ≤ y
      · exact Or.inl (Or.inr ⟨not_lt.mp h1, h2⟩)
      · exact Or.inr (not_le.mp h2)
  have hint : Integrable (fun u : ℝ => (u ^ 2 + y ^ 2) ^ (-p)) volume := by
    rw [← integrableOn_univ, ← hcov]
    exact (hleft.union hmid).union hright
  refine ⟨hint, ?_⟩
  have hd1 : Disjoint (Iio (-y)) (Icc (-y) y) := Set.disjoint_left.mpr fun u h1 h2 => by
    rw [Set.mem_Iio] at h1; rw [Set.mem_Icc] at h2; linarith
  have hd2 : Disjoint (Iio (-y) ∪ Icc (-y) y) (Ioi y) := Set.disjoint_left.mpr fun u h1 h2 => by
    rw [Set.mem_Ioi] at h2
    rcases h1 with h | h
    · rw [Set.mem_Iio] at h; linarith
    · rw [Set.mem_Icc] at h; linarith
  have hsplit : ∫ u : ℝ, (u ^ 2 + y ^ 2) ^ (-p) =
      (∫ u in Iio (-y), (u ^ 2 + y ^ 2) ^ (-p)) +
      (∫ u in Icc (-y) y, (u ^ 2 + y ^ 2) ^ (-p)) +
      (∫ u in Ioi y, (u ^ 2 + y ^ 2) ^ (-p)) := by
    rw [← setIntegral_univ, ← hcov,
      setIntegral_union hd2 measurableSet_Ioi (hleft.union hmid) hright,
      setIntegral_union hd1 measurableSet_Icc hleft hmid]
  have hleft_eq : ∫ u in Iio (-y), (u ^ 2 + y ^ 2) ^ (-p) = ∫ u in Ioi y, (u ^ 2 + y ^ 2) ^ (-p) := by
    have hpre : Neg.neg ⁻¹' Ioi y = Iio (-y) := by ext u; simp
    rw [← hpre]
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (fun u : ℝ => (u ^ 2 + y ^ 2) ^ (-p)) (Ioi y)
    simpa [neg_sq] using hmp
  have hright_le : ∫ u in Ioi y, (u ^ 2 + y ^ 2) ^ (-p) ≤ (2 * p - 1)⁻¹ * y ^ (1 - 2 * p) := by
    rw [← hIoi_int]
    refine setIntegral_mono_on hright hIoi measurableSet_Ioi fun u hu => ?_
    have hu0 : 0 < u := lt_trans hy hu
    calc (u ^ 2 + y ^ 2) ^ (-p) ≤ (u ^ 2) ^ (-p) :=
          Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hu0) (by linarith [sq_nonneg y]) (by linarith)
      _ = u ^ (-(2 * p)) := by rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu0.le]; congr 1; push_cast; ring
  have hmid_le : ∫ u in Icc (-y) y, (u ^ 2 + y ^ 2) ^ (-p) ≤ 2 * y ^ (1 - 2 * p) := by
    have hpt : ∀ u ∈ Icc (-y) y, (u ^ 2 + y ^ 2) ^ (-p) ≤ y ^ (-(2 * p)) := fun u _ => by
      calc (u ^ 2 + y ^ 2) ^ (-p) ≤ (y ^ 2) ^ (-p) :=
            Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hy) (by linarith [sq_nonneg u]) (by linarith)
        _ = y ^ (-(2 * p)) := by rw [← Real.rpow_natCast y 2, ← Real.rpow_mul hy.le]; congr 1; push_cast; ring
    have h1 := setIntegral_mono_on hmid (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hpt
    rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
      show y - -y = 2 * y by ring, ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at h1
    calc _ ≤ (2 * y) * y ^ (-(2 * p)) := h1
      _ = 2 * (y ^ (1 : ℝ) * y ^ (-(2 * p))) := by rw [Real.rpow_one]; ring
      _ = 2 * y ^ (1 - 2 * p) := by rw [← Real.rpow_add hy, sub_eq_add_neg]
  rw [hsplit, hleft_eq]
  linarith

/-- Exact `s = 0` evaluation of `bruhatIntegralS` for `A > 0, B > 0, y > 0` via `J₁`. -/
theorem bruhatIntegralS_zero_pos {y A B : ℝ} (hy : 0 < y) (hA : 0 < A) (hB : 0 < B) :
    bruhatIntegralS y 0 A B =
      Complex.exp (-((2 * π * B * y : ℝ) : ℂ)) *
        (2 * π * Complex.I ^ (-(2 : ℤ)) * (((B / A) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          Complex.besselJ ((1 : ℕ) : ℂ) ((4 * π * Real.sqrt (A * B) : ℝ) : ℂ)) := by
  unfold bruhatIntegralS
  have hrew : ∀ u : ℝ, bruhatIntegrandS y 0 A B u =
      Complex.exp (-((2 * π * B * y : ℝ) : ℂ)) *
        (((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(2 : ℤ)) *
          Complex.exp (-2 * π * Complex.I *
            ((A : ℂ) / ((u : ℂ) + (y : ℂ) * Complex.I) + (B : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I)))) := fun u => by
    simp only [bruhatIntegrandS, neg_zero, Complex.cpow_zero, mul_one]
    rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast
    linear_combination (2 * π * (B : ℂ) * (y : ℂ)) * Complex.I_sq
  simp_rw [hrew, integral_const_mul]
  have hJ := besselJ_bruhat_integral (k := 2) le_rfl hA hB hy
  have hexp : (((2 : ℕ) : ℝ) - 1) / 2 = (1 / 2 : ℝ) := by norm_num
  rw [hexp] at hJ
  simpa using congrArg (Complex.exp (-((2 * π * B * y : ℝ) : ℂ)) * ·) hJ

/-- Exact `s = 0` vanishing of `bruhatIntegralS` for `A > 0, B ≤ 0, y > 0`. -/
theorem bruhatIntegralS_zero_nonpos {y A B : ℝ} (hy : 0 < y) (hA : 0 < A) (hB : B ≤ 0) :
    bruhatIntegralS y 0 A B = 0 := by
  unfold bruhatIntegralS
  have hrew : ∀ u : ℝ, bruhatIntegrandS y 0 A B u =
      Complex.exp (-((2 * π * B * y : ℝ) : ℂ)) *
        (((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(2 : ℤ)) *
          Complex.exp (-2 * π * Complex.I *
            ((A : ℂ) / ((u : ℂ) + (y : ℂ) * Complex.I) + (B : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I)))) := fun u => by
    simp only [bruhatIntegrandS, neg_zero, Complex.cpow_zero, mul_one]
    rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast
    linear_combination (2 * π * (B : ℂ) * (y : ℂ)) * Complex.I_sq
  simp_rw [hrew, integral_const_mul]
  have h0 : ∫ u : ℝ, ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(2 : ℤ)) *
      Complex.exp (-2 * π * Complex.I *
        ((A : ℂ) / ((u : ℂ) + (y : ℂ) * Complex.I) + (B : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I))) = 0 := by
    simpa using besselJ_bruhat_integral_of_nonpos (k := 2) le_rfl hA hB hy
  rw [h0, mul_zero]

/-! ## 2. Holomorphicity in `s` on `Re(s) > -1/2` -/

lemma integrable_bruhatIntegrandS {y A : ℝ} (hy : 0 < y) (hA : 0 ≤ A) (B : ℝ)
    {s : ℂ} (hs : -(1 / 2 : ℝ) < s.re) :
    Integrable (bruhatIntegrandS y s A B) volume := by
  have hcont : Continuous (bruhatIntegrandS y s A B) := by
    unfold bruhatIntegrandS
    have h1 : Continuous fun u : ℝ => ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(2 : ℤ)) :=
      (Complex.continuous_ofReal.add continuous_const).zpow₀ _ fun u => Or.inl (add_mul_I_ne_zero hy u)
    have h2 : Continuous fun u : ℝ => ((u ^ 2 + y ^ 2 : ℝ) : ℂ) ^ (-s) := by
      refine Continuous.cpow (Complex.continuous_ofReal.comp ((continuous_id.pow 2).add continuous_const))
        continuous_const fun u => Complex.mem_slitPlane_iff.mpr (Or.inl (by simp only [Complex.ofReal_re]; positivity))
    have h3 : Continuous fun u : ℝ =>
        Complex.exp (-2 * π * Complex.I * ((A : ℂ) / ((u : ℂ) + (y : ℂ) * Complex.I) + (B : ℂ) * (u : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul
        ((continuous_const.div (Complex.continuous_ofReal.add continuous_const) (add_mul_I_ne_zero hy)).add
          (continuous_const.mul Complex.continuous_ofReal)))
    exact (h1.mul h2).mul h3
  refine (integrable_sq_add_rpow_neg hy (p := 1 + s.re) (by linarith)).1.mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => ?_)
  have hpos : 0 < u ^ 2 + y ^ 2 := by positivity
  have hnorm_u : ‖((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(2 : ℤ))‖ = (u ^ 2 + y ^ 2) ^ (-(1 : ℝ)) := by
    rw [norm_zpow, norm_add_mul_I, zpow_neg, zpow_two, Real.mul_self_sqrt hpos.le, Real.rpow_neg_one]
  have hnorm_s : ‖((u ^ 2 + y ^ 2 : ℝ) : ℂ) ^ (-s)‖ = (u ^ 2 + y ^ 2) ^ (-s.re) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]; simp
  have hnorm_e : ‖Complex.exp (-2 * π * Complex.I * ((A : ℂ) / ((u : ℂ) + (y : ℂ) * Complex.I) + (B : ℂ) * (u : ℂ)))‖ ≤ 1 := by
    rw [mul_add, Complex.exp_add, norm_mul]
    have hB1 : ‖Complex.exp (-2 * π * Complex.I * ((B : ℂ) * (u : ℂ)))‖ = 1 := by
      rw [show -2 * π * Complex.I * ((B : ℂ) * (u : ℂ)) = (((-2 * π * B * u : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [hB1, mul_one]; exact norm_exp_neg_two_pi_I_div_le_one hy hA u
  unfold bruhatIntegrandS
  rw [norm_mul, norm_mul, hnorm_u, hnorm_s, ← Real.rpow_add hpos, show (-1 : ℝ) + -s.re = -(1 + s.re) by ring]
  exact mul_le_of_le_one_right (Real.rpow_nonneg hpos.le _) hnorm_e

/-- **Holomorphicity of `s ↦ bruhatIntegralS y s A B` on `{s : ℂ | -1/2 < s.re}`:** -/
theorem differentiableOn_bruhatIntegralS {y A : ℝ} (hy : 0 < y) (hA : 0 ≤ A) (B : ℝ) :
    DifferentiableOn ℂ (fun s => bruhatIntegralS y s A B) {s : ℂ | -(1 / 2 : ℝ) < s.re} := by
  intro s₀ hs₀
  have hgap : 0 < s₀.re + 1 / 2 := by simp only [Set.mem_ofPred_eq] at hs₀; linarith
  let δ : ℝ := (s₀.re + 1 / 2) / 3
  have hδ : 0 < δ := by positivity
  let F : ℂ → ℝ → ℂ := fun s u => bruhatIntegrandS y s A B u
  let F' : ℂ → ℝ → ℂ := fun s u => -Complex.log ((u ^ 2 + y ^ 2 : ℝ) : ℂ) * bruhatIntegrandS y s A B u
  have hlog_bd : ∀ t : ℝ, 0 < t → |Real.log t| ≤ δ⁻¹ * (t ^ δ + t ^ (-δ)) := fun t ht => by
    have h1 : Real.log t ≤ δ⁻¹ * t ^ δ := by
      have hle := Real.add_one_le_exp (δ * Real.log t)
      have hexp : Real.exp (δ * Real.log t) = t ^ δ := by rw [Real.rpow_def_of_pos ht, mul_comm]
      rw [hexp] at hle
      have : δ * Real.log t ≤ t ^ δ := by linarith
      exact (le_inv_mul_iff₀ hδ).mpr this
    have h2 : -Real.log t ≤ δ⁻¹ * t ^ (-δ) := by
      have hle := Real.add_one_le_exp (δ * Real.log t⁻¹)
      have hexp : Real.exp (δ * Real.log t⁻¹) = t ^ (-δ) := by
        rw [Real.rpow_def_of_pos ht, Real.log_inv]; congr 1; ring
      rw [hexp, Real.log_inv] at hle
      have : δ * (-Real.log t) ≤ t ^ (-δ) := by linarith
      exact (le_inv_mul_iff₀ hδ).mpr this
    exact abs_le.mpr ⟨by linarith [mul_nonneg (inv_nonneg.mpr hδ.le) (Real.rpow_nonneg ht.le δ)],
      by linarith [mul_nonneg (inv_nonneg.mpr hδ.le) (Real.rpow_nonneg ht.le (-δ))]⟩
  let bound : ℝ → ℝ := fun u =>
    2 * δ⁻¹ * ((u ^ 2 + y ^ 2) ^ (-(1 + s₀.re - 2 * δ)) + (u ^ 2 + y ^ 2) ^ (-(1 + s₀.re + 2 * δ)))
  have hbound_int : Integrable bound volume := by
    have h1 := (integrable_sq_add_rpow_neg hy (p := 1 + s₀.re - 2 * δ) (by simp only [δ]; linarith)).1
    have h2 := (integrable_sq_add_rpow_neg hy (p := 1 + s₀.re + 2 * δ) (by simp only [δ]; linarith)).1
    exact (h1.add h2).const_mul (2 * δ⁻¹)
  have hmeas_F : ∀ s, AEStronglyMeasurable (F s) volume := fun s => by
    have hcont : Continuous (F s) := by
      unfold F bruhatIntegrandS
      have h1 : Continuous fun u : ℝ => ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(2 : ℤ)) :=
        (Complex.continuous_ofReal.add continuous_const).zpow₀ _ fun u => Or.inl (add_mul_I_ne_zero hy u)
      have h2 : Continuous fun u : ℝ => ((u ^ 2 + y ^ 2 : ℝ) : ℂ) ^ (-s) :=
        Continuous.cpow (Complex.continuous_ofReal.comp ((continuous_id.pow 2).add continuous_const))
          continuous_const fun u => Complex.mem_slitPlane_iff.mpr (Or.inl (by simp only [Complex.ofReal_re]; positivity))
      have h3 : Continuous fun u : ℝ =>
          Complex.exp (-2 * π * Complex.I * ((A : ℂ) / ((u : ℂ) + (y : ℂ) * Complex.I) + (B : ℂ) * (u : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul
          ((continuous_const.div (Complex.continuous_ofReal.add continuous_const) (add_mul_I_ne_zero hy)).add
            (continuous_const.mul Complex.continuous_ofReal)))
      exact (h1.mul h2).mul h3
    exact hcont.aestronglyMeasurable
  have hmeas_F' : AEStronglyMeasurable (F' s₀) volume := by
    have hlog_c : Continuous fun u : ℝ => -Complex.log ((u ^ 2 + y ^ 2 : ℝ) : ℂ) := by
      refine Continuous.neg (Continuous.clog (Complex.continuous_ofReal.comp ((continuous_id.pow 2).add continuous_const))
        fun u => Complex.mem_slitPlane_iff.mpr (Or.inl (by simp only [Complex.ofReal_re]; positivity)))
    exact hlog_c.aestronglyMeasurable.mul (hmeas_F s₀)
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hδ)
    (Filter.Eventually.of_forall hmeas_F) (integrable_bruhatIntegrandS hy hA B hs₀) hmeas_F'
    (Filter.Eventually.of_forall fun u s hs => by
      have hpos : 0 < u ^ 2 + y ^ 2 := by positivity
      have hsre : s₀.re - δ ≤ s.re := by
        have hdist : ‖s - s₀‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs
        have := (abs_le.mp ((Complex.abs_re_le_norm (s - s₀)).trans hdist.le)).1
        simp only [Complex.sub_re] at this; linarith
      have hsre_hi : s.re ≤ s₀.re + δ := by
        have hdist : ‖s - s₀‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs
        have := (abs_le.mp ((Complex.abs_re_le_norm (s - s₀)).trans hdist.le)).2
        simp only [Complex.sub_re] at this; linarith
      have hF_norm : ‖bruhatIntegrandS y s A B u‖ ≤ (u ^ 2 + y ^ 2) ^ (-(1 + s.re)) := by
        have hnorm_u : ‖((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(2 : ℤ))‖ = (u ^ 2 + y ^ 2) ^ (-(1 : ℝ)) := by
          rw [norm_zpow, norm_add_mul_I, zpow_neg, zpow_two, Real.mul_self_sqrt hpos.le, Real.rpow_neg_one]
        have hnorm_s : ‖((u ^ 2 + y ^ 2 : ℝ) : ℂ) ^ (-s)‖ = (u ^ 2 + y ^ 2) ^ (-s.re) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]; simp
        have hnorm_e : ‖Complex.exp (-2 * π * Complex.I * ((A : ℂ) / ((u : ℂ) + (y : ℂ) * Complex.I) + (B : ℂ) * (u : ℂ)))‖ ≤ 1 := by
          rw [mul_add, Complex.exp_add, norm_mul]
          have hB1 : ‖Complex.exp (-2 * π * Complex.I * ((B : ℂ) * (u : ℂ)))‖ = 1 := by
            rw [show -2 * π * Complex.I * ((B : ℂ) * (u : ℂ)) = (((-2 * π * B * u : ℝ) : ℂ) * Complex.I) by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I]
          rw [hB1, mul_one]; exact norm_exp_neg_two_pi_I_div_le_one hy hA u
        unfold bruhatIntegrandS
        rw [norm_mul, norm_mul, hnorm_u, hnorm_s, ← Real.rpow_add hpos, show (-1 : ℝ) + -s.re = -(1 + s.re) by ring]
        exact mul_le_of_le_one_right (Real.rpow_nonneg hpos.le _) hnorm_e
      have hpow_le : ∀ t : ℝ, 0 < t →
          (t ^ δ + t ^ (-δ)) * t ^ (-(1 + s.re)) ≤
            2 * (t ^ (-(1 + s₀.re - 2 * δ)) + t ^ (-(1 + s₀.re + 2 * δ))) := fun t ht => by
        rw [add_mul, ← Real.rpow_add ht, ← Real.rpow_add ht]
        by_cases ht1 : 1 ≤ t
        · have h1 : t ^ (δ + -(1 + s.re)) ≤ t ^ (-(1 + s₀.re - 2 * δ)) :=
            Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
          have h2 : t ^ (-δ + -(1 + s.re)) ≤ t ^ (-(1 + s₀.re - 2 * δ)) :=
            Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
          linarith [Real.rpow_nonneg ht.le (-(1 + s₀.re + 2 * δ))]
        · have ht1' : t ≤ 1 := le_of_not_ge ht1
          have h1 : t ^ (δ + -(1 + s.re)) ≤ t ^ (-(1 + s₀.re + 2 * δ)) :=
            Real.rpow_le_rpow_of_exponent_ge ht ht1' (by linarith)
          have h2 : t ^ (-δ + -(1 + s.re)) ≤ t ^ (-(1 + s₀.re + 2 * δ)) :=
            Real.rpow_le_rpow_of_exponent_ge ht ht1' (by linarith)
          linarith [Real.rpow_nonneg ht.le (-(1 + s₀.re - 2 * δ))]
      simp only [F', norm_mul, norm_neg, ← Complex.ofReal_log hpos.le, Complex.norm_real, Real.norm_eq_abs]
      calc |Real.log (u ^ 2 + y ^ 2)| * ‖bruhatIntegrandS y s A B u‖
          ≤ (δ⁻¹ * ((u ^ 2 + y ^ 2) ^ δ + (u ^ 2 + y ^ 2) ^ (-δ))) * (u ^ 2 + y ^ 2) ^ (-(1 + s.re)) :=
            mul_le_mul (hlog_bd _ hpos) hF_norm (norm_nonneg _) (by positivity)
        _ = δ⁻¹ * (((u ^ 2 + y ^ 2) ^ δ + (u ^ 2 + y ^ 2) ^ (-δ)) * (u ^ 2 + y ^ 2) ^ (-(1 + s.re))) := by ring
        _ ≤ δ⁻¹ * (2 * ((u ^ 2 + y ^ 2) ^ (-(1 + s₀.re - 2 * δ)) + (u ^ 2 + y ^ 2) ^ (-(1 + s₀.re + 2 * δ)))) :=
            mul_le_mul_of_nonneg_left (hpow_le _ hpos) (inv_nonneg.mpr hδ.le)
        _ = bound u := by simp only [bound]; ring)
    hbound_int
    (Filter.Eventually.of_forall fun u s _ => by
      have hne : ((u ^ 2 + y ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      have hd : HasDerivAt (fun w : ℂ => ((u ^ 2 + y ^ 2 : ℝ) : ℂ) ^ (-w))
          (-(((u ^ 2 + y ^ 2 : ℝ) : ℂ) ^ (-s) * Complex.log ((u ^ 2 + y ^ 2 : ℝ) : ℂ))) s := by
        simpa [mul_neg] using ((hasDerivAt_id s).neg).const_cpow (Or.inl hne)
      have hmul := (hd.const_mul (((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(2 : ℤ)))).mul_const
        (Complex.exp (-2 * π * Complex.I * ((A : ℂ) / ((u : ℂ) + (y : ℂ) * Complex.I) + (B : ℂ) * (u : ℂ))))
      have hmul' : HasDerivAt (fun w : ℂ => F w u) (F' s u) s := by
        have heq : ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(2 : ℤ)) *
            -(((u ^ 2 + y ^ 2 : ℝ) : ℂ) ^ (-s) * Complex.log ((u ^ 2 + y ^ 2 : ℝ) : ℂ)) *
            Complex.exp (-2 * π * Complex.I * ((A : ℂ) / ((u : ℂ) + (y : ℂ) * Complex.I) + (B : ℂ) * (u : ℂ))) =
            F' s u := by
          simp only [F', bruhatIntegrandS]; ring
        rw [← heq]; exact hmul
      exact hmul')
  exact hderiv.2.differentiableAt.differentiableWithinAt

/-! ## 3. General Twice-IBP Lemmas Against `exp(-2πi B u)` -/

/-- General integration by parts on `ℝ` against `exp(-2πi B u)` (`B ≠ 0`). -/
lemma integral_ibp_exp_osc {f f' : ℝ → ℂ} {B : ℝ} (hB : B ≠ 0)
    (hderiv : ∀ u : ℝ, HasDerivAt f (f' u) u)
    (hf_int : Integrable f volume) (hf'_int : Integrable f' volume)
    (hf_top : Tendsto f atTop (𝓝 0)) (hf_bot : Tendsto f atBot (𝓝 0)) :
    ∫ u : ℝ, f u * Complex.exp (-2 * π * Complex.I * (B : ℂ) * (u : ℂ)) =
      (2 * π * Complex.I * (B : ℂ))⁻¹ *
        ∫ u : ℝ, f' u * Complex.exp (-2 * π * Complex.I * (B : ℂ) * (u : ℂ)) := by
  let c : ℂ := -2 * π * Complex.I * (B : ℂ)
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hB)
  have hce : ∀ u : ℝ, ‖Complex.exp (c * (u : ℂ))‖ = 1 := fun u => by
    rw [show c * (u : ℂ) = (((-2 * π * B * u : ℝ) : ℂ) * Complex.I) by simp only [c]; push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hfE_int : Integrable (fun u : ℝ => f u * Complex.exp (c * (u : ℂ))) volume :=
    hf_int.norm.mono' (hf_int.aestronglyMeasurable.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u => by rw [norm_mul, hce u, mul_one])
  have hf'E_int : Integrable (fun u : ℝ => f' u * Complex.exp (c * (u : ℂ))) volume :=
    hf'_int.norm.mono' (hf'_int.aestronglyMeasurable.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u => by rw [norm_mul, hce u, mul_one])
  have hG_deriv : ∀ u : ℝ, HasDerivAt (fun x : ℝ => f x * (Complex.exp (c * (x : ℂ)) / c))
      (f u * Complex.exp (c * (u : ℂ)) + f' u * (Complex.exp (c * (u : ℂ)) / c)) u := fun u => by
    have hE : HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c) (Complex.exp (c * (u : ℂ))) u := by
      have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul c
      simpa [mul_div_cancel_right₀ _ hc] using h1.cexp.div_const c
    convert (hderiv u).mul hE using 1; ring
  have hG_top : Tendsto (fun x : ℝ => f x * (Complex.exp (c * (x : ℂ)) / c)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) ((hf_top.norm.div_const ‖c‖).trans (by simp))
    rw [norm_mul, norm_div, hce x, mul_one_div]
  have hG_bot : Tendsto (fun x : ℝ => f x * (Complex.exp (c * (x : ℂ)) / c)) atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) ((hf_bot.norm.div_const ‖c‖).trans (by simp))
    rw [norm_mul, norm_div, hce x, mul_one_div]
  have hsum_int : Integrable (fun u : ℝ => f u * Complex.exp (c * (u : ℂ)) +
      f' u * (Complex.exp (c * (u : ℂ)) / c)) volume :=
    hfE_int.add ((hf'E_int.div_const c).congr (Filter.Eventually.of_forall fun u => by ring))
  have h0 := integral_of_hasDerivAt_of_tendsto hG_deriv hsum_int hG_bot hG_top
  rw [sub_self, integral_add hfE_int ((hf'E_int.div_const c).congr (Filter.Eventually.of_forall fun u => by ring))] at h0
  have hdiv_eq : ∫ u : ℝ, f' u * (Complex.exp (c * (u : ℂ)) / c) =
      (∫ u : ℝ, f' u * Complex.exp (c * (u : ℂ))) / c := by
    rw [← integral_div]; exact integral_congr_ae (Filter.Eventually.of_forall fun u => by ring)
  rw [hdiv_eq] at h0
  have hneg_c : -c = 2 * π * Complex.I * (B : ℂ) := by simp only [c]; ring
  calc ∫ u : ℝ, f u * Complex.exp (c * (u : ℂ))
      = -((∫ u : ℝ, f' u * Complex.exp (c * (u : ℂ))) / c) := eq_neg_of_add_eq_zero_left h0
    _ = (2 * π * Complex.I * (B : ℂ))⁻¹ * ∫ u : ℝ, f' u * Complex.exp (c * (u : ℂ)) := by
        rw [← hneg_c, div_eq_inv_mul, ← neg_mul, inv_neg]

/-- Twice-integrated-by-parts norm bound against `exp(-2πi B u)` (`B ≠ 0`). -/
lemma norm_integral_exp_osc_le_ibp2 {f f' f'' : ℝ → ℂ} {B : ℝ} (hB : B ≠ 0)
    (hd1 : ∀ u, HasDerivAt f (f' u) u) (hd2 : ∀ u, HasDerivAt f' (f'' u) u)
    (hf : Integrable f volume) (hf' : Integrable f' volume) (hf'' : Integrable f'' volume)
    (hft : Tendsto f atTop (𝓝 0)) (hfb : Tendsto f atBot (𝓝 0))
    (hf't : Tendsto f' atTop (𝓝 0)) (hf'b : Tendsto f' atBot (𝓝 0)) :
    ‖∫ u : ℝ, f u * Complex.exp (-2 * π * Complex.I * (B : ℂ) * (u : ℂ))‖ ≤
      (4 * π ^ 2 * B ^ 2)⁻¹ * ∫ u : ℝ, ‖f'' u‖ := by
  rw [integral_ibp_exp_osc hB hd1 hf hf' hft hfb,
    integral_ibp_exp_osc hB hd2 hf' hf'' hf't hf'b, norm_mul, norm_mul]
  have hnorm_inv : ‖(2 * π * Complex.I * (B : ℂ))⁻¹‖ = (2 * π * |B|)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_inv]
  have hsq : (2 * π * |B|)⁻¹ * (2 * π * |B|)⁻¹ = (4 * π ^ 2 * B ^ 2)⁻¹ := by
    rw [← mul_inv]; congr 1; rw [show 2 * π * |B| * (2 * π * |B|) = 4 * π ^ 2 * |B| ^ 2 by ring, sq_abs]
  rw [← mul_assoc, hsq]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans (le_of_eq ?_)) (by positivity)
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  rw [norm_mul, show -2 * π * Complex.I * (B : ℂ) * (u : ℂ) = (((-2 * π * B * u : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-! ## 4. Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: exact `s = 0` evaluation at `y = 1, A = 1, B = 1` (giving `J₁(4π)`),
exact vanishing at `B = 0`, and holomorphicity on `Re(s) > -1/2`. -/
example :
    bruhatIntegralS 1 0 1 1 =
      Complex.exp (-((2 * π : ℝ) : ℂ)) *
        (2 * π * Complex.I ^ (-(2 : ℤ)) * Complex.besselJ ((1 : ℕ) : ℂ) ((4 * π : ℝ) : ℂ)) ∧
    bruhatIntegralS 1 0 1 0 = 0 ∧
    DifferentiableOn ℂ (fun s => bruhatIntegralS 1 s 1 1) {s : ℂ | -(1 / 2 : ℝ) < s.re} := by
  refine ⟨?_, bruhatIntegralS_zero_nonpos zero_lt_one zero_lt_one le_rfl,
    differentiableOn_bruhatIntegralS zero_lt_one zero_le_one 1⟩
  simpa using bruhatIntegralS_zero_pos zero_lt_one zero_lt_one zero_lt_one

end Foundations.LibGL2.Weight2Petersson
