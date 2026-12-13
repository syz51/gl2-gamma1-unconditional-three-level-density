/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-GL2` ` Eisenstein Series):
1. Level-1 completed Eisenstein series `completedEisenstein1 z s = 1/(2(s-1)) - 1/(2s) +
   ½ ∫₁^∞ (Θ_z(t) - 1) (t^{s-1} + t^{-s}) dt`:
   - Exact functional equation `completedEisenstein1_functional_equation`: `E₁*(z, 1 - s) = E₁*(z, s)`,
   - Entirety of the regular part `differentiable_completedEisensteinReg`,
   - Exact Mellin–Dirichlet identity `completedEisenstein1_eq_mellin`:
     `E₁*(z, s) = π⁻ˢ Γ(s) ζ(2s) E₁(z, s)` for all `Re s > 1`.
2. Level-`q` Möbius-sieved completed Eisenstein series
   `completedEisenstein q z s = q⁻ˢ ∑_{a ∣ q} μ(a) a⁻ˢ E₁*((q/a) z, s)`:
   - Exact pole decomposition `completedEisenstein_pole_decomp` isolating the `z`-independent
     simple poles at `s = 1` and `s = 0` from the entire regular part `completedEisensteinRegLevel`,
   - Exact evaluation `eisensteinPoleCoeff_at_one`: `c_q(1) = φ(q) / (2 q²)`,
   - Exact residue `completedEisenstein_residue_one`: `lim_{s → 1} (s - 1) E_q*(z, s) = φ(q) / (2 q²)`,
   - Exact level-1 volume match `completedEisenstein1_residue_eq_inv_vol`:
     `(1 / 2) / (π⁻¹ Γ(1) ζ(2)) = 3 / π = eisensteinResidue 1 = 1 / vol(𝒟)`.
-/
import Foundations.LibGL2.EisensteinTheta
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

set_option autoImplicit false

namespace Foundations.LibGL2

open MeasureTheory Complex UpperHalfPlane ModularGroup CongruenceSubgroup Filter Set
open scoped MatrixGroups Modular Real Topology BigOperators ArithmeticFunction

/-! ## 1. Completed Level-1 Eisenstein Series `E₁*(z, s)`: Holomorphy & Functional Equation -/

/-- Entire regular part of `E₁*(z, s)`: `½ ∫_1^∞ (Θ_z(t) - 1) (t^{s-1} + t^{-s}) dt`. -/
noncomputable def completedEisensteinReg (z : ℍ) (s : ℂ) : ℂ :=
  (1 / 2 : ℂ) * ∫ t in Ioi (1 : ℝ),
    ((epsteinTheta z t - 1 : ℝ) : ℂ) * ((t : ℂ) ^ (s - 1) + (t : ℂ) ^ (-s))

/-- Completed level-1 Eisenstein series `E₁*(z, s) = 1/(2(s-1)) - 1/(2s) + E₁^{*,reg}(z, s)`. -/
noncomputable def completedEisenstein1 (z : ℍ) (s : ℂ) : ℂ :=
  1 / (2 * (s - 1)) - 1 / (2 * s) + completedEisensteinReg z s

lemma completedEisensteinReg_functional_equation (z : ℍ) (s : ℂ) :
    completedEisensteinReg z (1 - s) = completedEisensteinReg z s := by
  unfold completedEisensteinReg
  apply congrArg ((1 / 2 : ℂ) * ·)
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  apply congrArg (((epsteinTheta z t - 1 : ℝ) : ℂ) * ·)
  rw [show (1 - s) - 1 = -s by ring, show -(1 - s) = s - 1 by ring, add_comm]

/-- **Exact Functional Equation of `E₁*(z, s)` for ALL `s ∈ ℂ`:** -/
theorem completedEisenstein1_functional_equation (z : ℍ) (s : ℂ) :
    completedEisenstein1 z (1 - s) = completedEisenstein1 z s := by
  unfold completedEisenstein1
  rw [completedEisensteinReg_functional_equation]
  have h1 : 1 / (2 * ((1 - s) - 1)) - 1 / (2 * (1 - s)) = 1 / (2 * (s - 1)) - 1 / (2 * s) := by
    by_cases hs0 : s = 0
    · subst hs0; norm_num
    · by_cases hs1 : s = 1
      · subst hs1; norm_num
      · field_simp [hs0, sub_ne_zero.mpr (Ne.symm hs1), sub_ne_zero.mpr hs1]; ring
  rw [h1]

/-- Scaled Gamma integrability on `(0, ∞)`: `exp(-a t) * t^{r - 1}` is integrable for `a, r > 0`. -/
lemma integrableOn_Ioi_exp_neg_mul_rpow {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => Real.exp (-a * t) * t ^ (r - 1)) (Ioi (0 : ℝ)) volume := by
  have hG := Real.GammaIntegral_convergent hr
  have hsc : IntegrableOn (fun t : ℝ => Real.exp (-(a * t)) * (a * t) ^ (r - 1)) (Ioi (0 : ℝ)) volume := by
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine ((integrable_indicator_iff measurableSet_Ioi).mpr hG |>.comp_mul_left' ha.ne').congr
      (Filter.Eventually.of_forall fun t => ?_)
    by_cases ht : 0 < t
    · simp [Set.indicator_of_mem (Set.mem_Ioi.mpr ht),
        Set.indicator_of_mem (Set.mem_Ioi.mpr (mul_pos ha ht))]
    · have hat : ¬ (0 < a * t) := by rwa [mul_pos_iff_of_pos_left ha]
      simp [Set.indicator_of_notMem (by simpa [Set.mem_Ioi] using ht : t ∉ Ioi (0 : ℝ)),
        Set.indicator_of_notMem (by simpa [Set.mem_Ioi] using hat : a * t ∉ Ioi (0 : ℝ))]
  refine IntegrableOn.congr_fun (hsc.const_mul ((a ^ (r - 1))⁻¹)) (fun t ht => ?_) measurableSet_Ioi
  have ha_ne : a ^ (r - 1) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  rw [Real.mul_rpow ha.le (Set.mem_Ioi.mp ht).le, neg_mul]
  field_simp [ha_ne]

/-- Real Gamma scaling `∫_0^∞ exp(-a t) t^{r-1} dt = a^{-r} Γ(r)` for `a, r > 0`. -/
lemma integral_Ioi_exp_neg_mul_rpow {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-a * t) * t ^ (r - 1) = a ^ (-r) * Real.Gamma r := by
  rw [Real.Gamma_eq_integral hr]
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ => Real.exp (-u) * u ^ (r - 1)) 0 ha
  rw [mul_zero] at hsub
  have ha_ne : a ^ (r - 1) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  have heq : (∫ t in Ioi (0 : ℝ), Real.exp (-a * t) * t ^ (r - 1)) =
      (a ^ (r - 1))⁻¹ * ∫ t in Ioi (0 : ℝ), Real.exp (-(a * t)) * (a * t) ^ (r - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [Real.mul_rpow ha.le (Set.mem_Ioi.mp ht).le, neg_mul]; field_simp [ha_ne]
  rw [heq, hsub, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [← Real.rpow_neg ha.le, ← Real.rpow_neg_one, ← Real.rpow_add ha]
  congr 1; ring

/-- Exponential-decay integrability of `t^A * exp(-c t)` on `(1, ∞)` for `c > 0`. -/
lemma integrableOn_Ioi_one_rpow_mul_exp_neg {c : ℝ} (hc : 0 < c) (A : ℝ) :
    IntegrableOn (fun t : ℝ => t ^ A * Real.exp (-c * t)) (Ioi (1 : ℝ)) volume := by
  have hbase := (integrableOn_Ioi_exp_neg_mul_rpow hc (by linarith [le_max_right A 0] : 0 < max A 0 + 1)).mono_set
    (Ioi_subset_Ioi zero_le_one)
  refine hbase.mono' ((ContinuousOn.mul (continuousOn_id.rpow_const fun t ht => Or.inl (lt_trans zero_lt_one ht).ne')
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).aestronglyMeasurable
      measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht1 : 1 ≤ t := (Set.mem_Ioi.mp ht).le
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (le_trans zero_le_one ht1) _) (Real.exp_pos _).le),
    add_sub_cancel_right, mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le ht1 (le_max_left A 0)) (Real.exp_pos _).le

private lemma continuousOn_ofReal_log :
    ContinuousOn (fun t : ℝ => Complex.log (t : ℂ)) (Ioi (0 : ℝ)) := by
  refine (Complex.continuous_ofReal.comp_continuousOn
    (Real.continuousOn_log.mono fun t ht => (Set.mem_Ioi.mp ht).ne')).congr fun t ht => ?_
  exact (Complex.ofReal_log (Set.mem_Ioi.mp ht).le).symm

lemma continuousOn_ofReal_cpow_const (s : ℂ) :
    ContinuousOn (fun t : ℝ => (t : ℂ) ^ s) (Ioi (0 : ℝ)) := by
  refine (Complex.continuous_exp.comp_continuousOn
    (continuousOn_ofReal_log.mul (continuousOn_const (c := s)))).congr fun t ht => ?_
  exact Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp ht).ne') s

private lemma integrableOn_epsteinTheta_cpow_Ioi_one (z : ℍ) (w : ℂ) :
    IntegrableOn (fun t : ℝ => ((epsteinTheta z t - 1 : ℝ) : ℂ) * (t : ℂ) ^ w) (Ioi (1 : ℝ)) volume := by
  have hc : 0 < π * epsteinMin z / 2 := by linarith [mul_pos Real.pi_pos (epsteinMin_pos z)]
  refine ((integrableOn_Ioi_one_rpow_mul_exp_neg hc w.re).const_mul (epsteinDecayConst z)).mono' ?_ ?_
  · exact ((Complex.continuous_ofReal.comp_continuousOn
        (((continuous_epsteinTheta z).mono (Ioi_subset_Ioi zero_le_one)).sub continuousOn_const)).mul
      ((continuousOn_ofReal_cpow_const w).mono (Ioi_subset_Ioi zero_le_one))).aestronglyMeasurable
      measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 < t := Set.mem_Ioi.mp ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (epsteinTheta_sub_one_nonneg z ht0),
      Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    calc (epsteinTheta z t - 1) * t ^ w.re
        ≤ (epsteinDecayConst z * Real.exp (-(π * epsteinMin z / 2) * t)) * t ^ w.re := by
          gcongr; exact epsteinTheta_sub_one_le_exp z ht1.le
      _ = epsteinDecayConst z * (t ^ w.re * Real.exp (-(π * epsteinMin z / 2) * t)) := by ring

/-- **Entirety of `completedEisensteinReg z` on ALL of `ℂ`:** -/
theorem differentiable_completedEisensteinReg (z : ℍ) :
    Differentiable ℂ (completedEisensteinReg z) := by
  intro s₀
  unfold completedEisensteinReg
  refine DifferentiableAt.const_mul ?_ _
  let F : ℂ → ℝ → ℂ := fun s t =>
    ((epsteinTheta z t - 1 : ℝ) : ℂ) * ((t : ℂ) ^ (s - 1) + (t : ℂ) ^ (-s))
  let F' : ℂ → ℝ → ℂ := fun s t =>
    ((epsteinTheta z t - 1 : ℝ) : ℂ) *
      ((t : ℂ) ^ (s - 1) * Complex.log (t : ℂ) - (t : ℂ) ^ (-s) * Complex.log (t : ℂ))
  let R : ℝ := |s₀.re| + 2
  let bound : ℝ → ℝ := fun t =>
    epsteinDecayConst z * (2 * (t ^ (R + 1) * Real.exp (-(π * epsteinMin z / 2) * t)))
  have hc : 0 < π * epsteinMin z / 2 := by linarith [mul_pos Real.pi_pos (epsteinMin_pos z)]
  have hθ_cont : ContinuousOn (fun t : ℝ => ((epsteinTheta z t - 1 : ℝ) : ℂ)) (Ioi (1 : ℝ)) :=
    Complex.continuous_ofReal.comp_continuousOn
      (((continuous_epsteinTheta z).mono (Ioi_subset_Ioi zero_le_one)).sub continuousOn_const)
  have hmeas : ∀ s : ℂ, AEStronglyMeasurable (F s) (volume.restrict (Ioi (1 : ℝ))) := fun s =>
    (hθ_cont.mul (((continuousOn_ofReal_cpow_const (s - 1)).mono (Ioi_subset_Ioi zero_le_one)).add
      ((continuousOn_ofReal_cpow_const (-s)).mono (Ioi_subset_Ioi zero_le_one)))).aestronglyMeasurable
      measurableSet_Ioi
  have hbound_int : Integrable bound (volume.restrict (Ioi (1 : ℝ))) :=
    ((integrableOn_Ioi_one_rpow_mul_exp_neg hc (R + 1)).const_mul 2).const_mul (epsteinDecayConst z)
  have hF_int : Integrable (F s₀) (volume.restrict (Ioi (1 : ℝ))) :=
    IntegrableOn.congr_fun ((integrableOn_epsteinTheta_cpow_Ioi_one z (s₀ - 1)).add
      (integrableOn_epsteinTheta_cpow_Ioi_one z (-s₀))) (fun t _ => by simp only [F, Pi.add_apply]; ring)
      measurableSet_Ioi
  have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Ioi (1 : ℝ))) := by
    have hlog := continuousOn_ofReal_log.mono (Ioi_subset_Ioi zero_le_one)
    exact (hθ_cont.mul ((((continuousOn_ofReal_cpow_const (s₀ - 1)).mono (Ioi_subset_Ioi zero_le_one)).mul hlog).sub
      (((continuousOn_ofReal_cpow_const (-s₀)).mono (Ioi_subset_Ioi zero_le_one)).mul hlog))).aestronglyMeasurable
      measurableSet_Ioi
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ zero_lt_one)
    (Filter.Eventually.of_forall hmeas) hF_int hF'_meas
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hs
      have ht1 : 1 < t := Set.mem_Ioi.mp ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht1
      have hsre : |s.re| ≤ |s₀.re| + 1 := by
        have hdist : ‖s - s₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs
        have hre : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀)
        have htri : |s.re| ≤ |s.re - s₀.re| + |s₀.re| := by
          calc |s.re| = |(s.re - s₀.re) + s₀.re| := by ring_nf
            _ ≤ |s.re - s₀.re| + |s₀.re| := abs_add_le _ _
        linarith
      have hlog_le : ‖Complex.log (t : ℂ)‖ ≤ t := by
        rw [← Complex.ofReal_log ht0.le, Complex.norm_real,
          Real.norm_of_nonneg (Real.log_nonneg ht1.le)]
        linarith [Real.log_le_sub_one_of_pos ht0]
      have hbd_pow : ∀ w : ℂ, w.re ≤ R → ‖(t : ℂ) ^ w * Complex.log (t : ℂ)‖ ≤ t ^ (R + 1) := fun w hw => by
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
        calc t ^ w.re * ‖Complex.log (t : ℂ)‖ ≤ t ^ R * t :=
              mul_le_mul (Real.rpow_le_rpow_of_exponent_le ht1.le hw) hlog_le (norm_nonneg _) (by positivity)
          _ = t ^ (R + 1) := (Real.rpow_add_one ht0.ne' R).symm
      have h1 := hbd_pow (s - 1) (by simp [R]; linarith [le_abs_self s.re])
      have h2 := hbd_pow (-s) (by simp [R]; linarith [neg_le_abs s.re])
      have hθ_norm : ‖((epsteinTheta z t - 1 : ℝ) : ℂ)‖ ≤
          epsteinDecayConst z * Real.exp (-(π * epsteinMin z / 2) * t) := by
        rw [Complex.norm_real, Real.norm_of_nonneg (epsteinTheta_sub_one_nonneg z ht0)]
        exact epsteinTheta_sub_one_le_exp z ht1.le
      have hsub_norm : ‖(t : ℂ) ^ (s - 1) * Complex.log (t : ℂ) - (t : ℂ) ^ (-s) * Complex.log (t : ℂ)‖ ≤
          t ^ (R + 1) + t ^ (R + 1) := (norm_sub_le _ _).trans (add_le_add h1 h2)
      calc ‖F' s t‖ = ‖((epsteinTheta z t - 1 : ℝ) : ℂ)‖ *
              ‖(t : ℂ) ^ (s - 1) * Complex.log (t : ℂ) - (t : ℂ) ^ (-s) * Complex.log (t : ℂ)‖ := norm_mul _ _
        _ ≤ (epsteinDecayConst z * Real.exp (-(π * epsteinMin z / 2) * t)) * (t ^ (R + 1) + t ^ (R + 1)) :=
            mul_le_mul hθ_norm hsub_norm (norm_nonneg _)
              (mul_nonneg (epsteinDecayConst_pos z).le (Real.exp_pos _).le)
        _ = bound t := by simp only [bound]; ring)
    hbound_int
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s _
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_trans zero_lt_one (Set.mem_Ioi.mp ht)).ne'
      have hd1 : HasDerivAt (fun w : ℂ => (t : ℂ) ^ (w - 1)) ((t : ℂ) ^ (s - 1) * Complex.log (t : ℂ)) s := by
        simpa using ((hasDerivAt_id s).sub_const (1 : ℂ)).const_cpow (Or.inl htC)
      have hd2 : HasDerivAt (fun w : ℂ => (t : ℂ) ^ (-w)) (-((t : ℂ) ^ (-s) * Complex.log (t : ℂ))) s := by
        simpa [mul_neg] using ((hasDerivAt_id s).neg).const_cpow (Or.inl htC)
      simpa [F, F', sub_eq_add_neg] using (hd1.add hd2).const_mul ((epsteinTheta z t - 1 : ℝ) : ℂ))
  exact hderiv.2.differentiableAt

/-! ## 2. Exact Mellin–Dirichlet Identity `E₁*(z, s) = π⁻ˢ Γ(s) ζ(2s) E₁(z, s)` -/

/-- Exact Gamma integral `∫_{0}^∞ exp(-a t) t^{s-1} dt = a^{-s} Γ(s)` for `a > 0, Re s > 0`. -/
lemma integral_Ioi_exp_neg_mul_cpow {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Ioi (0 : ℝ), ((Real.exp (-a * t) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1) =
      (a : ℂ) ^ (-s) * Complex.Gamma s := by
  rw [Complex.Gamma_eq_integral hs]
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ => ((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ (s - 1)) 0 ha
  rw [mul_zero] at hsub
  have heq : (∫ t in Ioi (0 : ℝ), ((Real.exp (-a * t) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)) =
      (a : ℂ) ^ (-(s - 1)) *
        ∫ t in Ioi (0 : ℝ), ((Real.exp (-(a * t)) : ℝ) : ℂ) * ((a * t : ℝ) : ℂ) ^ (s - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have hcancel : (a : ℂ) ^ (-(s - 1)) * (a : ℂ) ^ (s - 1) = 1 := by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ha.ne'), neg_add_cancel, Complex.cpow_zero]
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ha.le (Set.mem_Ioi.mp ht).le, neg_mul]
    calc ((Real.exp (-(a * t)) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)
        = 1 * (((Real.exp (-(a * t)) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)) := (one_mul _).symm
      _ = ((a : ℂ) ^ (-(s - 1)) * (a : ℂ) ^ (s - 1)) *
            (((Real.exp (-(a * t)) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)) := by rw [hcancel]
      _ = _ := by ring
  rw [heq, hsub, Complex.real_smul, ← mul_assoc]
  congr 1
  rw [Complex.ofReal_inv, ← Complex.cpow_neg_one,
    ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ha.ne')]
  congr 1; ring

private lemma completedEisenstein1_eq_half_mellin (z : ℍ) {s : ℂ} (hs : 1 < s.re) :
    completedEisenstein1 z s =
      (1 / 2 : ℂ) * ∫ t in Ioi (0 : ℝ), ((epsteinTheta z t - 1 : ℝ) : ℂ) * (t : ℂ) ^ (s - 1) := by
  have hs_ne0 : s ≠ 0 := fun h => by rw [h] at hs; simp at hs; linarith
  have hs_ne1 : s - 1 ≠ 0 := fun h => by
    have hre : s.re = 1 := by rw [sub_eq_zero.mp h]; simp
    linarith
  have hIoc01 : IntegrableOn (fun t : ℝ => ((epsteinTheta z t - 1 : ℝ) : ℂ) * (t : ℂ) ^ (s - 1))
      (Ioc (0 : ℝ) 1) volume := by
    refine ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s.re - 2)).1.const_mul
      (1 + epsteinDecayConst z)).mono' ?_ ?_
    · exact ((Complex.continuous_ofReal.comp_continuousOn
          (((continuous_epsteinTheta z).mono Ioc_subset_Ioi_self).sub continuousOn_const)).mul
        ((continuousOn_ofReal_cpow_const (s - 1)).mono Ioc_subset_Ioi_self)).aestronglyMeasurable
        measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 < t := ht.1
      have htinv : 1 ≤ t⁻¹ := (one_le_inv₀ ht0).mpr ht.2
      have hΘ_bd : epsteinTheta z t - 1 ≤ (1 + epsteinDecayConst z) * t⁻¹ := by
        rw [epsteinTheta_functional_equation z ht0]
        have h1 := epsteinTheta_sub_one_le_exp z htinv
        have hexp1 : Real.exp (-(π * epsteinMin z / 2) * t⁻¹) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
            (by linarith [mul_pos Real.pi_pos (epsteinMin_pos z)]) (inv_nonneg.mpr ht0.le))
        have hΘinv : epsteinTheta z t⁻¹ ≤ 1 + epsteinDecayConst z := by nlinarith [epsteinDecayConst_pos z]
        linarith [mul_le_mul_of_nonneg_left hΘinv (inv_nonneg.mpr ht0.le)]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (epsteinTheta_sub_one_nonneg z ht0),
        Complex.norm_cpow_eq_rpow_re_of_pos ht0, show (s - 1).re = s.re - 1 by simp]
      calc (epsteinTheta z t - 1) * t ^ (s.re - 1)
          ≤ ((1 + epsteinDecayConst z) * t⁻¹) * t ^ (s.re - 1) :=
            mul_le_mul_of_nonneg_right hΘ_bd (Real.rpow_nonneg ht0.le _)
        _ = (1 + epsteinDecayConst z) * (t ^ (-1 : ℝ) * t ^ (s.re - 1)) := by rw [Real.rpow_neg_one]; ring
        _ = (1 + epsteinDecayConst z) * t ^ (s.re - 2) := by rw [← Real.rpow_add ht0]; congr 2; ring
  have hIoi1 := integrableOn_epsteinTheta_cpow_Ioi_one z (s - 1)
  have hIoi1_neg := integrableOn_epsteinTheta_cpow_Ioi_one z (-s)
  rw [(Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hIoc01 hIoi1]
  have h01 : ∫ t in Ioc (0 : ℝ) 1, ((epsteinTheta z t - 1 : ℝ) : ℂ) * (t : ℂ) ^ (s - 1) =
      1 / (s - 1) - 1 / s +
        ∫ u in Ioi (1 : ℝ), ((epsteinTheta z u - 1 : ℝ) : ℂ) * (u : ℂ) ^ (-s) := by
    have himg : Inv.inv '' Ioi (1 : ℝ) = Ioo (0 : ℝ) 1 := by
      ext t; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
      exact ⟨fun ⟨u, hu, h⟩ => h ▸ ⟨inv_pos.mpr (lt_trans zero_lt_one hu), inv_lt_one_of_one_lt₀ hu⟩,
        fun ⟨ht0, ht1⟩ => ⟨t⁻¹, (one_lt_inv₀ ht0).mpr ht1, inv_inv t⟩⟩
    have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (f := Inv.inv) (f' := fun u : ℝ => -(u ^ 2)⁻¹)
      (fun u (hu : u ∈ Ioi (1 : ℝ)) => (hasDerivAt_inv (lt_trans zero_lt_one hu).ne').hasDerivWithinAt)
      (fun _ _ _ _ h => inv_injective h)
      (fun t => ((epsteinTheta z t - 1 : ℝ) : ℂ) * (t : ℂ) ^ (s - 1))
    rw [himg, ← MeasureTheory.integral_Ioc_eq_integral_Ioo] at hcov
    rw [hcov]
    have hrew : ∀ u ∈ Ioi (1 : ℝ),
        |-(u ^ 2)⁻¹| • (((epsteinTheta z u⁻¹ - 1 : ℝ) : ℂ) * ((u⁻¹ : ℝ) : ℂ) ^ (s - 1)) =
          ((epsteinTheta z u - 1 : ℝ) : ℂ) * (u : ℂ) ^ (-s) + ((u : ℂ) ^ (-s) - (u : ℂ) ^ (-s - 1)) := by
      intro u hu
      have hu0 : 0 < u := lt_trans zero_lt_one hu
      have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
      rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hu0)), Complex.real_smul,
        epsteinTheta_functional_equation z (inv_pos.mpr hu0), inv_inv]
      have hcpow : ((u⁻¹ : ℝ) : ℂ) ^ (s - 1) = (u : ℂ) ^ (1 - s) := by
        rw [Complex.ofReal_inv, Complex.inv_cpow _ _ (by
          rw [Complex.arg_ofReal_of_nonneg hu0.le]; exact Real.pi_ne_zero.symm), ← Complex.cpow_neg]
        congr 1; ring
      have hu2 : (((u ^ 2)⁻¹ : ℝ) : ℂ) = (u : ℂ) ^ (-2 : ℂ) := by
        rw [Complex.ofReal_inv, Complex.ofReal_pow, ← Complex.cpow_natCast (u : ℂ) 2,
          ← Complex.cpow_neg]; norm_num
      rw [hcpow, hu2]
      have h1 : (u : ℂ) ^ (-2 : ℂ) * ((u : ℂ) * (u : ℂ) ^ (1 - s)) = (u : ℂ) ^ (-s) := by
        have hu1 : (u : ℂ) * (u : ℂ) ^ (1 - s) = (u : ℂ) ^ (2 - s) := by
          rw [show (2 - s : ℂ) = 1 + (1 - s) by ring, Complex.cpow_add _ _ huC, Complex.cpow_one]
        rw [hu1, ← Complex.cpow_add _ _ huC]; congr 1; ring
      have h2 : (u : ℂ) ^ (-2 : ℂ) * (u : ℂ) ^ (1 - s) = (u : ℂ) ^ (-s - 1) := by
        rw [← Complex.cpow_add _ _ huC]; congr 1; ring
      push_cast
      calc (u : ℂ) ^ (-2 : ℂ) * (((u : ℂ) * (epsteinTheta z u : ℂ) - 1) * (u : ℂ) ^ (1 - s))
          = ((epsteinTheta z u : ℂ) - 1) * ((u : ℂ) ^ (-2 : ℂ) * ((u : ℂ) * (u : ℂ) ^ (1 - s))) +
              ((u : ℂ) ^ (-2 : ℂ) * ((u : ℂ) * (u : ℂ) ^ (1 - s)) -
                (u : ℂ) ^ (-2 : ℂ) * (u : ℂ) ^ (1 - s)) := by ring
        _ = _ := by rw [h1, h2]
    rw [setIntegral_congr_fun measurableSet_Ioi hrew]
    have hint2 : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (-s)) (Ioi (1 : ℝ)) volume :=
      integrableOn_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one
    have hint3 : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) volume :=
      integrableOn_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one
    have hint23 : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (-s) - (u : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) volume :=
      hint2.sub hint3
    rw [integral_add hIoi1_neg hint23, integral_sub hint2 hint3,
      integral_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one,
      integral_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one]
    have h1 : -((1 : ℝ) : ℂ) ^ (-s + 1) / (-s + 1) = 1 / (s - 1) := by
      simp only [Complex.ofReal_one, Complex.one_cpow]
      rw [show -s + 1 = -(s - 1) by ring, neg_div_neg_eq]
    have h2 : -((1 : ℝ) : ℂ) ^ (-s - 1 + 1) / (-s - 1 + 1) = 1 / s := by
      simp only [Complex.ofReal_one, Complex.one_cpow]
      rw [show -s - 1 + 1 = -s by ring, neg_div_neg_eq]
    rw [h1, h2]; ring
  rw [h01]; unfold completedEisenstein1 completedEisensteinReg
  have hcomb : (∫ u in Ioi (1 : ℝ), ((epsteinTheta z u - 1 : ℝ) : ℂ) * (u : ℂ) ^ (-s)) +
      (∫ t in Ioi (1 : ℝ), ((epsteinTheta z t - 1 : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)) =
      ∫ t in Ioi (1 : ℝ), ((epsteinTheta z t - 1 : ℝ) : ℂ) * ((t : ℂ) ^ (s - 1) + (t : ℂ) ^ (-s)) := by
    rw [add_comm, ← integral_add hIoi1 hIoi1_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by ring
  rw [show (1 : ℂ) / (2 * (s - 1)) = (1 / 2 : ℂ) * (1 / (s - 1)) by rw [one_div_mul_one_div],
    show (1 : ℂ) / (2 * s) = (1 / 2 : ℂ) * (1 / s) by rw [one_div_mul_one_div]]
  linear_combination -(1 / 2 : ℂ) * hcomb

private lemma summable_epstein_mellin_norm (z : ℍ) {s : ℂ} (hs : 1 < s.re) :
    Summable fun p : {p : ℤ × ℤ // p ≠ (0, 0)} =>
      (π * epsteinQuad z p.1.1 p.1.2) ^ (-s.re) * Real.Gamma s.re := by
  have hs0 : 0 < s.re := lt_trans zero_lt_one hs
  rw [← nzIntPairEquiv.summable_iff]
  have hzetaR : Summable fun g : ℕ+ => ((g.1 : ℝ) ^ (2 * s.re))⁻¹ :=
    (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 2 * s.re)).comp_injective PNat.coe_injective
  have heisR : Summable fun r : PoincareBottomRow 1 => (poincareRep r • z : ℍ).im ^ s.re :=
    (summable_eisensteinSeries 1 z hs).norm.congr fun r =>
      Complex.norm_cpow_eq_rpow_re_of_pos (poincareRep r • z : ℍ).im_pos s
  have hpair := hzetaR.mul_of_nonneg heisR (fun _ => by positivity)
    (fun _ => Real.rpow_nonneg (poincareRep _ • z : ℍ).im_pos.le _)
  have hbool : Summable fun x : Bool × ℕ+ × PoincareBottomRow 1 =>
      (π ^ (-s.re) * Real.Gamma s.re) *
        (((x.2.1.1 : ℝ) ^ (2 * s.re))⁻¹ * (poincareRep x.2.2 • z : ℍ).im ^ s.re) := by
    rw [summable_prod_of_nonneg (fun _ => mul_nonneg (mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _)
      (Real.Gamma_pos_of_pos hs0).le) (mul_nonneg (by positivity)
      (Real.rpow_nonneg (poincareRep _ • z : ℍ).im_pos.le _)))]
    exact ⟨fun _ => hpair.mul_left _, Summable.of_finite⟩
  refine hbool.congr fun x => ?_
  dsimp only [Function.comp_apply]
  rw [epsteinQuad_nzIntPairEquiv z x]
  have hg0 : (0 : ℝ) < (x.2.1.1 : ℝ) := Nat.cast_pos.mpr x.2.1.2
  have him0 : (0 : ℝ) < (poincareRep x.2.2 • z : ℍ).im := (poincareRep x.2.2 • z : ℍ).im_pos
  have hpow1 : (π * ((x.2.1.1 : ℝ) ^ 2 * ((poincareRep x.2.2 • z : ℍ).im)⁻¹)) ^ (-s.re) =
      π ^ (-s.re) * (((x.2.1.1 : ℝ) ^ (2 * s.re))⁻¹ * (poincareRep x.2.2 • z : ℍ).im ^ s.re) := by
    rw [Real.mul_rpow Real.pi_pos.le (by positivity),
      Real.mul_rpow (sq_nonneg _) (inv_nonneg.mpr him0.le),
      Real.inv_rpow him0.le, Real.rpow_neg him0.le, inv_inv,
      ← Real.rpow_natCast (x.2.1.1 : ℝ) 2, ← Real.rpow_mul hg0.le,
      show ((2 : ℕ) : ℝ) * (-s.re) = -(2 * s.re) by push_cast; ring,
      Real.rpow_neg hg0.le]
  rw [hpow1]; ring

/-- **Exact Mellin–Dirichlet Identity for `E₁*(z, s)` (`Re s > 1`):**
`completedEisenstein1 z s = π^{-s} Γ(s) ζ(2s) E₁(z, s)`. -/
theorem completedEisenstein1_eq_mellin (z : ℍ) {s : ℂ} (hs : 1 < s.re) :
    completedEisenstein1 z s =
      (π : ℂ) ^ (-s) * Complex.Gamma s * riemannZeta (2 * s) * eisensteinSeries 1 z s := by
  have hs0 : 0 < s.re := lt_trans zero_lt_one hs
  have hs_ne0 : s ≠ 0 := fun h => by rw [h] at hs0; simp at hs0
  rw [completedEisenstein1_eq_half_mellin z hs]
  have hpt : ∀ t ∈ Ioi (0 : ℝ),
      ((epsteinTheta z t - 1 : ℝ) : ℂ) * (t : ℂ) ^ (s - 1) =
        ∑' p : {p : ℤ × ℤ // p ≠ (0, 0)},
          ((Real.exp (-π * t * epsteinQuad z p.1.1 p.1.2) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1) := fun t ht => by
    rw [epsteinTheta_sub_one_eq_tsum z (Set.mem_Ioi.mp ht), Complex.ofReal_tsum, ← tsum_mul_right]
  rw [setIntegral_congr_fun measurableSet_Ioi hpt]
  have hsum_int : ∀ p : {p : ℤ × ℤ // p ≠ (0, 0)},
      IntegrableOn (fun t : ℝ =>
        ((Real.exp (-π * t * epsteinQuad z p.1.1 p.1.2) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1))
        (Ioi (0 : ℝ)) volume := fun p => by
    have ha : 0 < π * epsteinQuad z p.1.1 p.1.2 := mul_pos Real.pi_pos (epsteinQuad_pos_of_ne_zero z p.2)
    have hcont : Continuous (fun t : ℝ => ((Real.exp (-π * t * epsteinQuad z p.1.1 p.1.2) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        ((continuous_const.mul continuous_id).mul continuous_const))
    refine (integrableOn_Ioi_exp_neg_mul_rpow ha hs0).mono'
      ((hcont.continuousOn.mul (continuousOn_ofReal_cpow_const (s - 1))).aestronglyMeasurable
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_cpow_eq_rpow_re_of_pos (Set.mem_Ioi.mp ht),
      show (s - 1).re = s.re - 1 by simp, show -π * t * epsteinQuad z p.1.1 p.1.2 =
        -(π * epsteinQuad z p.1.1 p.1.2) * t by ring]
  have htsum_ne_top : (∑' p : {p : ℤ × ℤ // p ≠ (0, 0)},
      ∫⁻ t in Ioi (0 : ℝ), ‖((Real.exp (-π * t * epsteinQuad z p.1.1 p.1.2) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)‖ₑ) ≠ ⊤ := by
    have hlin : ∀ p : {p : ℤ × ℤ // p ≠ (0, 0)},
        (∫⁻ t in Ioi (0 : ℝ), ‖((Real.exp (-π * t * epsteinQuad z p.1.1 p.1.2) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)‖ₑ) =
          ENNReal.ofReal ((π * epsteinQuad z p.1.1 p.1.2) ^ (-s.re) * Real.Gamma s.re) := fun p => by
      have ha : 0 < π * epsteinQuad z p.1.1 p.1.2 := mul_pos Real.pi_pos (epsteinQuad_pos_of_ne_zero z p.2)
      rw [← MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm (hsum_int p)]
      congr 1
      have hrew : ∀ t ∈ Ioi (0 : ℝ),
          ‖((Real.exp (-π * t * epsteinQuad z p.1.1 p.1.2) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)‖ =
            Real.exp (-(π * epsteinQuad z p.1.1 p.1.2) * t) * t ^ (s.re - 1) := fun t ht => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          Complex.norm_cpow_eq_rpow_re_of_pos (Set.mem_Ioi.mp ht), show (s - 1).re = s.re - 1 by simp]
        congr 2; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_Ioi_exp_neg_mul_rpow ha hs0]
    simp_rw [hlin]
    have hnn : ∀ p : {p : ℤ × ℤ // p ≠ (0, 0)},
        0 ≤ (π * epsteinQuad z p.1.1 p.1.2) ^ (-s.re) * Real.Gamma s.re := fun p =>
      mul_nonneg (Real.rpow_nonneg (mul_nonneg Real.pi_pos.le (epsteinQuad_nonneg z p.1.1 p.1.2)) _)
        (Real.Gamma_pos_of_pos hs0).le
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn (summable_epstein_mellin_norm z hs)]
    exact ENNReal.ofReal_ne_top
  rw [MeasureTheory.integral_tsum (fun p => (hsum_int p).aestronglyMeasurable) htsum_ne_top]
  have heval : ∀ p : {p : ℤ × ℤ // p ≠ (0, 0)},
      (∫ t in Ioi (0 : ℝ), ((Real.exp (-π * t * epsteinQuad z p.1.1 p.1.2) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)) =
        ((π * epsteinQuad z p.1.1 p.1.2 : ℝ) : ℂ) ^ (-s) * Complex.Gamma s := fun p => by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ => by
      rw [show -π * t * epsteinQuad z p.1.1 p.1.2 = -(π * epsteinQuad z p.1.1 p.1.2) * t by ring])]
    exact integral_Ioi_exp_neg_mul_cpow (mul_pos Real.pi_pos (epsteinQuad_pos_of_ne_zero z p.2)) hs0
  rw [tsum_congr heval]
  rw [← nzIntPairEquiv.tsum_eq]
  have hterm_x : ∀ x : Bool × ℕ+ × PoincareBottomRow 1,
      ((π * epsteinQuad z (nzIntPairEquiv x).1.1 (nzIntPairEquiv x).1.2 : ℝ) : ℂ) ^ (-s) *
          Complex.Gamma s =
        ((π : ℂ) ^ (-s) * Complex.Gamma s) *
          (((x.2.1.1 : ℂ) ^ (-(2 * s))) * (((poincareRep x.2.2 • z : ℍ).im : ℝ) : ℂ) ^ s) := by
    rintro ⟨b, g, r⟩
    dsimp only
    rw [epsteinQuad_nzIntPairEquiv z (b, g, r), Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg Real.pi_pos.le (by positivity), Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (sq_nonneg _) (inv_nonneg.mpr (poincareRep r • z : ℍ).im_pos.le)]
    have hg_pow : (((g.1 : ℝ) ^ 2 : ℝ) : ℂ) ^ (-s) = (g.1 : ℂ) ^ (-(2 * s)) := by
      have hg0 : (0 : ℝ) ≤ (g.1 : ℝ) := Nat.cast_nonneg g.1
      rw [Complex.ofReal_pow, show ((g.1 : ℝ) : ℂ) ^ 2 = ((g.1 : ℝ) : ℂ) * ((g.1 : ℝ) : ℂ) by ring,
        Complex.mul_cpow_ofReal_nonneg hg0 hg0,
        ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr g.2.ne'))]
      simp only [Complex.ofReal_natCast]; congr 1; ring
    have him_pow : ((((poincareRep r • z : ℍ).im)⁻¹ : ℝ) : ℂ) ^ (-s) =
        (((poincareRep r • z : ℍ).im : ℝ) : ℂ) ^ s := by
      rw [Complex.ofReal_inv, Complex.inv_cpow _ _ (by
        rw [Complex.arg_ofReal_of_nonneg (poincareRep r • z : ℍ).im_pos.le]; exact Real.pi_ne_zero.symm),
        ← Complex.cpow_neg, neg_neg]
    rw [hg_pow, him_pow]; ring
  simp_rw [hterm_x, tsum_mul_left]
  have hzetaC : Summable fun g : ℕ+ => (g.1 : ℂ) ^ (-(2 * s)) :=
    Summable.of_norm ((Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 2 * s.re)).comp_injective
      PNat.coe_injective |>.congr fun g => by
      dsimp only [Function.comp_apply]
      rw [show (g.1 : ℂ) = ((g.1 : ℝ) : ℂ) by norm_cast,
        Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr g.2),
        show (-(2 * s)).re = -(2 * s.re) by simp, Real.rpow_neg (Nat.cast_nonneg _)]
      rfl)
  have hpairC : Summable fun x : ℕ+ × PoincareBottomRow 1 =>
      (x.1.1 : ℂ) ^ (-(2 * s)) * (((poincareRep x.2 • z : ℍ).im : ℝ) : ℂ) ^ s :=
    Summable.of_norm (by
      simpa [norm_mul] using hzetaC.norm.mul_of_nonneg (summable_eisensteinSeries 1 z hs).norm
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
  have hboolC : Summable fun x : Bool × ℕ+ × PoincareBottomRow 1 =>
      (x.2.1.1 : ℂ) ^ (-(2 * s)) * (((poincareRep x.2.2 • z : ℍ).im : ℝ) : ℂ) ^ s :=
    Summable.of_norm (by
      rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
      exact ⟨fun _ => hpairC.norm, Summable.of_finite⟩)
  rw [hboolC.tsum_prod' (fun _ => hpairC), tsum_fintype, Fintype.sum_bool, ← two_mul,
    ← hzetaC.tsum_mul_tsum (summable_eisensteinSeries 1 z hs) hpairC]
  have hzeta_eq : (∑' g : ℕ+, (g.1 : ℂ) ^ (-(2 * s))) = riemannZeta (2 * s) := by
    rw [zeta_eq_tsum_one_div_nat_cpow (by simp; linarith)]
    have h0 : (1 : ℂ) / ((0 : ℕ) : ℂ) ^ (2 * s) = 0 := by
      simp [Complex.zero_cpow (show (2 * s) ≠ 0 by intro h; exact hs_ne0 (by linear_combination h / 2))]
    rw [← tsum_subtype_eq_of_support_subset (s := {n : ℕ | 0 < n}) (by
      intro n hn; simp only [Function.mem_support, ne_eq, Set.mem_ofPred_eq] at hn ⊢
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact absurd h0 hn
      · exact hpos)]
    let e : ℕ+ ≃ {n : ℕ // n ∈ ({n : ℕ | 0 < n} : Set ℕ)} :=
      ⟨fun g => ⟨g.1, g.2⟩, fun n => ⟨n.1, n.2⟩, fun _ => rfl, fun _ => rfl⟩
    rw [← e.tsum_eq]
    exact tsum_congr fun g => by rw [one_div, ← Complex.cpow_neg]; rfl
  rw [hzeta_eq]; unfold eisensteinSeries; ring

/-! ## 3. Level-`q` Completed Eisenstein Series `E_q*(z, s)` & Exact Residue `φ(q) / (2 q²)` -/

/-- Upper half-plane dilation `z ↦ m * z` for `m ≥ 1`. -/
def scaleUHP (m : ℕ) (hm : 0 < m) (z : ℍ) : ℍ :=
  ⟨(m : ℂ) * (z : ℂ), by
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero,
      UpperHalfPlane.coe_im]
    exact mul_pos (Nat.cast_pos.mpr hm) z.im_pos⟩

/-- `z`-independent pole residue coefficient `c_q(s) = ½ q^{-s} ∑_{a ∣ q} μ(a) a^{-s}`. -/
noncomputable def eisensteinPoleCoeff (q : ℕ) (s : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (q : ℂ) ^ (-s) *
    ∑ a ∈ q.divisors, ((ArithmeticFunction.moebius a : ℤ) : ℂ) * (a : ℂ) ^ (-s)

/-- Entire regular part of `E_q*(z, s)`. -/
noncomputable def completedEisensteinRegLevel (q : ℕ) (z : ℍ) (s : ℂ) : ℂ :=
  (q : ℂ) ^ (-s) * ∑ a ∈ q.divisors,
    ((ArithmeticFunction.moebius a : ℤ) : ℂ) * (a : ℂ) ^ (-s) *
      (if h : 0 < q / a then completedEisensteinReg (scaleUHP (q / a) h z) s else 0)

/-- Completed level-`q` Eisenstein series `E_q*(z, s) = q^{-s} ∑_{a ∣ q} μ(a) a^{-s} E₁*((q/a) z, s)`. -/
noncomputable def completedEisenstein (q : ℕ) (z : ℍ) (s : ℂ) : ℂ :=
  (q : ℂ) ^ (-s) * ∑ a ∈ q.divisors,
    ((ArithmeticFunction.moebius a : ℤ) : ℂ) * (a : ℂ) ^ (-s) *
      (if h : 0 < q / a then completedEisenstein1 (scaleUHP (q / a) h z) s else 0)

/-- **Exact Pole Decomposition of `E_q*(z, s)` for ALL `q ≥ 1`, `z ∈ ℍ`, `s ∈ ℂ`:** -/
theorem completedEisenstein_pole_decomp (q : ℕ) [NeZero q] (z : ℍ) (s : ℂ) :
    completedEisenstein q z s =
      eisensteinPoleCoeff q s / (s - 1) - eisensteinPoleCoeff q s / s +
        completedEisensteinRegLevel q z s := by
  let P : ℂ := 1 / (2 * (s - 1)) - 1 / (2 * s)
  let c : ℕ → ℂ := fun a => ((ArithmeticFunction.moebius a : ℤ) : ℂ) * (a : ℂ) ^ (-s)
  let R : ℕ → ℂ := fun a => if h : 0 < q / a then completedEisensteinReg (scaleUHP (q / a) h z) s else 0
  have hL : completedEisenstein q z s = (q : ℂ) ^ (-s) * ∑ a ∈ q.divisors, (c a * P + c a * R a) := by
    unfold completedEisenstein
    apply congrArg ((q : ℂ) ^ (-s) * ·)
    refine Finset.sum_congr rfl fun a ha => ?_
    have hqa : 0 < q / a := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q))
      (Nat.dvd_of_mem_divisors ha)) (Nat.pos_of_mem_divisors ha)
    simp only [c, P, R, hqa, ↓reduceDIte, completedEisenstein1, mul_add]
  have hP : P = (1 / 2 : ℂ) / (s - 1) - (1 / 2 : ℂ) / s := by
    simp only [P, div_div]
  rw [hL, Finset.sum_add_distrib, ← Finset.sum_mul, mul_add, hP]
  change (q : ℂ) ^ (-s) * ((∑ a ∈ q.divisors, c a) * ((1 / 2 : ℂ) / (s - 1) - (1 / 2 : ℂ) / s)) +
      completedEisensteinRegLevel q z s =
    ((1 / 2 : ℂ) * (q : ℂ) ^ (-s) * ∑ a ∈ q.divisors, c a) / (s - 1) -
      ((1 / 2 : ℂ) * (q : ℂ) ^ (-s) * ∑ a ∈ q.divisors, c a) / s +
      completedEisensteinRegLevel q z s
  congr 1; ring

/-- **Entirety of `completedEisensteinRegLevel q z` on ALL of `ℂ`:** -/
theorem differentiable_completedEisensteinRegLevel (q : ℕ) [NeZero q] (z : ℍ) :
    Differentiable ℂ (completedEisensteinRegLevel q z) := by
  unfold completedEisensteinRegLevel
  refine (Differentiable.const_cpow differentiable_id.neg (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne q)))).mul ?_
  refine Differentiable.fun_sum fun a ha => ?_
  refine ((differentiable_const _).mul (Differentiable.const_cpow differentiable_id.neg
    (Or.inl (Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors ha).ne')))).mul ?_
  split_ifs with h
  · exact differentiable_completedEisensteinReg (scaleUHP (q / a) h z)
  · exact differentiable_const 0

lemma differentiable_eisensteinPoleCoeff (q : ℕ) [NeZero q] :
    Differentiable ℂ (eisensteinPoleCoeff q) := by
  unfold eisensteinPoleCoeff
  refine ((differentiable_const _).mul (Differentiable.const_cpow differentiable_id.neg
    (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne q))))).mul ?_
  refine Differentiable.fun_sum fun a ha => (differentiable_const _).mul ?_
  exact Differentiable.const_cpow differentiable_id.neg
    (Or.inl (Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors ha).ne'))

/-- Exact evaluation `eisensteinPoleCoeff q 1 = φ(q) / (2 q²)`. -/
theorem eisensteinPoleCoeff_at_one (q : ℕ) [NeZero q] :
    eisensteinPoleCoeff q 1 = (q.totient : ℂ) / (2 * (q : ℂ) ^ 2) := by
  unfold eisensteinPoleCoeff
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have htot : (q.totient : ℤ) = ∑ a ∈ q.divisors, ArithmeticFunction.moebius a * ((q / a : ℕ) : ℤ) := by
    let φAF : ArithmeticFunction ℤ := ⟨fun n => (n.totient : ℤ), by simp⟩
    let idAF : ArithmeticFunction ℤ := ⟨fun n => (n : ℤ), by simp⟩
    have hmul : (ArithmeticFunction.zeta : ArithmeticFunction ℤ) * φAF = idAF := by
      ext n
      rw [ArithmeticFunction.mul_apply,
        Nat.sum_divisorsAntidiagonal' (f := fun x y => (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x * φAF y)]
      have hterm : ∀ d ∈ n.divisors, (ArithmeticFunction.zeta : ArithmeticFunction ℤ) (n / d) * φAF d = (d.totient : ℤ) := fun d hd => by
        have hnd : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (by
          intro h0; subst h0; simp at hd)) (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd)).ne'
        simp [ArithmeticFunction.zeta_apply, hnd, φAF]
      rw [Finset.sum_congr rfl hterm]
      simp only [idAF, ArithmeticFunction.coe_mk]
      exact_mod_cast Nat.sum_totient n
    have hinv : (ArithmeticFunction.moebius : ArithmeticFunction ℤ) * idAF = φAF := by
      rw [← hmul, ← mul_assoc, ArithmeticFunction.moebius_mul_coe_zeta, one_mul]
    have hq := congrArg (fun F : ArithmeticFunction ℤ => F q) hinv
    rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (f := fun x y => (ArithmeticFunction.moebius : ArithmeticFunction ℤ) x * idAF y)] at hq
    simpa [φAF, idAF] using hq.symm
  have hsumC : ∑ a ∈ q.divisors, ((ArithmeticFunction.moebius a : ℤ) : ℂ) * (a : ℂ) ^ (-(1 : ℂ)) =
      (q.totient : ℂ) / (q : ℂ) := by
    have h1 : (q : ℂ) * ∑ a ∈ q.divisors, ((ArithmeticFunction.moebius a : ℤ) : ℂ) * (a : ℂ) ^ (-(1 : ℂ)) =
        (q.totient : ℂ) := by
      rw [Finset.mul_sum]
      have hcongr : ∀ a ∈ q.divisors,
          (q : ℂ) * (((ArithmeticFunction.moebius a : ℤ) : ℂ) * (a : ℂ) ^ (-(1 : ℂ))) =
            (((ArithmeticFunction.moebius a * ((q / a : ℕ) : ℤ) : ℤ)) : ℂ) := fun a ha => by
        have haC : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors ha).ne'
        have hqa : (a : ℂ) * ((q / a : ℕ) : ℂ) = (q : ℂ) := by
          exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)
        rw [Complex.cpow_neg_one, Int.cast_mul, Int.cast_natCast, ← hqa]; field_simp [haC]
      rw [Finset.sum_congr rfl hcongr, ← Int.cast_sum, ← htot]; norm_cast
    exact (eq_div_iff hqC).mpr (by rw [mul_comm]; exact h1)
  rw [hsumC, Complex.cpow_neg_one]; field_simp [hqC]

/-- **Exact Residue of `E_q*(z, s)` at `s = 1` for ALL `q ≥ 1` and `z ∈ ℍ`:** -/
theorem completedEisenstein_residue_one (q : ℕ) [NeZero q] (z : ℍ) :
    Tendsto (fun s : ℂ => (s - 1) * completedEisenstein q z s)
      (𝓝[≠] 1) (𝓝 ((q.totient : ℂ) / (2 * (q : ℂ) ^ 2))) := by
  have hcongr : (fun s : ℂ => (s - 1) * completedEisenstein q z s) =ᶠ[𝓝[≠] 1]
      fun s : ℂ => eisensteinPoleCoeff q s - (s - 1) * (eisensteinPoleCoeff q s / s) +
        (s - 1) * completedEisensteinRegLevel q z s := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [completedEisenstein_pole_decomp q z s, mul_add, mul_sub, mul_div_cancel₀ _ (sub_ne_zero.mpr hs)]
  refine Filter.Tendsto.congr' hcongr.symm ?_
  have hpole_cont := (differentiable_eisensteinPoleCoeff q).continuous
  have h1 : Tendsto (eisensteinPoleCoeff q) (𝓝[≠] 1) (𝓝 (eisensteinPoleCoeff q 1)) :=
    hpole_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun s : ℂ => (s - 1) * (eisensteinPoleCoeff q s / s)) (𝓝[≠] 1) (𝓝 0) := by
    have ht : Tendsto (fun s : ℂ => (s - 1) * (eisensteinPoleCoeff q s / s)) (𝓝 1)
        (𝓝 ((1 - 1) * (eisensteinPoleCoeff q 1 / 1))) :=
      ((continuous_id.sub continuous_const).continuousAt (x := (1 : ℂ))).tendsto.mul
        ((hpole_cont.continuousAt (x := (1 : ℂ))).tendsto.div tendsto_id one_ne_zero)
    simpa using ht.mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun s : ℂ => (s - 1) * completedEisensteinRegLevel q z s) (𝓝[≠] 1) (𝓝 0) := by
    have ht : Tendsto (fun s : ℂ => (s - 1) * completedEisensteinRegLevel q z s) (𝓝 1)
        (𝓝 ((1 - 1) * completedEisensteinRegLevel q z 1)) :=
      ((continuous_id.sub continuous_const).continuousAt (x := (1 : ℂ))).tendsto.mul
        ((differentiable_completedEisensteinRegLevel q z).continuous.continuousAt (x := (1 : ℂ))).tendsto
    simpa using ht.mono_left nhdsWithin_le_nhds
  simpa [eisensteinPoleCoeff_at_one q] using (h1.sub h2).add h3

/-- Exact level-1 residue matching `FundamentalDomainVolume`:
`(1 / 2) / (π⁻¹ Γ(1) ζ(2)) = 3 / π = eisensteinResidue 1 = 1 / vol(𝒟)`. -/
theorem completedEisenstein1_residue_eq_inv_vol :
    ((1 / 2 : ℂ) / ((π : ℂ) ^ (-(1 : ℂ)) * Complex.Gamma 1 * riemannZeta 2)) =
      (eisensteinResidue 1 : ℂ) := by
  rw [Complex.Gamma_one, Complex.cpow_neg_one, riemannZeta_two, eisensteinResidue_eq 1, gamma0_one_index]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]; ring

/-! ## 4. Concrete Non-Vacuity Witness (`non-vacuity witness check`) -/

/-- Witness: exact level-1 functional equation, Mellin–Dirichlet identity at `z = i, s = 2`,
level-6 residue `φ(6) / (2 · 6²) = 1 / 36`, and level-1 `1 / vol(𝒟)` volume match. -/
example :
    completedEisenstein1 ⟨Complex.I, by simp⟩ (1 - 2) = completedEisenstein1 ⟨Complex.I, by simp⟩ 2
      ∧ completedEisenstein1 ⟨Complex.I, by simp⟩ 2 =
          (π : ℂ) ^ (-(2 : ℂ)) * Complex.Gamma 2 * riemannZeta (2 * 2) *
            eisensteinSeries 1 ⟨Complex.I, by simp⟩ 2
      ∧ eisensteinPoleCoeff 6 1 = 1 / 36
      ∧ ((1 / 2 : ℂ) / ((π : ℂ) ^ (-(1 : ℂ)) * Complex.Gamma 1 * riemannZeta 2)) =
          (eisensteinResidue 1 : ℂ) := by
  refine ⟨completedEisenstein1_functional_equation ⟨Complex.I, by simp⟩ 2,
    completedEisenstein1_eq_mellin ⟨Complex.I, by simp⟩ (by norm_num), ?_,
    completedEisenstein1_residue_eq_inv_vol⟩
  rw [eisensteinPoleCoeff_at_one 6, show Nat.totient 6 = 2 by decide]; norm_num

end Foundations.LibGL2
