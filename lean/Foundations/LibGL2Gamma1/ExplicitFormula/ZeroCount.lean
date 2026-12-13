/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Foundations.LibGL2Gamma1.ExplicitFormula.StripBounds
import FormalMath.Zeta23.Analytic.RectangleLogDeriv
import FormalMath.Zeta23.WeilEF.FullLine
import FormalMath.Zeta23.WeilEF.GoodHeights
import FormalMath.Zeta23.WeilEF.VerticalLinePart1
import FormalMath.Zeta23.WeilEF.ZeroSummability

set_option autoImplicit false

namespace Foundations.LibGL2Gamma1.ExplicitFormula

open Complex MeasureTheory Filter Set Finset CongruenceSubgroup
open FormalMath.ModularForms Foundations.LibGL2
open scoped Real BigOperators Topology

/-! ## 1. Zero-Deligne Critical-Strip Containment (`-1 ≤ Re ρ ≤ 2`) & Local Finiteness -/

/-- All zeros of `completedLStdGamma1` for a zero-Deligne `IsNebentypusHeckeNewform` lie in `-1 ≤ Re s ≤ 2`. -/
lemma completedLStdGamma1_zero_re_bounds {q : ℕ} [NeZero q] {k : ℤ} (hk : 2 ≤ k)
    {χ : DirichletCharacter ℂ q} {f : nebentypusSubmodule q k χ}
    (hf : IsNebentypusHeckeNewform q k χ f)
    {ρ : ℂ} (hρ : completedLStdGamma1 q (by omega) f.1 ρ = 0) :
    (-1 : ℝ) ≤ ρ.re ∧ ρ.re ≤ 2 := by
  obtain ⟨w_f, hw_ne, hw_eig⟩ := hf.fricke_dual
  constructor
  · by_contra hlt; push Not at hlt
    have h1ρ : (2 : ℝ) < (1 - ρ).re := by simp; linarith
    have hne := completedLStdGamma1_ne_zero_of_re_gt_two (by omega) hf.toIsNebentypusHeckeEigenform.conj h1ρ
    have hFE := completedLStdGamma1_functional_equation_conj q (by omega) hw_eig ρ
    rw [hρ] at hFE
    exact hne ((mul_eq_zero.mp hFE.symm).resolve_left (mul_ne_zero (zpow_ne_zero _ Complex.I_ne_zero) hw_ne))
  · by_contra hgt; push Not at hgt
    exact completedLStdGamma1_ne_zero_of_re_gt_two (by omega) hf.toIsNebentypusHeckeEigenform hgt hρ

/-- Finiteness of zeros of `completedLStdGamma1` in any horizontal strip `T₁ < Im ρ ≤ T₂`. -/
lemma finite_gamma1_zeros_window {q : ℕ} [NeZero q] {k : ℤ} (hk : 2 ≤ k)
    {χ : DirichletCharacter ℂ q} {f : nebentypusSubmodule q k χ}
    (hf : IsNebentypusHeckeNewform q k χ f) (T₁ T₂ : ℝ) :
    ({ρ : ℂ | completedLStdGamma1 q (by omega) f.1 ρ = 0 ∧ T₁ < ρ.im ∧ ρ.im ≤ T₂}).Finite := by
  set M : ℝ := max (max |T₁| |T₂|) 1
  have hM1_ge : 1 ≤ M := le_max_right _ _
  set z : ℂ := ((-3 / 2 : ℝ) : ℂ) - (M : ℂ) * Complex.I
  set w : ℂ := ((5 / 2 : ℝ) : ℂ) + (M : ℂ) * Complex.I
  have hrect_mem : ∀ s : ℂ, s ∈ Rectangle z w ↔ (-3 / 2 ≤ s.re ∧ s.re ≤ 5 / 2) ∧ (-M ≤ s.im ∧ s.im ≤ M) := fun s => by
    have hzre : z.re = -3 / 2 := by simp [z]
    have hzim : z.im = -M := by simp [z]
    have hwre : w.re = 5 / 2 := by simp [w]
    have hwim : w.im = M := by simp [w]
    simp only [Rectangle, Complex.mem_reProdIm, hzre, hzim, hwre, hwim,
      Set.uIcc_of_le (show (-3 / 2 : ℝ) ≤ 5 / 2 by norm_num),
      Set.uIcc_of_le (show (-M : ℝ) ≤ M by linarith), Set.mem_Icc]
  have hfin := Zeta23.Analytic.finite_zeros_rectangle (f := completedLStdGamma1 q (by omega) f.1) (z := z) (w := w)
    (fun s _ => (differentiable_completedLStdGamma1 q (by omega) f.1).analyticAt s) (x := (5 / 2 : ℂ))
    ((hrect_mem (5 / 2)).mpr ⟨by simp; norm_num, by simp; linarith⟩)
    (completedLStdGamma1_ne_zero_of_re_gt_two (by omega) hf.toIsNebentypusHeckeEigenform (by norm_num))
  refine hfin.subset fun ρ ⟨h0, h1, h2⟩ => ?_
  have hre := completedLStdGamma1_zero_re_bounds hk hf h0
  have hM1 : |T₁| ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hM2 : |T₂| ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  exact ⟨(hrect_mem ρ).mpr ⟨⟨by linarith [hre.1], by linarith [hre.2]⟩,
    ⟨by linarith [(abs_le.mp hM1).1], by linarith [(abs_le.mp hM2).2]⟩⟩, h0⟩

/-! ## 2. Landau Disk Bounds, Local Zero Count & Wide-Strip Good Horizontal Heights -/

/-- **Zero-Deligne Landau Local Zero Count & Partial-Fraction Regular Bound (`|t| ≥ 9`):** -/
theorem gamma1_landau_disk_bounds {q : ℕ} [NeZero q] {k : ℤ} (hk : 2 ≤ k)
    {χ : DirichletCharacter ℂ q} {f : nebentypusSubmodule q k χ}
    (hf : IsNebentypusHeckeNewform q k χ f) :
    ∃ C_pf A_loc : ℝ, 0 < C_pf ∧ 0 < A_loc ∧
      (∀ t : ℝ, 9 ≤ |t| →
        ∃ S : Finset ℂ,
          (∀ ρ : ℂ, ρ ∈ S ↔ completedLStdGamma1 q (by omega) f.1 ρ = 0 ∧ ‖ρ - ((5 : ℂ) + t * I)‖ ≤ 176 / 25) ∧
          (∑ ρ ∈ S, (analyticOrderNatAt (completedLStdGamma1 q (by omega) f.1) ρ : ℝ)) ≤
            A_loc * Real.log (|t| + 3) ∧
          ∀ s : ℂ, ‖s - ((5 : ℂ) + t * I)‖ ≤ 166 / 25 →
            completedLStdGamma1 q (by omega) f.1 s ≠ 0 →
            ‖logDeriv (gl2LFunctionGamma1 q (by omega) f.1) s -
              ∑ ρ ∈ S, (analyticOrderNatAt (completedLStdGamma1 q (by omega) f.1) ρ : ℂ) / (s - ρ)‖ ≤
              C_pf * Real.log (|t| + 3)) := by
  classical
  have hk0 : 0 < k := by omega
  obtain ⟨C_poly, hC_poly, hpoly⟩ := norm_gl2LShiftedGamma1_poly_bound hk hf
  set C₀ : ℝ := max (2 * C_poly * 10 ^ 7) 2
  have hC₀_ge2 : 2 ≤ C₀ := le_max_right _ _
  have hA_c : 0 < 1 / Real.log ((24 / 25 : ℝ) / (22 / 25)) :=
    div_pos zero_lt_one (Real.log_pos (by norm_num))
  set M_log : ℝ := Real.log C₀ / Real.log 12 + 7
  have hM_log_pos : 0 < M_log := by
    have : 0 ≤ Real.log C₀ / Real.log 12 :=
      div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos (by norm_num)).le
    linarith
  refine ⟨44795000 / 8 * M_log, (1 / Real.log ((24 / 25 : ℝ) / (22 / 25))) * M_log,
    by positivity, by positivity, fun t ht => ?_⟩
  set s₀ : ℂ := (5 : ℂ) + (t : ℂ) * Complex.I
  have hs₀_re : s₀.re = 5 := by simp [s₀]
  have hL0_ge : (1 / 2 : ℝ) ≤ ‖gl2LFunctionGamma1 q hk0 f.1 s₀‖ :=
    norm_gl2LFunctionGamma1_ge_half_of_re_eq_five hk hf.toIsNebentypusHeckeEigenform hs₀_re
  have hL0_ne : gl2LFunctionGamma1 q hk0 f.1 s₀ ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hL0_ge; linarith
  set F : ℂ → ℂ := fun w => gl2LShiftedGamma1 q hk0 f.1 (s₀ + 8 * w) / gl2LFunctionGamma1 q hk0 f.1 s₀
  have hF0 : F 0 = 1 := by
    simp only [F, mul_zero, add_zero, gl2LShiftedGamma1_eq_gl2LFunctionGamma1 hk f.1 (Or.inr (by rw [hs₀_re]; norm_num))]
    exact div_self hL0_ne
  have hball_re : ∀ w : ℂ, ‖w‖ ≤ 1 → -3 ≤ (s₀ + 8 * w).re ∧ (s₀ + 8 * w).re ≤ 13 := fun w hw => by
    have hre_w : |w.re| ≤ 1 := (Complex.abs_re_le_norm w).trans hw
    have hre_eq : (s₀ + 8 * w).re = 5 + 8 * w.re := by simp [s₀]
    rw [hre_eq]; constructor <;> linarith [(abs_le.mp hre_w).1, (abs_le.mp hre_w).2]
  have hball_im : ∀ w : ℂ, ‖w‖ ≤ 1 → 1 ≤ |(s₀ + 8 * w).im| := fun w hw => by
    have him_w : |w.im| ≤ 1 := (Complex.abs_im_le_norm w).trans hw
    rw [show (s₀ + 8 * w).im = t + 8 * w.im by simp [s₀]]
    have h1 := abs_sub_abs_le_abs_sub t (-(8 * w.im))
    rw [sub_neg_eq_add, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at h1; linarith
  have hFa : AnalyticOnNhd ℂ F (Metric.closedBall (0 : ℂ) 1) := fun w hw => by
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    have hopen : IsOpen {z : ℂ | (-7 / 2 : ℝ) < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hre_w := (hball_re w hw).1
    have han_sh : AnalyticAt ℂ (gl2LShiftedGamma1 q hk0 f.1) (s₀ + 8 * w) :=
      ((differentiableOn_gl2LShiftedGamma1 hk f.1).analyticOnNhd hopen) _
        (by change (-7 / 2 : ℝ) < (s₀ + 8 * w).re; linarith)
    exact (AnalyticAt.comp (g := gl2LShiftedGamma1 q hk0 f.1) (f := fun v : ℂ => s₀ + 8 * v) han_sh
      (by fun_prop)).div analyticAt_const hL0_ne
  have hFfin : (SetOfZeros 1 F).Finite := by
    have hfin_rect := finite_gamma1_zeros_window hk hf (t - 9) (t + 9)
    have hsub : SetOfZeros 1 F ⊆ (fun ρ : ℂ => (ρ - s₀) / 8) ''
        {ρ : ℂ | completedLStdGamma1 q hk0 f.1 ρ = 0 ∧ t - 9 < ρ.im ∧ ρ.im ≤ t + 9} := by
      intro w ⟨hw, hFw⟩
      have him_ne : (s₀ + 8 * w).im ≠ 0 := fun h0 => by
        have := hball_im w hw; rw [h0, abs_zero] at this; linarith
      have hsh0 : gl2LShiftedGamma1 q hk0 f.1 (s₀ + 8 * w) = 0 := (div_eq_zero_iff.mp hFw).resolve_right hL0_ne
      rw [gl2LShiftedGamma1_eq_gl2LFunctionGamma1 hk f.1 (Or.inl him_ne)] at hsh0
      have him_w : |w.im| ≤ 1 := (Complex.abs_im_le_norm w).trans hw
      refine ⟨s₀ + 8 * w, ⟨(div_eq_zero_iff.mp hsh0).resolve_right
        (gl2GammaFactor_ne_zero_of_im_ne him_ne), ?_, ?_⟩, by ring⟩
      · simp [s₀]; linarith [(abs_le.mp him_w).1]
      · simp [s₀]; linarith [(abs_le.mp him_w).2]
    exact (hfin_rect.image _).subset hsub
  set B : ℝ := C₀ * (|t| + 3) ^ 7
  have hB2 : 2 ≤ B := by have : (1 : ℝ) ≤ (|t| + 3) ^ 7 := one_le_pow₀ (by linarith); nlinarith
  have hFB : ∀ w : ℂ, ‖w‖ ≤ 24 / 25 → ‖F w‖ ≤ B := fun w hw => by
    have hw1 : ‖w‖ ≤ 1 := by linarith
    have hre := hball_re w hw1
    have hp := hpoly (s₀ + 8 * w) hre.1 hre.2
    have him_le : |(s₀ + 8 * w).im| + 2 ≤ 10 * (|t| + 3) := by
      have : |w.im| ≤ 1 := (Complex.abs_im_le_norm w).trans hw1
      rw [show (s₀ + 8 * w).im = t + 8 * w.im by simp [s₀]]
      have := abs_add_le t (8 * w.im)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at this; linarith
    rw [show F w = gl2LShiftedGamma1 q hk0 f.1 (s₀ + 8 * w) / gl2LFunctionGamma1 q hk0 f.1 s₀ from rfl, norm_div]
    calc ‖gl2LShiftedGamma1 q hk0 f.1 (s₀ + 8 * w)‖ / ‖gl2LFunctionGamma1 q hk0 f.1 s₀‖
        ≤ (C_poly * (|(s₀ + 8 * w).im| + 2) ^ 7) / (1 / 2) := div_le_div₀ (by positivity) hp (by norm_num) hL0_ge
      _ = 2 * C_poly * (|(s₀ + 8 * w).im| + 2) ^ 7 := by ring
      _ ≤ 2 * C_poly * (10 * (|t| + 3)) ^ 7 := by gcongr
      _ = (2 * C_poly * 10 ^ 7) * (|t| + 3) ^ 7 := by ring
      _ ≤ C₀ * (|t| + 3) ^ 7 := by gcongr; exact le_max_left _ _
  have hlogB : Real.log B ≤ M_log * Real.log (|t| + 3) := by
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
    have h12 : Real.log 12 ≤ Real.log (|t| + 3) := Real.log_le_log (by norm_num) (by linarith)
    have h12_pos : 0 < Real.log 12 := Real.log_pos (by norm_num)
    have hC0_nn : 0 ≤ Real.log C₀ := Real.log_nonneg (by linarith)
    have h1 : Real.log C₀ ≤ (Real.log C₀ / Real.log 12) * Real.log (|t| + 3) := by
      calc Real.log C₀ = (Real.log C₀ / Real.log 12) * Real.log 12 := by field_simp [h12_pos.ne']
        _ ≤ (Real.log C₀ / Real.log 12) * Real.log (|t| + 3) := by gcongr
    simp only [M_log]; push_cast; linarith
  have hfin22 := finiteSetOfZeros_mono (by norm_num : (22 / 25 : ℝ) < 1) hFfin
  set W : Finset ℂ := hfin22.toFinset
  set S : Finset ℂ := W.image (fun w => s₀ + 8 * w)
  have hord_eq : ∀ w : ℂ, ‖w‖ < 1 →
      analyticOrderNatAt F w = analyticOrderNatAt (completedLStdGamma1 q hk0 f.1) (s₀ + 8 * w) := by
    intro w hw
    have him_ne : (s₀ + 8 * w).im ≠ 0 := fun h0 => by
      have := hball_im w hw.le; rw [h0, abs_zero] at this; linarith
    have hopen : IsOpen {z : ℂ | z.im ≠ 0} := isOpen_ne_fun Complex.continuous_im continuous_const
    have hev_eq : F =ᶠ[nhds w] fun v => completedLStdGamma1 q hk0 f.1 (s₀ + 8 * v) *
        (gl2GammaFactor q k (s₀ + 8 * v) * gl2LFunctionGamma1 q hk0 f.1 s₀)⁻¹ := by
      filter_upwards [(hopen.preimage (by fun_prop : Continuous fun v : ℂ => s₀ + 8 * v)).mem_nhds him_ne]
        with v hv
      simp only [F, gl2LShiftedGamma1_eq_gl2LFunctionGamma1 hk f.1 (Or.inl hv), gl2LFunctionGamma1, div_eq_mul_inv]
      ring
    have haff : AnalyticAt ℂ (fun v : ℂ => s₀ + 8 * v) w := by fun_prop
    have hG_ne : gl2GammaFactor q k (s₀ + 8 * w) ≠ 0 := gl2GammaFactor_ne_zero_of_im_ne him_ne
    have hG_an : AnalyticAt ℂ (fun v => gl2GammaFactor q k (s₀ + 8 * v)) w := by
      have hdiff_G : DifferentiableOn ℂ (gl2GammaFactor q k) {z : ℂ | z.im ≠ 0} :=
        fun z hz => (differentiableAt_gl2GammaFactor_of_im_ne hz).differentiableWithinAt
      exact AnalyticAt.comp (g := gl2GammaFactor q k) (f := fun v : ℂ => s₀ + 8 * v)
        (hdiff_G.analyticOnNhd hopen _ him_ne) haff
    have han_inv : AnalyticAt ℂ (fun v => (gl2GammaFactor q k (s₀ + 8 * v) * gl2LFunctionGamma1 q hk0 f.1 s₀)⁻¹) w :=
      (hG_an.mul analyticAt_const).inv (mul_ne_zero hG_ne hL0_ne)
    have hcomp_an : AnalyticAt ℂ (fun v => completedLStdGamma1 q hk0 f.1 (s₀ + 8 * v)) w :=
      AnalyticAt.comp (g := completedLStdGamma1 q hk0 f.1) (f := fun v : ℂ => s₀ + 8 * v)
        ((differentiable_completedLStdGamma1 q hk0 f.1).analyticAt _) haff
    have hord_mul : analyticOrderAt F w = analyticOrderAt (fun v => completedLStdGamma1 q hk0 f.1 (s₀ + 8 * v)) w := by
      rw [analyticOrderAt_congr hev_eq]
      change analyticOrderAt ((fun v => completedLStdGamma1 q hk0 f.1 (s₀ + 8 * v)) *
        (fun v => (gl2GammaFactor q k (s₀ + 8 * v) * gl2LFunctionGamma1 q hk0 f.1 s₀)⁻¹)) w = _
      rw [analyticOrderAt_mul hcomp_an han_inv,
        han_inv.analyticOrderAt_eq_zero.mpr (inv_ne_zero (mul_ne_zero hG_ne hL0_ne)), add_zero]
    have hord_comp : analyticOrderAt (fun v => completedLStdGamma1 q hk0 f.1 (s₀ + 8 * v)) w =
        analyticOrderAt (completedLStdGamma1 q hk0 f.1) (s₀ + 8 * w) := by
      have hfin_ord : analyticOrderAt (completedLStdGamma1 q hk0 f.1) (s₀ + 8 * w) ≠ ⊤ := fun htop =>
        completedLStdGamma1_ne_zero_of_re_gt_two hk0 hf.toIsNebentypusHeckeEigenform (s := (5 / 2 : ℂ)) (by norm_num)
          (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
            (fun z _ => (differentiable_completedLStdGamma1 q hk0 f.1).analyticAt z) isPreconnected_univ
            (Set.mem_univ _) (analyticOrderAt_eq_top.mp htop) (Set.mem_univ (5 / 2 : ℂ)))
      obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.mp hfin_ord
      have hcomp_at := (differentiable_completedLStdGamma1 q hk0 f.1).analyticAt (s₀ + 8 * w)
      obtain ⟨g, hg_an, hg_ne, hg_eq⟩ := (hcomp_at.analyticOrderAt_eq_natCast (n := n)).mp hn
      rw [hn]
      refine (hcomp_an.analyticOrderAt_eq_natCast (n := n)).mpr
        ⟨fun v => (8 : ℂ) ^ n * g (s₀ + 8 * v),
          analyticAt_const.mul (AnalyticAt.comp (g := g) (f := fun v : ℂ => s₀ + 8 * v) hg_an haff),
          mul_ne_zero (pow_ne_zero n (by norm_num)) hg_ne, ?_⟩
      filter_upwards [haff.continuousAt.eventually hg_eq] with v hv
      rw [hv, show (s₀ + 8 * v) - (s₀ + 8 * w) = 8 * (v - w) by ring, mul_pow, smul_eq_mul]; ring
    simp only [analyticOrderNatAt, hord_mul, hord_comp]
  have hinj : Function.Injective (fun v : ℂ => s₀ + 8 * v) := fun v₁ v₂ h =>
    mul_left_cancel₀ (by norm_num) (add_left_cancel h)
  refine ⟨S, ?_, ?_, ?_⟩
  · intro ρ
    simp only [S, W, Finset.mem_image, Set.Finite.mem_toFinset, SetOfZeros, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, ⟨hw, hFw⟩, rfl⟩
      have him_ne : (s₀ + 8 * w).im ≠ 0 := fun h0 => by
        have := hball_im w (by linarith); rw [h0, abs_zero] at this; linarith
      have hsh0 : gl2LShiftedGamma1 q hk0 f.1 (s₀ + 8 * w) = 0 := (div_eq_zero_iff.mp hFw).resolve_right hL0_ne
      rw [gl2LShiftedGamma1_eq_gl2LFunctionGamma1 hk f.1 (Or.inl him_ne)] at hsh0
      refine ⟨(div_eq_zero_iff.mp hsh0).resolve_right (gl2GammaFactor_ne_zero_of_im_ne him_ne), ?_⟩
      rw [add_sub_cancel_left, norm_mul, Complex.norm_ofNat]; linarith
    · rintro ⟨h0, hdist⟩
      refine ⟨(ρ - s₀) / 8, ⟨by rw [norm_div, Complex.norm_ofNat]; linarith, ?_⟩, by ring⟩
      have hnorm1 : ‖(ρ - s₀) / 8‖ ≤ 1 := by rw [norm_div, Complex.norm_ofNat]; linarith
      have him_ne : (s₀ + 8 * ((ρ - s₀) / 8)).im ≠ 0 := fun hz => by
        have := hball_im _ hnorm1; rw [hz, abs_zero] at this; linarith
      have hreq : s₀ + 8 * ((ρ - s₀) / 8) = ρ := by ring
      change gl2LShiftedGamma1 q hk0 f.1 (s₀ + 8 * ((ρ - s₀) / 8)) / gl2LFunctionGamma1 q hk0 f.1 s₀ = 0
      rw [gl2LShiftedGamma1_eq_gl2LFunctionGamma1 hk f.1 (Or.inl him_ne), hreq, gl2LFunctionGamma1, h0, zero_div, zero_div]
  · have hzb : ((∑ w ∈ W, analyticOrderNatAt F w : ℕ) : ℝ) ≤
        1 / Real.log ((24 / 25 : ℝ) / (22 / 25)) * Real.log B := by
      exact_mod_cast ZerosBound (by norm_num) (by norm_num) (by norm_num : (22 / 25 : ℝ) < 24 / 25)
        (by norm_num) hFa hF0 hFfin hFB
    rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
    have hsum_eq : ∑ w ∈ W, (analyticOrderNatAt (completedLStdGamma1 q hk0 f.1) (s₀ + 8 * w) : ℝ) =
        ((∑ w ∈ W, analyticOrderNatAt F w : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun w hw => by
        rw [hord_eq w (lt_of_le_of_lt ((hfin22.mem_toFinset.mp hw).1) (by norm_num))]
    rw [hsum_eq]; have := mul_le_mul_of_nonneg_left hlogB hA_c.le; linarith
  · intro s hs hne
    set w : ℂ := (s - s₀) / 8
    have hw_norm : ‖w‖ ≤ 83 / 100 := by rw [norm_div, Complex.norm_ofNat]; linarith
    have hs_eq : s₀ + 8 * w = s := by simp only [w]; ring
    have him_ne : s.im ≠ 0 := fun hz => by
      have := hball_im w (by linarith); rw [hs_eq, hz, abs_zero] at this; linarith
    have hFw_ne : F w ≠ 0 := by
      simp only [F, hs_eq, gl2LShiftedGamma1_eq_gl2LFunctionGamma1 hk f.1 (Or.inl him_ne), gl2LFunctionGamma1]
      exact div_ne_zero (div_ne_zero hne (gl2GammaFactor_ne_zero_of_im_ne him_ne)) hL0_ne
    have hsplit := Zeta23.WeilEF.logDeriv_split hFa (by rw [hF0]; exact one_ne_zero)
      (by norm_num : (22 / 25 : ℝ) < 1) hFfin (by linarith) hFw_ne
    have hCf := Zeta23.WeilEF.norm_logDeriv_Cf_le hFa hF0 hFfin hB2 hFB hw_norm
    have hld_chain : logDeriv F w = 8 * logDeriv (gl2LFunctionGamma1 q hk0 f.1) s := by
      have hopen : IsOpen {z : ℂ | z.im ≠ 0} := isOpen_ne_fun Complex.continuous_im continuous_const
      have hev : F =ᶠ[nhds w] fun v => gl2LFunctionGamma1 q hk0 f.1 (s₀ + 8 * v) / gl2LFunctionGamma1 q hk0 f.1 s₀ := by
        have hmem : s₀ + 8 * w ∈ {z : ℂ | z.im ≠ 0} := by rw [hs_eq]; exact him_ne
        filter_upwards [(hopen.preimage (by fun_prop : Continuous fun v : ℂ => s₀ + 8 * v)).mem_nhds hmem] with v hv
        simp only [F, gl2LShiftedGamma1_eq_gl2LFunctionGamma1 hk f.1 (Or.inl hv)]
      have hL_diff : DifferentiableAt ℂ (gl2LFunctionGamma1 q hk0 f.1) (s₀ + 8 * w) := by
        rw [hs_eq]
        exact ((differentiable_completedLStdGamma1 q hk0 f.1).differentiableAt).div
          (differentiableAt_gl2GammaFactor_of_im_ne him_ne) (gl2GammaFactor_ne_zero_of_im_ne him_ne)
      have hd_aff : HasDerivAt (fun v : ℂ => s₀ + 8 * v) 8 w :=
        (by simpa using (hasDerivAt_id w).const_mul (8 : ℂ) : HasDerivAt (fun v : ℂ => (8 : ℂ) * v) 8 w).const_add s₀
      have hd1 : HasDerivAt (fun v : ℂ => gl2LFunctionGamma1 q hk0 f.1 (s₀ + 8 * v) / gl2LFunctionGamma1 q hk0 f.1 s₀)
          (deriv (gl2LFunctionGamma1 q hk0 f.1) s * 8 / gl2LFunctionGamma1 q hk0 f.1 s₀) w := by
        have h0 := (hL_diff.hasDerivAt.comp w hd_aff).div_const (gl2LFunctionGamma1 q hk0 f.1 s₀)
        rwa [hs_eq] at h0
      have hd_F := hd1.congr_of_eventuallyEq hev
      have hFw_eq : F w = gl2LFunctionGamma1 q hk0 f.1 s / gl2LFunctionGamma1 q hk0 f.1 s₀ := by
        simp only [F, hs_eq, gl2LShiftedGamma1_eq_gl2LFunctionGamma1 hk f.1 (Or.inl him_ne)]
      have hLs_ne : gl2LFunctionGamma1 q hk0 f.1 s ≠ 0 := fun h0 => hFw_ne (by rw [hFw_eq, h0, zero_div])
      rw [logDeriv_apply, hd_F.deriv, hFw_eq, logDeriv_apply]; field_simp [hLs_ne, hL0_ne]
    have hsum_S : ∑ ρ ∈ S, (analyticOrderNatAt (completedLStdGamma1 q hk0 f.1) ρ : ℂ) / (s - ρ) =
        (1 / 8 : ℂ) * ∑ v ∈ W, (analyticOrderNatAt F v : ℂ) / (w - v) := by
      rw [Finset.sum_image (fun _ _ _ _ h => hinj h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [hord_eq v (lt_of_le_of_lt ((hfin22.mem_toFinset.mp hv).1) (by norm_num)), ← hs_eq,
        show (s₀ + 8 * w) - (s₀ + 8 * v) = 8 * (w - v) by ring, one_div, inv_mul_eq_div, div_div, mul_comm (w - v) 8]
    have hdiff_eq : logDeriv (gl2LFunctionGamma1 q hk0 f.1) s -
        ∑ ρ ∈ S, (analyticOrderNatAt (completedLStdGamma1 q hk0 f.1) ρ : ℂ) / (s - ρ) =
        (1 / 8 : ℂ) * logDeriv (Cf (22 / 25) F) w := by
      rw [hsum_S, show logDeriv (gl2LFunctionGamma1 q hk0 f.1) s = (1 / 8 : ℂ) * logDeriv F w by rw [hld_chain]; ring,
        hsplit]; ring
    rw [hdiff_eq, norm_mul, show ‖(1 / 8 : ℂ)‖ = 1 / 8 by norm_num]
    calc (1 / 8 : ℝ) * ‖logDeriv (Cf (22 / 25) F) w‖ ≤ (1 / 8) * (44795000 * Real.log B) := by gcongr
      _ ≤ (1 / 8) * (44795000 * (M_log * Real.log (|t| + 3))) := by gcongr
      _ = (44795000 / 8 * M_log) * Real.log (|t| + 3) := by ring

/-- **Two-Sided Local Zero Count (`N_f(T, T + 1] ≤ A₀ log(|T| + 3)` for ALL `T : ℝ`):** -/
theorem gamma1_local_zero_count {q : ℕ} [NeZero q] {k : ℤ} (hk : 2 ≤ k)
    {χ : DirichletCharacter ℂ q} {f : nebentypusSubmodule q k χ}
    (hf : IsNebentypusHeckeNewform q k χ f) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ T : ℝ,
      ∀ F : Finset ℂ, (∀ ρ ∈ F, completedLStdGamma1 q (by omega) f.1 ρ = 0 ∧ T < ρ.im ∧ ρ.im ≤ T + 1) →
        ∑ ρ ∈ F, (analyticOrderNatAt (completedLStdGamma1 q (by omega) f.1) ρ : ℝ) ≤ A₀ * Real.log (|T| + 3) := by
  classical
  have hk0 : 0 < k := by omega
  obtain ⟨_, A_loc, _, hA_pos, hdisk⟩ := gamma1_landau_disk_bounds hk hf
  have hfin_mid := finite_gamma1_zeros_window hk hf (-11) 11
  set M_mid : ℝ := ∑ ρ ∈ hfin_mid.toFinset, (analyticOrderNatAt (completedLStdGamma1 q hk0 f.1) ρ : ℝ)
  set A₀ : ℝ := max (max (2 * A_loc) (M_mid / Real.log 3)) 1
  refine ⟨A₀, le_max_right _ _, fun T F hF => ?_⟩
  by_cases hT : 10 ≤ |T|
  · have ht9 : 9 ≤ |T + 1 / 2| := by
      have := abs_sub_abs_le_abs_sub T (-(1 / 2 : ℝ))
      rw [sub_neg_eq_add, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this; linarith
    obtain ⟨S, hS_mem, hS_sum, _⟩ := hdisk (T + 1 / 2) ht9
    have hFsub : F ⊆ S := fun ρ hρ => by
      obtain ⟨h0, h1, h2⟩ := hF ρ hρ
      have hre := completedLStdGamma1_zero_re_bounds hk hf h0
      refine (hS_mem ρ).mpr ⟨h0, ?_⟩
      have hre_d : |(ρ - ((5 : ℂ) + ((T + 1 / 2 : ℝ) : ℂ) * I)).re| ≤ 6 := by
        simp; rw [abs_le]; constructor <;> linarith [hre.1, hre.2]
      have him_d : |(ρ - ((5 : ℂ) + ((T + 1 / 2 : ℝ) : ℂ) * I)).im| ≤ 1 / 2 := by
        simp; rw [abs_le]; constructor <;> linarith
      calc ‖ρ - ((5 : ℂ) + ((T + 1 / 2 : ℝ) : ℂ) * I)‖
          ≤ |(ρ - ((5 : ℂ) + ((T + 1 / 2 : ℝ) : ℂ) * I)).re| +
            |(ρ - ((5 : ℂ) + ((T + 1 / 2 : ℝ) : ℂ) * I)).im| := Complex.norm_le_abs_re_add_abs_im _
        _ ≤ 6 + 1 / 2 := add_le_add hre_d him_d
        _ ≤ 176 / 25 := by norm_num
    have hlog_le : Real.log (|T + 1 / 2| + 3) ≤ 2 * Real.log (|T| + 3) := by
      have h1 : |T + 1 / 2| + 3 ≤ (|T| + 3) ^ 2 := by
        have htri := abs_add_le T (1 / 2 : ℝ)
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri; nlinarith [abs_nonneg T]
      calc Real.log (|T + 1 / 2| + 3) ≤ Real.log ((|T| + 3) ^ 2) := Real.log_le_log (by positivity) h1
        _ = 2 * Real.log (|T| + 3) := by rw [Real.log_pow]; push_cast; rfl
    calc ∑ ρ ∈ F, (analyticOrderNatAt (completedLStdGamma1 q hk0 f.1) ρ : ℝ)
        ≤ ∑ ρ ∈ S, (analyticOrderNatAt (completedLStdGamma1 q hk0 f.1) ρ : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hFsub fun _ _ _ => Nat.cast_nonneg _
      _ ≤ A_loc * Real.log (|T + 1 / 2| + 3) := hS_sum
      _ ≤ (2 * A_loc) * Real.log (|T| + 3) := by have := mul_le_mul_of_nonneg_left hlog_le hA_pos.le; linarith
      _ ≤ A₀ * Real.log (|T| + 3) :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
            (Real.log_nonneg (by linarith [abs_nonneg T]))
  · push Not at hT
    have hFsub : F ⊆ hfin_mid.toFinset := fun ρ hρ => by
      obtain ⟨h0, h1, h2⟩ := hF ρ hρ
      exact hfin_mid.mem_toFinset.mpr ⟨h0, by linarith [(abs_lt.mp hT).1], by linarith [(abs_lt.mp hT).2]⟩
    have hlog3 : Real.log 3 ≤ Real.log (|T| + 3) := Real.log_le_log (by norm_num) (by linarith [abs_nonneg T])
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hM_nn : 0 ≤ M_mid := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    calc ∑ ρ ∈ F, (analyticOrderNatAt (completedLStdGamma1 q hk0 f.1) ρ : ℝ)
        ≤ M_mid := Finset.sum_le_sum_of_subset_of_nonneg hFsub fun _ _ _ => Nat.cast_nonneg _
      _ = (M_mid / Real.log 3) * Real.log 3 := by field_simp [hlog3_pos.ne']
      _ ≤ (M_mid / Real.log 3) * Real.log (|T| + 3) := by gcongr
      _ ≤ A₀ * Real.log (|T| + 3) :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
            (Real.log_nonneg (by linarith [abs_nonneg T]))

/-- **Good Zero-Free Horizontal Heights on `-3/2 ≤ Re s ≤ 5/2` (`j ≥ 10`):** -/
theorem gamma1_good_heights {q : ℕ} [NeZero q] {k : ℤ} (hk : 2 ≤ k)
    {χ : DirichletCharacter ℂ q} {f : nebentypusSubmodule q k χ}
    (hf : IsNebentypusHeckeNewform q k χ f) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 10 ≤ j →
      ∃ R : ℝ, (j : ℝ) ≤ R ∧ R ≤ (j : ℝ) + 1 ∧
        ∀ s : ℂ, (s.im = R ∨ s.im = -R) → -3 / 2 ≤ s.re → s.re ≤ 5 / 2 →
          completedLStdGamma1 q (by omega) f.1 s ≠ 0 ∧
            ‖logDeriv (completedLStdGamma1 q (by omega) f.1) s‖ ≤ C * (Real.log ((j : ℝ) + 3)) ^ 2 := by
  classical
  have hk0 : 0 < k := by omega
  obtain ⟨C_pf, A_loc, hC_pf, hA_loc, hdisk⟩ := gamma1_landau_disk_bounds hk hf
  obtain ⟨A₀, hA₀, hloc⟩ := gamma1_local_zero_count hk hf
  obtain ⟨C_Γ, hC_Γ, hΓ_bd⟩ := norm_logDeriv_gl2GammaFactor_le_wide (q := q) hk
  set C_tot : ℝ := 2 * (C_Γ + C_pf) + 4 * A_loc * (64 * A₀ + 2)
  refine ⟨C_tot, by positivity, fun j hj => ?_⟩
  have hj10 : (10 : ℝ) ≤ j := by exact_mod_cast hj
  set Lg : ℝ := Real.log ((j : ℝ) + 3)
  have hLg1 : 1 ≤ Lg := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hfin_p := finite_gamma1_zeros_window hk hf ((j : ℝ) - 8) ((j : ℝ) + 9)
  have hfin_m := finite_gamma1_zeros_window hk hf (-(j : ℝ) - 9) (-(j : ℝ) + 8)
  set Fp : Finset ℂ := hfin_p.toFinset
  set Fm : Finset ℂ := hfin_m.toFinset
  set S_im : Finset ℝ := Fp.image Complex.im ∪ Fm.image (fun ρ => -ρ.im)
  have hcount_win : ∀ (a : ℝ) (G : Finset ℂ),
      (∀ ρ ∈ G, completedLStdGamma1 q hk0 f.1 ρ = 0 ∧ a < ρ.im ∧ ρ.im ≤ a + 17) →
      (G.card : ℝ) ≤ 17 * A₀ * Real.log (|a| + 20) := fun a G hG => by
    have hcard_le : (G.card : ℝ) ≤ ∑ ρ ∈ G, (analyticOrderNatAt (completedLStdGamma1 q hk0 f.1) ρ : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_le_sum fun ρ hρ => ?_
      have hfin_ord : analyticOrderAt (completedLStdGamma1 q hk0 f.1) ρ ≠ ⊤ := fun htop =>
        completedLStdGamma1_ne_zero_of_re_gt_two hk0 hf.toIsNebentypusHeckeEigenform (s := (5 / 2 : ℂ)) (by norm_num)
          (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
            (fun z _ => (differentiable_completedLStdGamma1 q hk0 f.1).analyticAt z) isPreconnected_univ
            (Set.mem_univ ρ) (analyticOrderAt_eq_top.mp htop) (Set.mem_univ (5 / 2 : ℂ)))
      have hne0 : analyticOrderAt (completedLStdGamma1 q hk0 f.1) ρ ≠ 0 :=
        (((differentiable_completedLStdGamma1 q hk0 f.1).analyticAt ρ).analyticOrderAt_eq_zero.not.mpr
          (not_not.mpr (hG ρ hρ).1))
      have hpos_ord : 1 ≤ analyticOrderNatAt (completedLStdGamma1 q hk0 f.1) ρ := by
        cases h : analyticOrderAt (completedLStdGamma1 q hk0 f.1) ρ with
        | top => exact absurd h hfin_ord
        | coe n =>
          simp only [analyticOrderNatAt, h, ENat.toNat_natCast]
          have : n ≠ 0 := fun h0 => hne0 (by rw [h, h0]; rfl); omega
      exact_mod_cast hpos_ord
    have hpart : ∑ ρ ∈ G, (analyticOrderNatAt (completedLStdGamma1 q hk0 f.1) ρ : ℝ) ≤
        ∑ m ∈ Finset.range 17, ∑ ρ ∈ G.filter (fun ρ => a + (m : ℝ) < ρ.im ∧ ρ.im ≤ a + (m : ℝ) + 1),
          (analyticOrderNatAt (completedLStdGamma1 q hk0 f.1) ρ : ℝ) := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_le_sum_of_subset_of_nonneg (fun ρ hρ => ?_) (fun _ _ _ => Nat.cast_nonneg _)
        obtain ⟨_, h1, h2⟩ := hG ρ hρ
        let k_idx : ℕ := (⌈ρ.im - a⌉ - 1).toNat
        have hceil1 : (0 : ℤ) < ⌈ρ.im - a⌉ := by
          have : (0 : ℝ) < ⌈ρ.im - a⌉ := lt_of_lt_of_le (by linarith) (Int.le_ceil _); exact_mod_cast this
        have hceil2 : ⌈ρ.im - a⌉ ≤ 17 := Int.ceil_le.mpr (by push_cast; linarith)
        have hk_eq : (k_idx : ℝ) = (⌈ρ.im - a⌉ : ℝ) - 1 := by
          have : ((k_idx : ℕ) : ℤ) = ⌈ρ.im - a⌉ - 1 := Int.toNat_of_nonneg (by omega); exact_mod_cast this
        exact Finset.mem_biUnion.mpr ⟨k_idx, Finset.mem_range.mpr (by omega),
          Finset.mem_filter.mpr ⟨hρ, by linarith [Int.ceil_lt_add_one (ρ.im - a)], by linarith [Int.le_ceil (ρ.im - a)]⟩⟩
      · intro m₁ _ m₂ _ hne; show Disjoint _ _; rw [Finset.disjoint_left]; intro ρ h1 h2
        have h1' := (Finset.mem_filter.mp h1).2; have h2' := (Finset.mem_filter.mp h2).2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast hlt
          linarith
        · have : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast hgt
          linarith
    have hwin_sum : ∀ m ∈ Finset.range 17,
        ∑ ρ ∈ G.filter (fun ρ => a + (m : ℝ) < ρ.im ∧ ρ.im ≤ a + (m : ℝ) + 1),
          (analyticOrderNatAt (completedLStdGamma1 q hk0 f.1) ρ : ℝ) ≤ A₀ * Real.log (|a| + 20) := fun m hm => by
      have hm17 : (m : ℝ) < 17 := by exact_mod_cast Finset.mem_range.mp hm
      refine (hloc (a + m) _ fun ρ hρ => ?_).trans
        (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by linarith))
      · have hρ' := Finset.mem_filter.mp hρ; exact ⟨(hG ρ hρ'.1).1, hρ'.2.1, hρ'.2.2⟩
      · calc |a + (m : ℝ)| + 3 ≤ |a| + |(m : ℝ)| + 3 := by linarith [abs_add_le a (m : ℝ)]
          _ = |a| + (m : ℝ) + 3 := by rw [Nat.abs_cast]
          _ ≤ |a| + 20 := by linarith
    calc (G.card : ℝ) ≤ ∑ m ∈ Finset.range 17, A₀ * Real.log (|a| + 20) :=
          hcard_le.trans (hpart.trans (Finset.sum_le_sum hwin_sum))
      _ = 17 * A₀ * Real.log (|a| + 20) := by simp [mul_assoc]
  have hS_card : (S_im.card : ℝ) ≤ 64 * A₀ * Lg := by
    have hrt3 : (3 : ℝ) ≤ Real.sqrt ((j : ℝ) + 3) := by
      calc (3 : ℝ) = Real.sqrt (3 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt ((j : ℝ) + 3) := Real.sqrt_le_sqrt (by norm_num; linarith)
    have hpow32 : ((j : ℝ) + 3) ^ (3 / 2 : ℝ) = ((j : ℝ) + 3) * Real.sqrt ((j : ℝ) + 3) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (by linarith) (by norm_num)]; norm_num
    have hlog_p : Real.log (|(j : ℝ) - 8| + 20) ≤ (3 / 2 : ℝ) * Lg := by
      have h1 : |(j : ℝ) - 8| + 20 ≤ ((j : ℝ) + 3) ^ (3 / 2 : ℝ) := by rw [abs_of_nonneg (by linarith), hpow32]; nlinarith
      exact (Real.log_le_log (by positivity) h1).trans_eq (Real.log_rpow (by linarith) (3 / 2))
    have hlog_m : Real.log (|-(j : ℝ) - 9| + 20) ≤ (3 / 2 : ℝ) * Lg := by
      have h1 : |-(j : ℝ) - 9| + 20 ≤ ((j : ℝ) + 3) ^ (3 / 2 : ℝ) := by rw [abs_of_nonpos (by linarith), hpow32]; nlinarith
      exact (Real.log_le_log (by positivity) h1).trans_eq (Real.log_rpow (by linarith) (3 / 2))
    have hp := hcount_win ((j : ℝ) - 8) Fp fun ρ hρ => by
      have := hfin_p.mem_toFinset.mp hρ; exact ⟨this.1, this.2.1, by linarith [this.2.2]⟩
    have hm := hcount_win (-(j : ℝ) - 9) Fm fun ρ hρ => by
      have := hfin_m.mem_toFinset.mp hρ; exact ⟨this.1, this.2.1, by linarith [this.2.2]⟩
    have huR : (S_im.card : ℝ) ≤ (Fp.card : ℝ) + (Fm.card : ℝ) := by
      exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    nlinarith [hA₀, hLg1]
  obtain ⟨R, hR1, hR2, hRfar⟩ := Zeta23.WeilEF.exists_far_point S_im (j : ℝ)
  refine ⟨R, hR1, hR2, fun s hs_im hs_re1 hs_re2 => ?_⟩
  have ht9 : 9 ≤ |s.im| := by rcases hs_im with h | h <;> rw [h] <;>
    [rw [abs_of_nonneg (by linarith)]; rw [abs_neg, abs_of_nonneg (by linarith)]] <;> linarith
  obtain ⟨S, hS_mem, hS_sum, hS_pf⟩ := hdisk s.im ht9
  have hs_dist : ‖s - ((5 : ℂ) + (s.im : ℂ) * Complex.I)‖ ≤ 166 / 25 := by
    have hre : |(s - ((5 : ℂ) + (s.im : ℂ) * Complex.I)).re| ≤ 13 / 2 := by
      simp; rw [abs_le]; constructor <;> linarith
    have him : |(s - ((5 : ℂ) + (s.im : ℂ) * Complex.I)).im| = 0 := by simp
    linarith [Complex.norm_le_abs_re_add_abs_im (s - ((5 : ℂ) + (s.im : ℂ) * Complex.I))]
  have hfar_S : ∀ ρ ∈ S, 1 / (2 * ((S_im.card : ℝ) + 1)) ≤ ‖s - ρ‖ := fun ρ hρ => by
    obtain ⟨hρ0, hρd⟩ := (hS_mem ρ).mp hρ
    have him_diff : |ρ.im - s.im| ≤ 176 / 25 := by
      simpa using (Complex.abs_im_le_norm (ρ - ((5 : ℂ) + (s.im : ℂ) * Complex.I))).trans hρd
    rcases hs_im with hpos | hneg
    · have hρFp : ρ ∈ Fp := hfin_p.mem_toFinset.mpr
        ⟨hρ0, by linarith [(abs_le.mp him_diff).1], by linarith [(abs_le.mp him_diff).2]⟩
      calc 1 / (2 * ((S_im.card : ℝ) + 1)) ≤ |R - ρ.im| :=
            hRfar ρ.im (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hρFp))
        _ = |s.im - ρ.im| := by rw [hpos]
        _ ≤ ‖s - ρ‖ := Zeta23.WeilEF.abs_im_sub_le_norm_sub s ρ
    · have hρFm : ρ ∈ Fm := hfin_m.mem_toFinset.mpr
        ⟨hρ0, by linarith [(abs_le.mp him_diff).1], by linarith [(abs_le.mp him_diff).2]⟩
      calc 1 / (2 * ((S_im.card : ℝ) + 1)) ≤ |R - (-ρ.im)| :=
            hRfar (-ρ.im) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hρFm))
        _ = |s.im - ρ.im| := by rw [hneg, ← abs_neg]; congr 1; ring
        _ ≤ ‖s - ρ‖ := Zeta23.WeilEF.abs_im_sub_le_norm_sub s ρ
  have hs_ne : completedLStdGamma1 q hk0 f.1 s ≠ 0 := fun h0 => by
    have hpos := hfar_S s ((hS_mem s).mpr ⟨h0, by linarith⟩)
    rw [sub_self, norm_zero] at hpos
    have : (0 : ℝ) < 1 / (2 * ((S_im.card : ℝ) + 1)) := by positivity
    linarith
  refine ⟨hs_ne, ?_⟩
  have hlog_sim : Real.log (|s.im| + 3) ≤ 2 * Lg := by
    have habs : |s.im| ≤ (j : ℝ) + 1 := by
      rcases hs_im with h | h <;> rw [h]
      · rw [abs_of_nonneg (by linarith)]; exact hR2
      · rw [abs_neg, abs_of_nonneg (by linarith)]; exact hR2
    calc Real.log (|s.im| + 3) ≤ Real.log (((j : ℝ) + 3) ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
      _ = 2 * Lg := by rw [Real.log_pow]; push_cast; rfl
  have him_ne : s.im ≠ 0 := fun hz => by rw [hz, abs_zero] at ht9; linarith
  have hsplit_ld : logDeriv (completedLStdGamma1 q hk0 f.1) s =
      logDeriv (gl2GammaFactor q k) s + logDeriv (gl2LFunctionGamma1 q hk0 f.1) s := by
    have hG_ne := gl2GammaFactor_ne_zero_of_im_ne (q := q) (k := k) him_ne
    have hG_diff := differentiableAt_gl2GammaFactor_of_im_ne (q := q) (k := k) him_ne
    have hev : completedLStdGamma1 q hk0 f.1 =ᶠ[nhds s] fun z => gl2GammaFactor q k z * gl2LFunctionGamma1 q hk0 f.1 z := by
      filter_upwards [(isOpen_ne_fun Complex.continuous_im continuous_const).mem_nhds him_ne] with z hz
      simp [gl2LFunctionGamma1, mul_div_cancel₀ _ (gl2GammaFactor_ne_zero_of_im_ne hz)]
    rw [show logDeriv (completedLStdGamma1 q hk0 f.1) s = logDeriv (fun z => gl2GammaFactor q k z * gl2LFunctionGamma1 q hk0 f.1 z) s by
      unfold logDeriv; simp only [Pi.div_apply]; rw [hev.deriv_eq, hev.eq_of_nhds]]
    exact logDeriv_mul s hG_ne (div_ne_zero hs_ne hG_ne) hG_diff
      (((differentiable_completedLStdGamma1 q hk0 f.1).differentiableAt).div hG_diff hG_ne)
  have hsum_bd : ‖∑ ρ ∈ S, (analyticOrderNatAt (completedLStdGamma1 q hk0 f.1) ρ : ℂ) / (s - ρ)‖ ≤
      4 * A_loc * (64 * A₀ + 2) * Lg ^ 2 := by
    calc ‖∑ ρ ∈ S, (analyticOrderNatAt (completedLStdGamma1 q hk0 f.1) ρ : ℂ) / (s - ρ)‖
        ≤ ∑ ρ ∈ S, ‖(analyticOrderNatAt (completedLStdGamma1 q hk0 f.1) ρ : ℂ) / (s - ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ S, (analyticOrderNatAt (completedLStdGamma1 q hk0 f.1) ρ : ℝ) * (2 * ((S_im.card : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          rw [norm_div, Complex.norm_natCast]
          calc (analyticOrderNatAt (completedLStdGamma1 q hk0 f.1) ρ : ℝ) / ‖s - ρ‖
              ≤ (analyticOrderNatAt (completedLStdGamma1 q hk0 f.1) ρ : ℝ) / (1 / (2 * ((S_im.card : ℝ) + 1))) :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (hfar_S ρ hρ)
            _ = (analyticOrderNatAt (completedLStdGamma1 q hk0 f.1) ρ : ℝ) * (2 * ((S_im.card : ℝ) + 1)) := by
                rw [one_div, div_inv_eq_mul]
      _ = (∑ ρ ∈ S, (analyticOrderNatAt (completedLStdGamma1 q hk0 f.1) ρ : ℝ)) * (2 * ((S_im.card : ℝ) + 1)) := by
          rw [← Finset.sum_mul]
      _ ≤ (A_loc * (2 * Lg)) * (2 * (64 * A₀ * Lg + Lg)) :=
          mul_le_mul (hS_sum.trans (mul_le_mul_of_nonneg_left hlog_sim hA_loc.le)) (by linarith) (by positivity) (by positivity)
      _ ≤ 4 * A_loc * (64 * A₀ + 2) * Lg ^ 2 := by nlinarith [sq_nonneg Lg]
  have hΓ_s := (hΓ_bd s hs_re1 hs_re2 (by linarith)).trans (mul_le_mul_of_nonneg_left hlog_sim hC_Γ.le)
  have hpf_s := (hS_pf s hs_dist hs_ne).trans (mul_le_mul_of_nonneg_left hlog_sim hC_pf.le)
  have hL_bd : ‖logDeriv (gl2LFunctionGamma1 q hk0 f.1) s‖ ≤
      C_pf * (2 * Lg) + 4 * A_loc * (64 * A₀ + 2) * Lg ^ 2 := by
    have h1 := norm_add_le
      (logDeriv (gl2LFunctionGamma1 q hk0 f.1) s - ∑ ρ ∈ S, (analyticOrderNatAt (completedLStdGamma1 q hk0 f.1) ρ : ℂ) / (s - ρ))
      (∑ ρ ∈ S, (analyticOrderNatAt (completedLStdGamma1 q hk0 f.1) ρ : ℂ) / (s - ρ))
    rw [sub_add_cancel] at h1; linarith
  have hLg_sq : Lg ≤ Lg ^ 2 := by nlinarith
  rw [hsplit_ld]
  calc ‖logDeriv (gl2GammaFactor q k) s + logDeriv (gl2LFunctionGamma1 q hk0 f.1) s‖
      ≤ ‖logDeriv (gl2GammaFactor q k) s‖ + ‖logDeriv (gl2LFunctionGamma1 q hk0 f.1) s‖ := norm_add_le _ _
    _ ≤ 2 * (C_Γ + C_pf) * Lg + 4 * A_loc * (64 * A₀ + 2) * Lg ^ 2 := by linarith
    _ ≤ C_tot * Lg ^ 2 := by simp only [C_tot]; nlinarith

/-! ## 3. Absolute Summability of the Zero Sum & Concrete Non-Vacuity Witness -/

/-- Zero carrier subtype `{ρ : ℂ // completedLStdGamma1 q hk f ρ = 0}` for `f ∈ S_k(Γ₁(q))`. -/
abbrev Gamma1ZeroCarrier (q : ℕ) [NeZero q] {k : ℤ} (hk : 0 < k)
    (f : CuspForm (Gamma1 q) k) : Type :=
  {ρ : ℂ // completedLStdGamma1 q hk f ρ = 0}

/-- **Absolute Summability of the Zero-Deligne `Γ₁(q)` Weil Zero Sum (`∑'_ρ m_ρ H(ρ)`):** -/
theorem gamma1_zero_sum_summable {q : ℕ} [NeZero q] {k : ℤ} (hk : 2 ≤ k)
    {χ : DirichletCharacter ℂ q} {f : nebentypusSubmodule q k χ}
    (hf : IsNebentypusHeckeNewform q k χ f)
    {k_test : ℝ → ℂ} (hk2 : ContDiff ℝ 2 k_test) (hkc : HasCompactSupport k_test) :
    Summable (fun ρ : Gamma1ZeroCarrier q (by omega) f.1 =>
      (analyticOrderNatAt (completedLStdGamma1 q (by omega) f.1) ρ.1 : ℂ) * Zeta23.WeilEF.Hfn k_test ρ.1) := by
  classical
  have hk0 : 0 < k := by omega
  obtain ⟨A₀, hA₀, hloc⟩ := gamma1_local_zero_count hk hf
  have hinv_sq : Summable (fun ρ : Gamma1ZeroCarrier q hk0 f.1 =>
      (analyticOrderNatAt (completedLStdGamma1 q hk0 f.1) ρ.1 : ℝ) / (1 + ρ.1.im ^ 2)) := by
    refine summable_of_sum_le (c := 4 * A₀ * Zeta23.WeilEF.totalWeight)
      (fun ρ => div_nonneg (Nat.cast_nonneg _) (by positivity)) fun s => ?_
    let κ : Gamma1ZeroCarrier q hk0 f.1 → ℤ := fun ρ => Zeta23.WeilEF.key ρ.1.im
    rw [← Finset.sum_fiberwise_of_maps_to (t := s.image κ) (fun ρ hρ => Finset.mem_image_of_mem κ hρ)]
    have hfiber : ∀ n ∈ s.image κ,
        ∑ ρ ∈ s.filter (fun ρ => κ ρ = n),
          (analyticOrderNatAt (completedLStdGamma1 q hk0 f.1) ρ.1 : ℝ) / (1 + ρ.1.im ^ 2) ≤
        4 * A₀ * (Real.log (|(n : ℝ)| + 3) / (1 + (n : ℝ) ^ 2)) := fun n _ => by
      set F_n : Finset ℂ := (s.filter (fun ρ => κ ρ = n)).image Subtype.val
      have hsum_F : ∑ ρ ∈ s.filter (fun ρ => κ ρ = n),
          (analyticOrderNatAt (completedLStdGamma1 q hk0 f.1) ρ.1 : ℝ) ≤ A₀ * Real.log (|(n : ℝ)| + 3) := by
        rw [(Finset.sum_image (f := fun z : ℂ => (analyticOrderNatAt (completedLStdGamma1 q hk0 f.1) z : ℝ))
          (fun _ _ _ _ h => Subtype.ext h)).symm]
        refine hloc (n : ℝ) F_n fun z hz => ?_
        obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hz
        have hκ : Zeta23.WeilEF.key ρ.1.im = n := (Finset.mem_filter.mp hρ).2
        exact ⟨ρ.2, by rw [← hκ]; exact Zeta23.WeilEF.key_lt _, by rw [← hκ]; exact Zeta23.WeilEF.le_key_add_one _⟩
      calc ∑ ρ ∈ s.filter (fun ρ => κ ρ = n),
              (analyticOrderNatAt (completedLStdGamma1 q hk0 f.1) ρ.1 : ℝ) / (1 + ρ.1.im ^ 2)
          ≤ ∑ ρ ∈ s.filter (fun ρ => κ ρ = n),
              (analyticOrderNatAt (completedLStdGamma1 q hk0 f.1) ρ.1 : ℝ) * (4 / (1 + (n : ℝ) ^ 2)) := by
            refine Finset.sum_le_sum fun ρ hρ => ?_
            have hκ : Zeta23.WeilEF.key ρ.1.im = n := (Finset.mem_filter.mp hρ).2
            have hge := Zeta23.WeilEF.one_add_sq_ge (y := ρ.1.im) (n := n)
              (by rw [← hκ]; exact Zeta23.WeilEF.key_lt _)
              (by rw [← hκ]; exact Zeta23.WeilEF.le_key_add_one _)
            rw [div_eq_mul_inv]
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            rw [le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
            linarith
        _ = (∑ ρ ∈ s.filter (fun ρ => κ ρ = n),
              (analyticOrderNatAt (completedLStdGamma1 q hk0 f.1) ρ.1 : ℝ)) * (4 / (1 + (n : ℝ) ^ 2)) := by
            rw [← Finset.sum_mul]
        _ ≤ (A₀ * Real.log (|(n : ℝ)| + 3)) * (4 / (1 + (n : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right hsum_F (by positivity)
        _ = 4 * A₀ * (Real.log (|(n : ℝ)| + 3) / (1 + (n : ℝ) ^ 2)) := by ring
    calc ∑ n ∈ s.image κ, ∑ ρ ∈ s.filter (fun ρ => κ ρ = n),
            (analyticOrderNatAt (completedLStdGamma1 q hk0 f.1) ρ.1 : ℝ) / (1 + ρ.1.im ^ 2)
        ≤ ∑ n ∈ s.image κ, 4 * A₀ * (Real.log (|(n : ℝ)| + 3) / (1 + (n : ℝ) ^ 2)) := Finset.sum_le_sum hfiber
      _ = 4 * A₀ * ∑ n ∈ s.image κ, (Real.log (|(n : ℝ)| + 3) / (1 + (n : ℝ) ^ 2)) := by rw [← Finset.mul_sum]
      _ ≤ 4 * A₀ * Zeta23.WeilEF.totalWeight :=
          mul_le_mul_of_nonneg_left (Zeta23.WeilEF.summable_weight.sum_le_tsum (s.image κ)
            (fun n _ => div_nonneg (Real.log_nonneg (by linarith [abs_nonneg (n : ℝ)])) (by positivity))) (by linarith)
  obtain ⟨C_H, hC_H, hH_bd⟩ := Zeta23.WeilEF.norm_Hfn_le hk2 hkc
  refine Summable.of_norm_bounded (g := fun ρ : Gamma1ZeroCarrier q hk0 f.1 =>
      C_H * ((analyticOrderNatAt (completedLStdGamma1 q hk0 f.1) ρ.1 : ℝ) / (1 + ρ.1.im ^ 2)))
    (hinv_sq.mul_left C_H) fun ρ => ?_
  have hre := completedLStdGamma1_zero_re_bounds hk hf ρ.2
  have hH := hH_bd ρ.1.re ρ.1.im hre.1 hre.2
  rw [Complex.re_add_im] at hH
  rw [norm_mul, Complex.norm_natCast]
  calc (analyticOrderNatAt (completedLStdGamma1 q hk0 f.1) ρ.1 : ℝ) * ‖Zeta23.WeilEF.Hfn k_test ρ.1‖
      ≤ (analyticOrderNatAt (completedLStdGamma1 q hk0 f.1) ρ.1 : ℝ) * (C_H / (1 + ρ.1.im ^ 2)) :=
        mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)
    _ = C_H * ((analyticOrderNatAt (completedLStdGamma1 q hk0 f.1) ρ.1 : ℝ) / (1 + ρ.1.im ^ 2)) := by ring

/-- Witness: zero-Deligne local zero count and good heights hold unconditionally on `Δ ∈ S₁₂(Γ₁(1), 1)`. -/
example :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ T : ℝ, ∀ F : Finset ℂ,
      (∀ ρ ∈ F, completedLStdGamma1 1 (by decide : (0 : ℤ) < 12) discriminantNebentypus.1 ρ = 0 ∧
        T < ρ.im ∧ ρ.im ≤ T + 1) →
      ∑ ρ ∈ F, (analyticOrderNatAt (completedLStdGamma1 1 (by decide) discriminantNebentypus.1) ρ : ℝ) ≤
        A₀ * Real.log (|T| + 3) :=
  gamma1_local_zero_count (q := 1) (k := 12) (f := discriminantNebentypus)
    (by decide) isNebentypusHeckeNewform_discriminantGamma1

end Foundations.LibGL2Gamma1.ExplicitFormula
