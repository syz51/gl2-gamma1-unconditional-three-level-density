/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-GL2` :
Admissible AFE test weights `AFEWeight` (with canonical Gaussian weight `exp(u²)`), the
complex Gamma vertical bound `‖Γ(z)‖ ≤ Γ(Re z)`, and the exact Mellin contour-shift separation
`afe_contour_shift` for `completedLStd q hk f s` proved via `Zeta23` rectangle residue calculus
(`RectangleIntegral'_eq_sumResiduesIn` + `DiffVertRect_eq_UpperLowerUs`).
-/
import Foundations.LibGL2.LFunctionFE
import FormalMath.Zeta23.FromPNTPlus.ResidueCalcOnRectangles

/-!
# Mellin Contour-Shift Infrastructure for the Approximate Functional Equation

* `AFEWeight G` & `gaussianAFEWeight`: entire even smoothing weights `G(0) = 1` with Gaussian
  vertical-strip decay `‖G u‖ ≤ C * exp (-u.im² / 2)`.
* `integrable_exp_neg_sq_div_two` & `norm_complexGamma_le_realGamma`: Gaussian integrability
  and vertical-line Gamma bound `‖Complex.Gamma z‖ ≤ Real.Gamma z.re` for `0 < z.re`.
* `afe_contour_shift`: shifting `Re u = c` to `Re u = -c` across the simple pole at `u = 0` and
  applying `completedLStd_functional_equation`.
-/

set_option autoImplicit false

namespace Foundations.LibGL2

open Complex UpperHalfPlane ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open Filter Asymptotics MeasureTheory Set Topology
open FormalMath.ModularForms
open scoped MatrixGroups ModularForm Real ComplexConjugate Interval

/-! ## 1. Admissible AFE Test Weights `AFEWeight` & Canonical Gaussian Instance -/

/-- An admissible entire even smoothing weight `G : ℂ → ℂ` for the Approximate Functional Equation:
entire, even `G(-u) = G(u)`, normalized `G(0) = 1`, with Gaussian decay `exp(-t²/2)` on every
vertical strip `σ₁ ≤ Re u ≤ σ₂`. -/
structure AFEWeight (G : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ G
  even : ∀ u : ℂ, G (-u) = G u
  val_zero : G 0 = 1
  strip_decay : ∀ σ₁ σ₂ : ℝ, ∃ C > 0, ∀ u : ℂ,
    σ₁ ≤ u.re → u.re ≤ σ₂ → ‖G u‖ ≤ C * Real.exp (-(u.im ^ 2) / 2)

/-- Canonical Gaussian smoothing weight `G(u) = exp(u²)` satisfies `AFEWeight`. -/
theorem gaussianAFEWeight : AFEWeight (fun u : ℂ => Complex.exp (u ^ 2)) where
  entire := by fun_prop
  even u := by simp
  val_zero := by simp
  strip_decay σ₁ σ₂ := by
    refine ⟨Real.exp (max (σ₁ ^ 2) (σ₂ ^ 2)), Real.exp_pos _, fun u h₁ h₂ => ?_⟩
    rw [Complex.norm_exp, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hre : (u ^ 2).re = u.re ^ 2 - u.im ^ 2 := by
      simp [sq, Complex.mul_re]
    have hsq : u.re ^ 2 ≤ max (σ₁ ^ 2) (σ₂ ^ 2) := by
      rcases le_total 0 u.re with h0 | h0
      · exact le_trans (by nlinarith) (le_max_right _ _)
      · exact le_trans (by nlinarith) (le_max_left _ _)
    have him : 0 ≤ u.im ^ 2 := sq_nonneg u.im
    linarith

/-! ## 2. Analytic Helpers: Gaussian Integrability & Complex Gamma Vertical Bound -/

lemma integrable_exp_neg_sq_div_two :
    Integrable (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) := by
  have h := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)
  refine h.congr (Filter.Eventually.of_forall fun t => ?_)
  exact congrArg Real.exp (by ring)

/-- On the right half-plane `Re z > 0`, `‖Complex.Gamma z‖ ≤ Real.Gamma z.re`. -/
lemma norm_complexGamma_le_realGamma {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz, Real.Gamma_eq_integral hz]
  unfold Complex.GammaIntegral
  calc ‖∫ x in Ioi (0 : ℝ), (Real.exp (-x) : ℂ) * (x : ℂ) ^ (z - 1)‖
      ≤ ∫ x in Ioi (0 : ℝ), ‖(Real.exp (-x) : ℂ) * (x : ℂ) ^ (z - 1)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ (z.re - 1) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          Complex.norm_cpow_eq_rpow_re_of_pos hx]
        simp

/-! ## 3. Exact Mellin Contour-Shift Separation (`afe_contour_shift`) -/

private lemma vertical_integrable_afe {q : ℕ} [NeZero q] {k : ℤ} (hk : 0 < k)
    (f : CuspForm (Gamma0 q) k) {G : ℂ → ℂ} (hG : AFEWeight G) (s : ℂ)
    {σ : ℝ} (hσ : σ ≠ 0) :
    Integrable (fun t : ℝ =>
      completedLStd q hk f (s + ((σ : ℂ) + (t : ℂ) * Complex.I)) *
        G ((σ : ℂ) + (t : ℂ) * Complex.I) / ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  obtain ⟨M, hM, hMb⟩ := completedLStd_bounded_on_strip q hk f (s.re + σ) (s.re + σ)
  obtain ⟨C, hC, hCb⟩ := hG.strip_decay σ σ
  have hcont : Continuous (fun t : ℝ =>
      completedLStd q hk f (s + ((σ : ℂ) + (t : ℂ) * Complex.I)) *
        G ((σ : ℂ) + (t : ℂ) * Complex.I) / ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    have h1 : Continuous (fun t : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
    have h2 : Continuous (fun t : ℝ => completedLStd q hk f (s + ((σ : ℂ) + (t : ℂ) * Complex.I))) :=
      (differentiable_completedLStd q hk f).continuous.comp (continuous_const.add h1)
    have h3 : Continuous (fun t : ℝ => G ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
      hG.entire.continuous.comp h1
    refine (h2.mul h3).div h1 fun t h0 => hσ ?_
    have hre := congrArg Complex.re h0
    simpa using hre
  refine (integrable_exp_neg_sq_div_two.const_mul (M * C / |σ|)).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  set u : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hu_re : u.re = σ := by simp [u]
  have hu_im : u.im = t := by simp [u]
  have hsu_re : (s + u).re = s.re + σ := by simp [hu_re]
  have hL : ‖completedLStd q hk f (s + u)‖ ≤ M := hMb (s + u) hsu_re.ge hsu_re.le
  have hGu : ‖G u‖ ≤ C * Real.exp (-(t ^ 2) / 2) := by
    simpa [hu_im] using hCb u hu_re.ge hu_re.le
  have hnorm_u : |σ| ≤ ‖u‖ := by
    have := Complex.abs_re_le_norm u
    simpa [hu_re] using this
  have hpos_σ : 0 < |σ| := abs_pos.mpr hσ
  rw [norm_div, norm_mul]
  calc ‖completedLStd q hk f (s + u)‖ * ‖G u‖ / ‖u‖
      ≤ (M * (C * Real.exp (-(t ^ 2) / 2))) / |σ| :=
        div_le_div₀ (by positivity)
          (mul_le_mul hL hGu (norm_nonneg _) hM) hpos_σ hnorm_u
    _ = M * C / |σ| * Real.exp (-(t ^ 2) / 2) := by ring

private lemma tendsto_tail_Ici_zero {φ : ℝ → ℂ} (hφ : Integrable φ) :
    Tendsto (fun T : ℝ => ∫ t in Ici T, φ t) atTop (nhds 0) := by
  simp_rw [← MeasureTheory.integral_indicator measurableSet_Ici]
  have hzero : ∫ _t : ℝ, (0 : ℂ) = 0 := by simp
  rw [← hzero]
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖φ t‖)
    (Eventually.of_forall fun T => (hφ.indicator measurableSet_Ici).aestronglyMeasurable)
    (Eventually.of_forall fun T => Eventually.of_forall fun t => by
      by_cases ht : t ∈ Ici T <;> simp [Set.indicator, ht])
    hφ.norm
    (Eventually.of_forall fun t => ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop t] with T hT
  have ht : t ∉ Ici T := by simp; linarith
  simp [Set.indicator, ht]

private lemma tendsto_tail_Iic_zero {φ : ℝ → ℂ} (hφ : Integrable φ) :
    Tendsto (fun T : ℝ => ∫ t in Iic (-T), φ t) atTop (nhds 0) := by
  simp_rw [← MeasureTheory.integral_indicator measurableSet_Iic]
  have hzero : ∫ _t : ℝ, (0 : ℂ) = 0 := by simp
  rw [← hzero]
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖φ t‖)
    (Eventually.of_forall fun T => (hφ.indicator measurableSet_Iic).aestronglyMeasurable)
    (Eventually.of_forall fun T => Eventually.of_forall fun t => by
      by_cases ht : t ∈ Iic (-T) <;> simp [Set.indicator, ht])
    hφ.norm
    (Eventually.of_forall fun t => ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (-t)] with T hT
  have ht : t ∉ Iic (-T) := by simp; linarith
  simp [Set.indicator, ht]

/-- **Mellin Contour-Shift Identity for `completedLStd`:**
Shifting the vertical line `Re u = c` across the simple pole at `u = 0` to `Re u = -c` and
applying the functional equation `Λ_std(s - u, f) = I^k · Λ_std(1 - s + u, W_q f)` splits
`Λ_std(s, f)` cleanly into two rapidly converging vertical integrals. -/
theorem afe_contour_shift (q : ℕ) [NeZero q] {k : ℤ} (hk : 0 < k)
    (f : CuspForm (Gamma0 q) k) {G : ℂ → ℂ} (hG : AFEWeight G)
    (s : ℂ) {c : ℝ} (hc : 0 < c) :
    completedLStd q hk f s =
      VerticalIntegral' (fun u => completedLStd q hk f (s + u) * G u / u) c +
        Complex.I ^ k *
          VerticalIntegral' (fun u => completedLStd q hk (frickeOp q k f) ((1 - s) + u) * G u / u) c := by
  let H : ℂ → ℂ := fun u => completedLStd q hk f (s + u) * G u
  let F : ℂ → ℂ := fun u => H u / u
  have hH_diff : Differentiable ℂ H :=
    ((differentiable_completedLStd q hk f).comp (differentiable_const s |>.add differentiable_id)).mul hG.entire
  have hH_an : ∀ u : ℂ, AnalyticAt ℂ H u := fun u => hH_diff.analyticAt u
  have hF_an_ne : ∀ u : ℂ, u ≠ 0 → AnalyticAt ℂ F u := fun u hu =>
    (hH_an u).div analyticAt_id hu
  have hF_mero : ∀ u : ℂ, MeromorphicAt F u := fun u =>
    (hH_an u).meromorphicAt.div analyticAt_id.meromorphicAt
  have hF_ord_ne : ∀ u : ℂ, u ≠ 0 → 0 ≤ meromorphicOrderAt F u := fun u hu =>
    (hF_an_ne u hu).meromorphicOrderAt_nonneg
  have hF_ord_zero : (-1 : ℤ) ≤ meromorphicOrderAt F 0 := by
    have hdiv : meromorphicOrderAt F 0 =
        meromorphicOrderAt H 0 - meromorphicOrderAt (fun u : ℂ => u) 0 :=
      meromorphicOrderAt_div (hH_an 0).meromorphicAt analyticAt_id.meromorphicAt
    have h1 : meromorphicOrderAt (fun u : ℂ => u) 0 = (1 : ℤ) := by
      simpa using (meromorphicOrderAt_id_sub_const (x := (0 : ℂ)))
    have hH0 : (0 : WithTop ℤ) ≤ meromorphicOrderAt H 0 := (hH_an 0).meromorphicOrderAt_nonneg
    rw [hdiv, h1]
    cases h : meromorphicOrderAt H 0 with
    | top => simp
    | coe n =>
      rw [h] at hH0
      have hn : (0 : ℤ) ≤ n := WithTop.coe_le_coe.mp hH0
      exact WithTop.coe_le_coe.mpr (by omega)
  have hres0 : residue F 0 = completedLStd q hk f s := by
    apply residue_eq_of_tendsto
    have hlim : Tendsto H (nhdsWithin 0 {0}ᶜ) (nhds (H 0)) :=
      (hH_diff.continuous.continuousAt.continuousWithinAt).tendsto
    have hH0_eq : H 0 = completedLStd q hk f s := by simp [H, hG.val_zero]
    rw [hH0_eq] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu0 : u ≠ 0 := hu
    simp [F, mul_div_cancel₀ _ hu0]
  -- Step 1: For every `T > 0`, `RectangleIntegral' F (-c - I * T) (c + I * T) = completedLStd q hk f s`.
  have hrect : ∀ T : ℝ, 0 < T →
      RectangleIntegral' F ((-c : ℂ) - Complex.I * (T : ℂ)) ((c : ℂ) + Complex.I * (T : ℂ)) =
        completedLStd q hk f s := by
    intro T hT
    set z : ℂ := (-c : ℂ) - Complex.I * (T : ℂ)
    set w : ℂ := (c : ℂ) + Complex.I * (T : ℂ)
    have hz_re : z.re = -c := by simp [z]
    have hz_im : z.im = -T := by simp [z]
    have hw_re : w.re = c := by simp [w]
    have hw_im : w.im = T := by simp [w]
    have h0_mem : (0 : ℂ) ∈ Rectangle z w := by
      rw [mem_Rect (by linarith) (by linarith)]
      simp [hz_re, hw_re, hz_im, hw_im, hc.le, hT.le]
    have h0_not_border : (0 : ℂ) ∉ RectangleBorder z w := by
      intro hmem
      simp only [RectangleBorder, Set.mem_union, Complex.mem_reProdIm,
        Set.mem_singleton_iff, Complex.zero_re, Complex.zero_im, hz_re, hw_re, hz_im, hw_im] at hmem
      rcases hmem with (((⟨_, h⟩ | ⟨h, _⟩) | ⟨_, h⟩) | ⟨h, _⟩) <;> linarith
    have hpoles_sub : Rectangle z w ∩ {u | meromorphicOrderAt F u < 0} ⊆ {0} := by
      intro u ⟨_, hneg⟩
      by_contra hu0
      exact not_lt_of_ge (hF_ord_ne u hu0) hneg
    have hres_eq := RectangleIntegral'_eq_sumResiduesIn (f := F) (z := z) (w := w)
      (by linarith) (by linarith)
      (fun u _ => hF_mero u)
      (Set.disjoint_left.mpr fun u hub hneg => by
        have hu0 : u = 0 := by
          by_contra h; exact not_lt_of_ge (hF_ord_ne u h) hneg
        exact h0_not_border (hu0 ▸ hub))
      ((Set.finite_singleton 0).subset hpoles_sub)
      (fun u _ => by
        by_cases hu0 : u = 0
        · exact hu0 ▸ hF_ord_zero
        · exact le_trans (by decide : (-1 : WithTop ℤ) ≤ (0 : ℤ)) (hF_ord_ne u hu0))
    rw [hres_eq]
    have hset_eq : Rectangle z w ∩ {u | meromorphicOrderAt F u < 0} =
        ({0} : Set ℂ) ∩ {u | meromorphicOrderAt F u < 0} := by
      ext u
      constructor
      · intro hu; exact ⟨hpoles_sub hu, hu.2⟩
      · intro ⟨hu0, hneg⟩; exact ⟨hu0 ▸ h0_mem, hneg⟩
    rw [sumResiduesIn_inter_eq_of_set_eq hset_eq fun u hu hnot => by
      have hu0 : u = 0 := hu
      rw [hu0]
      exact residue_eq_zero_of_not_pole_of_meromorphicAt (hF_mero 0) (not_lt.mp (hu0 ▸ hnot))]
    unfold sumResiduesIn
    rw [tsum_singleton (0 : ℂ) (fun u => residue F u), hres0]
  -- Step 2: Send `T → ∞` using `DiffVertRect_eq_UpperLowerUs`.
  have hint_pos : Integrable (fun t : ℝ => F ((c : ℂ) + (t : ℂ) * Complex.I)) :=
    vertical_integrable_afe hk f hG s hc.ne'
  have hint_neg : Integrable (fun t : ℝ => F ((-c : ℂ) + (t : ℂ) * Complex.I)) :=
    vertical_integrable_afe hk f hG s (neg_ne_zero.mpr hc.ne')
  obtain ⟨M, hM, hMb⟩ := completedLStd_bounded_on_strip q hk f (s.re - c) (s.re + c)
  obtain ⟨C, hC, hCb⟩ := hG.strip_decay (-c) c
  have hH_zero : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun T : ℝ => HIntegral F (-c) c (sgn * T)) atTop (nhds 0) := by
    intro sgn hsgn
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ T : ℝ, 0 < T →
        ‖HIntegral F (-c) c (sgn * T)‖ ≤
          (2 * c * M * C) * (Real.exp (-(T ^ 2) / 2) / T) := by
      intro T hT
      unfold HIntegral
      have hle : (-c : ℝ) ≤ c := by linarith
      calc ‖∫ x in (-c)..c, F ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖
          ≤ ∫ x in (-c)..c, ‖F ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hle
        _ ≤ ∫ _x in (-c)..c, (M * C * Real.exp (-(T ^ 2) / 2) / T) := by
            refine intervalIntegral.integral_mono_on hle ?_ intervalIntegrable_const fun x hx => ?_
            · have hcont : ContinuousOn (fun x : ℝ => F ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)) (Icc (-c) c) := by
                have h1 : Continuous (fun x : ℝ => (x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I) := by fun_prop
                refine ((hH_diff.continuous.comp h1).div h1 fun x h0 => ?_).continuousOn
                have him := congrArg Complex.im h0
                simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
                  Complex.I_im, Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add,
                  Complex.zero_im] at him
                have habs : |sgn * T| = T := by rw [abs_mul, hsgn, one_mul, abs_of_pos hT]
                rw [him, abs_zero] at habs; linarith
              exact (hcont.norm).intervalIntegrable_of_Icc hle
            · set u : ℂ := (x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I
              have hu_re : u.re = x := by simp [u]
              have hu_im : u.im = sgn * T := by simp [u]
              have hsu_re : (s + u).re = s.re + x := by simp [hu_re]
              have hL : ‖completedLStd q hk f (s + u)‖ ≤ M :=
                hMb (s + u) (by linarith [hx.1]) (by linarith [hx.2])
              have hsq_sgn : (sgn * T) ^ 2 = T ^ 2 := by
                have : sgn ^ 2 = 1 := by rw [← sq_abs, hsgn]; norm_num
                rw [mul_pow, this, one_mul]
              have hGu : ‖G u‖ ≤ C * Real.exp (-(T ^ 2) / 2) := by
                simpa [hu_im, hsq_sgn] using hCb u (by linarith [hx.1]) (by linarith [hx.2])
              have hnorm_u : T ≤ ‖u‖ := by
                have := Complex.abs_im_le_norm u
                rw [hu_im, abs_mul, hsgn, one_mul, abs_of_pos hT] at this
                exact this
              rw [norm_div, norm_mul]
              calc ‖completedLStd q hk f (s + u)‖ * ‖G u‖ / ‖u‖
                  ≤ (M * (C * Real.exp (-(T ^ 2) / 2))) / T :=
                    div_le_div₀ (by positivity)
                      (mul_le_mul hL hGu (norm_nonneg _) hM) hT hnorm_u
                _ = M * C * Real.exp (-(T ^ 2) / 2) / T := by ring
        _ = (2 * c * M * C) * (Real.exp (-(T ^ 2) / 2) / T) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hlim_rhs : Tendsto (fun T : ℝ => (2 * c * M * C) * (Real.exp (-(T ^ 2) / 2) / T)) atTop (nhds 0) := by
      have hexp : Tendsto (fun T : ℝ => Real.exp (-(T ^ 2) / 2)) atTop (nhds 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        have hsq : Tendsto (fun T : ℝ => T ^ 2 / 2) atTop atTop :=
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num : (0 : ℝ) < 2)
        exact (Filter.tendsto_neg_atTop_atBot.comp hsq).congr fun T => by
          simp only [Function.comp_apply]; ring
      have hinv : Tendsto (fun T : ℝ => T⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
      simpa [div_eq_mul_inv] using (hexp.mul hinv).const_mul (2 * c * M * C)
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT; exact hbound T hT) hlim_rhs
  have hU_zero : Tendsto (fun T : ℝ => UpperUIntegral F (-c) c T) atTop (nhds 0) := by
    unfold UpperUIntegral
    have h1 := hH_zero 1 (by norm_num)
    simp only [one_mul] at h1
    have h2 := (tendsto_tail_Ici_zero hint_pos).const_smul Complex.I
    have h3 := (tendsto_tail_Ici_zero hint_neg).const_smul Complex.I
    simpa using (h1.add h2).sub h3
  have hL_zero : Tendsto (fun T : ℝ => LowerUIntegral F (-c) c T) atTop (nhds 0) := by
    unfold LowerUIntegral
    have h1 := hH_zero (-1) (by norm_num)
    simp only [neg_one_mul] at h1
    have h2 := (tendsto_tail_Iic_zero hint_pos).const_smul Complex.I
    have h3 := (tendsto_tail_Iic_zero hint_neg).const_smul Complex.I
    simpa using (h1.sub h2).add h3
  have hdiff_zero : VerticalIntegral' F c - VerticalIntegral' F (-c) - completedLStd q hk f s = 0 := by
    have htend : Tendsto
        (fun _ : ℝ => VerticalIntegral' F c - VerticalIntegral' F (-c) - completedLStd q hk f s)
        atTop (nhds 0) := by
      have hrhs : Tendsto (fun T : ℝ =>
          (1 / (2 * (π : ℂ) * Complex.I)) • (UpperUIntegral F (-c) c T - LowerUIntegral F (-c) c T))
          atTop (nhds 0) := by
        simpa using (hU_zero.sub hL_zero).const_smul (1 / (2 * (π : ℂ) * Complex.I))
      refine hrhs.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      have hD := DiffVertRect_eq_UpperLowerUs (σ := -c) (σ' := c) (T := T)
        (by simpa using hint_neg) hint_pos
      have hD' := congrArg (fun v => (1 / (2 * (π : ℂ) * Complex.I)) • v) hD
      rw [smul_sub, smul_sub] at hD'
      have hrect' : RectangleIntegral' F (((-c : ℝ) : ℂ) - Complex.I * (T : ℂ))
          ((c : ℂ) + Complex.I * (T : ℂ)) = completedLStd q hk f s := by
        simpa [Complex.ofReal_neg] using hrect T hT
      have hLHS : (1 / (2 * (π : ℂ) * Complex.I)) • VerticalIntegral F c -
          (1 / (2 * (π : ℂ) * Complex.I)) • VerticalIntegral F (-c) -
          (1 / (2 * (π : ℂ) * Complex.I)) •
            RectangleIntegral F (((-c : ℝ) : ℂ) - Complex.I * (T : ℂ)) ((c : ℂ) + Complex.I * (T : ℂ)) =
          VerticalIntegral' F c - VerticalIntegral' F (-c) - completedLStd q hk f s := by
        rw [← hrect']
      exact hD'.symm.trans hLHS
    exact tendsto_const_nhds_iff.mp htend
  have hsep : completedLStd q hk f s = VerticalIntegral' F c - VerticalIntegral' F (-c) :=
    (sub_eq_zero.mp hdiff_zero).symm
  -- Step 3: Change variables `t ↦ -t` in `VerticalIntegral' F (-c)` and apply functional equation!
  have hneg_eq : -VerticalIntegral' F (-c) =
      Complex.I ^ k *
        VerticalIntegral' (fun u => completedLStd q hk (frickeOp q k f) ((1 - s) + u) * G u / u) c := by
    unfold VerticalIntegral' VerticalIntegral
    simp only [smul_eq_mul, ← mul_assoc, Complex.ofReal_neg]
    have hint_neg_sub : ∫ t : ℝ, F ((-c : ℂ) + (t : ℂ) * Complex.I) =
        ∫ t : ℝ, F ((-c : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) :=
      (integral_neg_eq_self (fun t : ℝ => F ((-c : ℂ) + (t : ℂ) * Complex.I)) volume).symm
    rw [hint_neg_sub]
    have hpt : (fun t : ℝ => F ((-c : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) =
        fun t : ℝ => -(Complex.I ^ k *
          (completedLStd q hk (frickeOp q k f) ((1 - s) + ((c : ℂ) + (t : ℂ) * Complex.I)) *
            G ((c : ℂ) + (t : ℂ) * Complex.I) / ((c : ℂ) + (t : ℂ) * Complex.I))) := by
      ext t
      set u : ℂ := (c : ℂ) + (t : ℂ) * Complex.I
      have hneg_u : (-c : ℂ) + ((-t : ℝ) : ℂ) * Complex.I = -u := by
        simp [u]; ring
      rw [hneg_u]
      change completedLStd q hk f (s + -u) * G (-u) / (-u) = _
      rw [hG.even u, completedLStd_functional_equation q hk f (s + -u)]
      have harg : 1 - (s + -u) = (1 - s) + u := by ring
      rw [harg, div_neg]; ring
    rw [hpt, integral_neg, integral_const_mul]
    ring
  rw [hsep, sub_eq_add_neg, hneg_eq]

/-- Concrete non-vacuity witness: `gaussianAFEWeight` satisfies `AFEWeight` and splits `Λ_std(s, Δ)`
across `Re u = 2` via `afe_contour_shift`. -/
example (s : ℂ) :
    AFEWeight (fun u : ℂ => Complex.exp (u ^ 2)) ∧
      completedLStd 1 (by decide : (0 : ℤ) < 12)
          FormalMath.ModularForms.discriminantGamma0 s =
        VerticalIntegral' (fun u =>
          completedLStd 1 (by decide : (0 : ℤ) < 12)
            FormalMath.ModularForms.discriminantGamma0 (s + u) *
            Complex.exp (u ^ 2) / u) 2 +
        Complex.I ^ (12 : ℤ) *
          VerticalIntegral' (fun u =>
            completedLStd 1 (by decide : (0 : ℤ) < 12)
              (frickeOp 1 12 FormalMath.ModularForms.discriminantGamma0)
              ((1 - s) + u) * Complex.exp (u ^ 2) / u) 2 :=
  ⟨gaussianAFEWeight, afe_contour_shift 1 (by decide) _ gaussianAFEWeight s (by norm_num)⟩

end Foundations.LibGL2
