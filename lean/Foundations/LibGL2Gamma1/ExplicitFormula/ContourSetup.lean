/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Foundations.LibGL2Gamma1.ExplicitFormula.ZeroCount
import FormalMath.Zeta23.WeilEF.Main

set_option autoImplicit false

namespace Foundations.LibGL2Gamma1.ExplicitFormula

open Complex MeasureTheory Filter Set Finset CongruenceSubgroup Topology
open FormalMath.ModularForms Foundations.LibGL2
open scoped Real BigOperators ArithmeticFunction

/-! ## 1. Wide-Strip `Hfn` Decay (`-3/2 ≤ σ ≤ 5/2`) & Dual FE Logarithmic-Derivative Symmetry -/

/-- Uniform decay of `Hfn k_test` on the zero-Deligne wide strip `-3/2 ≤ σ ≤ 5/2`:
`‖Hfn k_test (σ + i t)‖ ≤ C / (1 + t²)`. -/
lemma norm_Hfn_le_wide {k_test : ℝ → ℂ} (hk : ContDiff ℝ 2 k_test) (hkc : HasCompactSupport k_test) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ t : ℝ, -3 / 2 ≤ σ → σ ≤ 5 / 2 →
      ‖Zeta23.WeilEF.Hfn k_test ((σ : ℂ) + t * I)‖ ≤ C / (1 + t ^ 2) := by
  obtain ⟨Λ₁, hΛ₁⟩ := Zeta23.EF.exists_abs_le_of_hasCompactSupport hkc
  set B : ℝ := max Λ₁ 0
  have hsupp : ∀ u, k_test u ≠ 0 → |u| ≤ B := fun u hu => (hΛ₁ u hu).trans (le_max_left _ _)
  have hB0 : 0 ≤ B := le_max_right _ _
  have hki : Integrable k_test := hk.continuous.integrable_of_hasCompactSupport hkc
  set A : ℝ := Real.exp (2 * B) * ((∫ u, ‖k_test u‖) + ∫ u, ‖deriv (deriv k_test) u‖)
  have hI1 : 0 ≤ ∫ u, ‖k_test u‖ := integral_nonneg fun _ => norm_nonneg _
  have hI2 : 0 ≤ ∫ u, ‖deriv (deriv k_test) u‖ := integral_nonneg fun _ => norm_nonneg _
  have hA0 : 0 ≤ A := by positivity
  refine ⟨2 * A, by positivity, fun σ t hσ1 hσ2 => ?_⟩
  rw [Zeta23.WeilEF.Hfn_apply]
  set z : ℂ := (t : ℂ) + ((1 / 2 - σ : ℝ) : ℂ) * I
  have hzim : z.im = 1 / 2 - σ := by simp [z]
  have hzre : z.re = t := by simp [z]
  have him : |z.im| ≤ 2 := by rw [hzim, abs_le]; constructor <;> linarith
  have hexp : Real.exp (|z.im| * B) ≤ Real.exp (2 * B) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right him hB0)
  have hzn : |t| ≤ ‖z‖ := by rw [← hzre]; exact Complex.abs_re_le_norm z
  have ht2 : 0 < 1 + t ^ 2 := by positivity
  by_cases ht : |t| ≤ 1
  · have h1 := Zeta23.norm_paperFT_le hki hsupp z
    calc ‖Zeta23.paperFT k_test z‖ ≤ Real.exp (|z.im| * B) * ∫ u, ‖k_test u‖ := h1
      _ ≤ Real.exp (2 * B) * ∫ u, ‖k_test u‖ := by gcongr
      _ ≤ A := by dsimp only [A]; nlinarith [Real.exp_pos (2 * B)]
      _ ≤ 2 * A / (1 + t ^ 2) := by
          rw [le_div_iff₀ ht2]; have : t ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
          nlinarith
  · push Not at ht
    have hz0 : z ≠ 0 := by intro h; rw [h] at hzn; simp at hzn; rw [hzn] at ht; simp at ht; linarith
    have h2 := Zeta23.norm_paperFT_le_div hk hsupp hz0
    have hzsq : t ^ 2 ≤ ‖z‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hzn 2
    have ht1 : 1 ≤ t ^ 2 := by rw [← sq_abs]; nlinarith
    calc ‖Zeta23.paperFT k_test z‖ ≤ Real.exp (|z.im| * B) * (∫ u, ‖deriv (deriv k_test) u‖) / ‖z‖ ^ 2 := h2
      _ ≤ Real.exp (2 * B) * (∫ u, ‖deriv (deriv k_test) u‖) / t ^ 2 := by gcongr
      _ ≤ A / t ^ 2 := by gcongr; dsimp only [A]; nlinarith [Real.exp_pos (2 * B)]
      _ ≤ 2 * A / (1 + t ^ 2) := by rw [div_le_div_iff₀ (by positivity) ht2]; nlinarith

private lemma logDeriv_comp_one_sub_dual {g₁ g₂ : ℂ → ℂ} {ε : ℂ} (hε : ε ≠ 0)
    (hg₂ : Differentiable ℂ g₂) (hfe : ∀ z, g₁ z = ε * g₂ (1 - z)) (s : ℂ) :
    logDeriv g₁ (1 - s) = -logDeriv g₂ s := by
  have hd_sub : HasDerivAt (fun z : ℂ => 1 - z) (-1) (1 - s) := (hasDerivAt_id (1 - s)).const_sub (1 : ℂ)
  have h11 : 1 - (1 - s) = s := by ring
  have hd_comp : HasDerivAt (fun z : ℂ => g₂ (1 - z)) (deriv g₂ s * (-1)) (1 - s) := by
    have h := HasDerivAt.comp (1 - s) (hg₂.differentiableAt (x := 1 - (1 - s))).hasDerivAt hd_sub
    rwa [h11] at h
  have hd : HasDerivAt g₁ (-ε * deriv g₂ s) (1 - s) :=
    ((hd_comp.const_mul ε).congr_of_eventuallyEq (Filter.Eventually.of_forall hfe)).congr_deriv (by ring)
  rw [logDeriv_apply, logDeriv_apply, hd.deriv, hfe (1 - s), h11]
  by_cases h0 : g₂ s = 0
  · simp [h0]
  · field_simp [hε, h0]

/-- Dual functional-equation logarithmic derivative symmetry:
if `W_q f = w_f • f̄` with `w_f ≠ 0`, then `logDeriv Λ_std(f)(1 - s) = -logDeriv Λ_std(f̄)(s)`. -/
lemma logDeriv_completedLStdGamma1_one_sub_conj {q : ℕ} [NeZero q] {k : ℤ} (hk : 0 < k)
    {f : CuspForm (Gamma1 q) k} {w_f : ℂ} (hw_ne : w_f ≠ 0)
    (hw_eig : frickeOpGamma1 q k f = w_f • conjCuspFormGamma1 f) (s : ℂ) :
    logDeriv (completedLStdGamma1 q hk f) (1 - s) =
      -logDeriv (completedLStdGamma1 q hk (conjCuspFormGamma1 f)) s :=
  logDeriv_comp_one_sub_dual (mul_ne_zero (zpow_ne_zero _ Complex.I_ne_zero) hw_ne)
    (differentiable_completedLStdGamma1 q hk (conjCuspFormGamma1 f))
    (completedLStdGamma1_functional_equation_conj q hk hw_eig) s

/-- **Zero-Deligne Rectangle Argument Principle (`[-3/2, 5/2] × [-R, R]`, zero poles):** -/
theorem gamma1_rectangle_identity {q : ℕ} [NeZero q] {k : ℤ} (hk : 2 ≤ k)
    {χ : DirichletCharacter ℂ q} {f : nebentypusSubmodule q k χ}
    (hf : IsNebentypusHeckeNewform q k χ f)
    {k_test : ℝ → ℂ} (hk2 : ContDiff ℝ 2 k_test) (hkc : HasCompactSupport k_test)
    {R : ℝ} (hR : 10 ≤ R)
    (hgood : ∀ s : ℂ, (s.im = R ∨ s.im = -R) → -3 / 2 ≤ s.re → s.re ≤ 5 / 2 →
      completedLStdGamma1 q (by omega) f.1 s ≠ 0) :
    ∃ Z : Finset ℂ,
      ((Z : Set ℂ) = {ρ : ℂ | completedLStdGamma1 q (by omega) f.1 ρ = 0 ∧ -R < ρ.im ∧ ρ.im < R}) ∧
      RectangleIntegral'
          (fun s => Zeta23.WeilEF.Hfn k_test s * logDeriv (completedLStdGamma1 q (by omega) f.1) s)
          ((-3 / 2 : ℝ) - R * I) ((5 / 2 : ℝ) + R * I) =
        ∑ ρ ∈ Z, (analyticOrderNatAt (completedLStdGamma1 q (by omega) f.1) ρ : ℂ) *
          Zeta23.WeilEF.Hfn k_test ρ := by
  classical
  have hk0 : 0 < k := by omega
  set z : ℂ := ((-3 / 2 : ℝ) : ℂ) - (R : ℂ) * Complex.I
  set w : ℂ := ((5 / 2 : ℝ) : ℂ) + (R : ℂ) * Complex.I
  have hzre : z.re = -3 / 2 := by simp [z]
  have hzim : z.im = -R := by simp [z]
  have hwre : w.re = 5 / 2 := by simp [w]
  have hwim : w.im = R := by simp [w]
  have hre : z.re ≤ w.re := by rw [hzre, hwre]; norm_num
  have him : z.im ≤ w.im := by rw [hzim, hwim]; linarith
  have hmem : ∀ s : ℂ, s ∈ Rectangle z w ↔ (-3 / 2 ≤ s.re ∧ s.re ≤ 5 / 2) ∧ (-R ≤ s.im ∧ s.im ≤ R) := fun s => by
    simp only [Rectangle, Complex.mem_reProdIm, hzre, hzim, hwre, hwim,
      Set.uIcc_of_le (show (-3 / 2 : ℝ) ≤ 5 / 2 by norm_num),
      Set.uIcc_of_le (show (-R : ℝ) ≤ R by linarith), Set.mem_Icc]
  have hfin := finite_gamma1_zeros_window hk hf (-R) R
  set Z : Finset ℂ := hfin.toFinset
  have hZcoe : (Z : Set ℂ) = {ρ : ℂ | completedLStdGamma1 q hk0 f.1 ρ = 0 ∧ -R < ρ.im ∧ ρ.im < R} := by
    ext ρ
    simp only [Z, Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h0, h1, h2⟩
      have hre_b := completedLStdGamma1_zero_re_bounds hk hf h0
      exact ⟨h0, h1, lt_of_le_of_ne h2 fun heq =>
        hgood ρ (Or.inl heq) (by linarith [hre_b.1]) (by linarith [hre_b.2]) h0⟩
    · rintro ⟨h0, h1, h2⟩; exact ⟨h0, h1, h2.le⟩
  refine ⟨Z, hZcoe, ?_⟩
  have hg : AnalyticOnNhd ℂ (Zeta23.WeilEF.Hfn k_test) (Rectangle z w) := fun s _ =>
    ((Zeta23.WeilEF.differentiable_paperFT hk2.continuous hkc).comp
      ((differentiable_id.sub_const _).div_const _)).analyticAt s
  have hborder : ∀ s ∈ RectangleBorder z w, completedLStdGamma1 q hk0 f.1 s ≠ 0 := by
    intro s hs h0
    obtain ⟨⟨hr1, hr2⟩, ⟨hi1, hi2⟩⟩ := (hmem s).mp (rectangleBorder_subset_rectangle z w hs)
    simp only [RectangleBorder, Set.mem_union, Complex.mem_reProdIm, Set.mem_singleton_iff,
      hzre, hzim, hwre, hwim] at hs
    rcases hs with ((⟨_, h'⟩ | ⟨h', _⟩) | ⟨_, h'⟩) | ⟨h', _⟩
    · exact hgood s (Or.inr h') hr1 hr2 h0
    · linarith [(completedLStdGamma1_zero_re_bounds hk hf h0).1]
    · exact hgood s (Or.inl h') hr1 hr2 h0
    · linarith [(completedLStdGamma1_zero_re_bounds hk hf h0).2]
  have hZchar : ∀ s ∈ Rectangle z w \ ((∅ : Finset ℂ) : Set ℂ),
      (completedLStdGamma1 q hk0 f.1 s = 0 ↔ s ∈ Z) := by
    rintro s ⟨hsrect, _⟩
    obtain ⟨⟨hr1, hr2⟩, ⟨hi1, hi2⟩⟩ := (hmem s).mp hsrect
    simp only [Z, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · intro h0
      exact ⟨h0, lt_of_le_of_ne hi1 fun heq => hgood s (Or.inr heq.symm) hr1 hr2 h0, hi2⟩
    · rintro ⟨h0, _, _⟩; exact h0
  have hZsub : (Z : Set ℂ) ⊆ Rectangle z w := fun ρ hρ => by
    have ⟨h0, h1, h2⟩ := hfin.mem_toFinset.mp hρ
    have hre_b := completedLStdGamma1_zero_re_bounds hk hf h0
    exact (hmem ρ).mpr ⟨⟨by linarith [hre_b.1], by linarith [hre_b.2]⟩, h1.le, h2⟩
  simpa using Zeta23.Analytic.rectangleIntegral'_mul_logDeriv_of_poles hre him Z ∅
    (Finset.disjoint_empty_right Z) (fun _ h => by simp at h)
    (fun s _ => (differentiable_completedLStdGamma1 q hk0 f.1).analyticAt s) hg hborder hZchar hZsub
    (fun _ => 0) (fun _ h => by simp at h)

/-! ## 2. Vertical-Line Continuity, Splitting & Integrability (`Re s = 5/2`) -/

lemma continuous_logDeriv_gl2GammaFactor_five_halves {q : ℕ} [NeZero q] {k : ℤ} (hk : 2 ≤ k) :
    Continuous (fun t : ℝ => logDeriv (gl2GammaFactor q k) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I)) := by
  have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have heq : (fun t : ℝ => logDeriv (gl2GammaFactor q k) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
      fun t : ℝ => Complex.log (((Real.sqrt q / (2 * π) : ℝ) : ℂ)) +
        Complex.digamma (((5 / 2 : ℂ) + (t : ℂ) * Complex.I) + ((k : ℂ) - 1) / 2) := by
    ext t
    exact logDeriv_gl2GammaFactor_eq fun m hm => by
      have := congrArg Complex.re hm; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [heq]
  refine continuous_const.add ?_
  have hopen : IsOpen {z : ℂ | (0 : ℝ) < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableOn ℂ Complex.Gamma {z : ℂ | (0 : ℝ) < z.re} := fun z hz =>
    (Complex.differentiableAt_Gamma z fun m hm => by
      have := congrArg Complex.re hm; simp at this; change (0 : ℝ) < z.re at hz
      linarith [Nat.cast_nonneg (α := ℝ) m]).differentiableWithinAt
  have han : AnalyticOnNhd ℂ Complex.Gamma {z : ℂ | (0 : ℝ) < z.re} := hdiff.analyticOnNhd hopen
  have hdig : ContinuousOn Complex.digamma {z : ℂ | (0 : ℝ) < z.re} :=
    han.deriv.continuousOn.div han.continuousOn fun z hz => Complex.Gamma_ne_zero fun m hm => by
      have := congrArg Complex.re hm; simp at this; change (0 : ℝ) < z.re at hz
      linarith [Nat.cast_nonneg (α := ℝ) m]
  exact hdig.comp_continuous (by fun_prop) fun t => by simp; linarith

lemma continuous_logDeriv_completedLStdGamma1_five_halves {q : ℕ} [NeZero q] {k : ℤ} (hk : 2 ≤ k)
    {χ : DirichletCharacter ℂ q} {f : nebentypusSubmodule q k χ}
    (hf : IsNebentypusHeckeEigenform q k χ f) :
    Continuous (fun t : ℝ => logDeriv (completedLStdGamma1 q (by omega) f.1) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I)) := by
  have hk0 : 0 < k := by omega
  have han : AnalyticOnNhd ℂ (completedLStdGamma1 q hk0 f.1) Set.univ :=
    fun z _ => (differentiable_completedLStdGamma1 q hk0 f.1).analyticAt z
  have hne : ∀ t : ℝ, completedLStdGamma1 q hk0 f.1 ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := fun t =>
    completedLStdGamma1_ne_zero_of_re_gt_two hk0 hf (by simp; norm_num)
  exact ((han.deriv.continuousOn.comp_continuous (by fun_prop) fun _ => Set.mem_univ _).div
    ((differentiable_completedLStdGamma1 q hk0 f.1).continuous.comp (by fun_prop)) hne)

lemma logDeriv_completedLStdGamma1_split_five_halves {q : ℕ} [NeZero q] {k : ℤ} (hk : 2 ≤ k)
    {χ : DirichletCharacter ℂ q} {f : nebentypusSubmodule q k χ}
    (hf : IsNebentypusHeckeEigenform q k χ f) (t : ℝ) :
    logDeriv (completedLStdGamma1 q (by omega) f.1) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) =
      logDeriv (gl2GammaFactor q k) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) +
        logDeriv (gl2LFunctionGamma1 q (by omega) f.1) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
  have hk0 : 0 < k := by omega
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set s : ℂ := (5 / 2 : ℂ) + (t : ℂ) * Complex.I
  have hs_re : (2 : ℝ) < s.re := by simp [s]; norm_num
  have hG_ne : gl2GammaFactor q k s ≠ 0 := gl2GammaFactor_ne_zero (by simp [s]; linarith)
  have hL_ne : gl2LFunctionGamma1 q hk0 f.1 s ≠ 0 := gl2LFunctionGamma1_ne_zero_of_re_gt_two hk0 hf hs_re
  have hG_diff : DifferentiableAt ℂ (gl2GammaFactor q k) s := by
    have hsq : (0 : ℝ) < Real.sqrt q :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q)))
    have hbase_ne : (((Real.sqrt q / (2 * π) : ℝ) : ℂ)) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (div_pos hsq (by positivity)).ne'
    have hu : DifferentiableAt ℂ (fun w : ℂ => w + ((k : ℂ) - 1) / 2) s := by fun_prop
    have hu_ne : ∀ m : ℕ, s + ((k : ℂ) - 1) / 2 ≠ -(m : ℂ) := fun m hm => by
      have := congrArg Complex.re hm; simp [s] at this; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hfn : gl2GammaFactor q k = fun w =>
        (((Real.sqrt q / (2 * π) : ℝ) : ℂ) ^ (w + ((k : ℂ) - 1) / 2)) *
          Complex.Gamma (w + ((k : ℂ) - 1) / 2) := funext (gl2GammaFactor_eq_ratio_mul_gamma q k)
    rw [hfn]
    exact (hu.const_cpow (Or.inl hbase_ne)).mul
      (DifferentiableAt.comp (g := Complex.Gamma) s (Complex.differentiableAt_Gamma _ hu_ne) hu)
  have hL_diff : DifferentiableAt ℂ (gl2LFunctionGamma1 q hk0 f.1) s :=
    ((differentiable_completedLStdGamma1 q hk0 f.1).differentiableAt).div hG_diff hG_ne
  have hev : completedLStdGamma1 q hk0 f.1 =ᶠ[nhds s]
      fun z => gl2GammaFactor q k z * gl2LFunctionGamma1 q hk0 f.1 z := by
    have hopen : IsOpen {z : ℂ | (1 : ℝ) < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by change (1 : ℝ) < s.re; linarith)] with z hz
    have hGz : gl2GammaFactor q k z ≠ 0 := gl2GammaFactor_ne_zero (by change (1 : ℝ) < z.re at hz; linarith)
    simp [gl2LFunctionGamma1, mul_div_cancel₀ _ hGz]
  rw [show logDeriv (completedLStdGamma1 q hk0 f.1) s =
      logDeriv (fun z => gl2GammaFactor q k z * gl2LFunctionGamma1 q hk0 f.1 z) s by
    unfold logDeriv; simp only [Pi.div_apply]; rw [hev.deriv_eq, hev.eq_of_nhds]]
  exact logDeriv_fun_mul (f := gl2GammaFactor q k) (g := gl2LFunctionGamma1 q hk0 f.1)
    s hG_ne hL_ne hG_diff hL_diff

lemma integrable_Hfn_mul_logDeriv_gl2GammaFactor_wide {q : ℕ} [NeZero q] {k : ℤ} (hk : 2 ≤ k)
    {k_test : ℝ → ℂ} (hk2 : ContDiff ℝ 2 k_test) (hkc : HasCompactSupport k_test) :
    Integrable (fun t : ℝ =>
      (Zeta23.WeilEF.Hfn k_test ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) +
        Zeta23.WeilEF.Hfn k_test ((-3 / 2 : ℂ) - (t : ℂ) * Complex.I)) *
      logDeriv (gl2GammaFactor q k) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I)) := by
  obtain ⟨C_H, hC_H, hH_bd⟩ := norm_Hfn_le_wide hk2 hkc
  obtain ⟨C_Γ, hC_Γ, hΓ_bd⟩ := norm_logDeriv_gl2GammaFactor_le_wide (q := q) hk
  have hcont_G := continuous_logDeriv_gl2GammaFactor_five_halves (q := q) hk
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont_G.continuousOn (s := Set.Icc (-1 : ℝ) 1))
  set M_G : ℝ := max (max M₁ C_Γ) 1
  have hMG_pos : 0 < M_G := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hG_all : ∀ t : ℝ, ‖logDeriv (gl2GammaFactor q k) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      M_G * Real.log (|t| + 3) := fun t => by
    by_cases ht : 1 ≤ |t|
    · have h1 := hΓ_bd ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) (by simp; norm_num) (by simp) (by simpa using ht)
      simp only [Complex.add_im, Complex.div_ofNat_im, Complex.im_ofNat, zero_div, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero,
        add_zero, zero_add] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
        (Real.log_nonneg (by linarith)))
    · push Not at ht
      have h1 := hM₁ t (abs_le.mp ht.le)
      have hlog1 : 1 ≤ Real.log (|t| + 3) := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9, abs_nonneg t])
      exact h1.trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_mul_of_one_le_right hMG_pos.le hlog1))
  have hcont_H1 : Continuous (fun t : ℝ => Zeta23.WeilEF.Hfn k_test ((5 / 2 : ℂ) + (t : ℂ) * Complex.I)) :=
    (Zeta23.WeilEF.continuous_Hfn_line hk2 hkc (5 / 2)).congr fun t => by congr 1; push_cast; ring
  have hcont_H2 : Continuous (fun t : ℝ => Zeta23.WeilEF.Hfn k_test ((-3 / 2 : ℂ) - (t : ℂ) * Complex.I)) :=
    (Zeta23.WeilEF.continuous_Hfn_reflect hk2 hkc (5 / 2)).congr fun t => by congr 1; push_cast; ring
  have hcont_all := (hcont_H1.add hcont_H2).mul hcont_G
  have hdom_int : Integrable (fun t : ℝ => (1 + t ^ 2) ^ (-(3 / 4 : ℝ))) := by
    have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 3 / 2) (by norm_num)
    refine h.congr (Filter.Eventually.of_forall fun t => ?_)
    dsimp only; rw [Real.norm_eq_abs, sq_abs]; congr 1; norm_num
  refine (hdom_int.const_mul (2 * C_H * M_G * 10)).mono' hcont_all.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  have hH1 : ‖Zeta23.WeilEF.Hfn k_test ((5 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_H / (1 + t ^ 2) := by
    have h := hH_bd (5 / 2) t (by norm_num) (by norm_num)
    simpa [show ((5 / 2 : ℝ) : ℂ) = (5 / 2 : ℂ) by push_cast; rfl] using h
  have hH2 : ‖Zeta23.WeilEF.Hfn k_test ((-3 / 2 : ℂ) - (t : ℂ) * Complex.I)‖ ≤ C_H / (1 + t ^ 2) := by
    rw [show (-3 / 2 : ℂ) - (t : ℂ) * Complex.I = ((-3 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    simpa [neg_sq] using hH_bd (-3 / 2) (-t) (by norm_num) (by norm_num)
  have hlog_le : Real.log (|t| + 3) ≤ 10 * (1 + t ^ 2) ^ (1 / 4 : ℝ) := by
    have h1 := Zeta23.WeilEF.log_two_add_le (abs_nonneg t)
    have h2 : Real.log (|t| + 3) ≤ 2 * Real.log (2 + |t|) := by
      calc Real.log (|t| + 3) ≤ Real.log ((2 + |t|) ^ 2) :=
            Real.log_le_log (by positivity) (by nlinarith [abs_nonneg t])
        _ = 2 * Real.log (2 + |t|) := by rw [Real.log_pow]; push_cast; rfl
    rw [sq_abs] at h1; linarith
  have hHsum : ‖Zeta23.WeilEF.Hfn k_test ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) +
      Zeta23.WeilEF.Hfn k_test ((-3 / 2 : ℂ) - (t : ℂ) * Complex.I)‖ ≤ 2 * C_H / (1 + t ^ 2) :=
    calc _ ≤ ‖Zeta23.WeilEF.Hfn k_test ((5 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ +
          ‖Zeta23.WeilEF.Hfn k_test ((-3 / 2 : ℂ) - (t : ℂ) * Complex.I)‖ := norm_add_le _ _
      _ ≤ C_H / (1 + t ^ 2) + C_H / (1 + t ^ 2) := add_le_add hH1 hH2
      _ = 2 * C_H / (1 + t ^ 2) := by ring
  have hGbd : ‖logDeriv (gl2GammaFactor q k) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      M_G * (10 * (1 + t ^ 2) ^ (1 / 4 : ℝ)) :=
    (hG_all t).trans (mul_le_mul_of_nonneg_left hlog_le hMG_pos.le)
  rw [norm_mul]
  calc _ ≤ (2 * C_H / (1 + t ^ 2)) * (M_G * (10 * (1 + t ^ 2) ^ (1 / 4 : ℝ))) :=
        mul_le_mul hHsum hGbd (norm_nonneg _) (by positivity)
    _ = 2 * C_H * M_G * 10 * ((1 + t ^ 2) ^ (1 / 4 : ℝ) / (1 + t ^ 2)) := by ring
    _ = 2 * C_H * M_G * 10 * (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) := by
        congr 1; rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add (by positivity)]; congr 1; norm_num

lemma norm_logDeriv_gl2LFunctionGamma1_le_five_halves {q : ℕ} [NeZero q] {k : ℤ} (hk : 2 ≤ k)
    {χ : DirichletCharacter ℂ q} {f : nebentypusSubmodule q k χ}
    (hf : IsNebentypusHeckeEigenform q k χ f) :
    ∃ C_L : ℝ, 0 ≤ C_L ∧ ∀ t : ℝ,
      ‖logDeriv (gl2LFunctionGamma1 q (by omega) f.1) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_L := by
  have hvm := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (2 : ℂ)) (by simp)
  set C_L : ℝ := ∑' n : ℕ, 2 * ‖LSeries.term (fun m => (Λ m : ℂ)) (2 : ℂ) n‖
  refine ⟨C_L, tsum_nonneg fun _ => by positivity, fun t => ?_⟩
  have hneg := neg_logDeriv_gl2LFunctionGamma1_eq_LSeries (by omega) hf
    (s := (5 / 2 : ℂ) + (t : ℂ) * Complex.I) (by simp; norm_num)
  rw [← norm_neg, hneg, LSeries]
  have hsumm := (lSeriesSummable_gl2VonMangoldtChi hf
    (s := (5 / 2 : ℂ) + (t : ℂ) * Complex.I) (by simp; norm_num)).norm
  refine (norm_tsum_le_tsum_norm hsumm).trans (Summable.tsum_le_tsum (fun n => ?_) hsumm (hvm.norm.mul_left 2))
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div, norm_div,
    Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
    Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), ← mul_div_assoc]
  have hre52 : ((5 / 2 : ℂ) + (t : ℂ) * Complex.I).re = (5 / 2 : ℝ) := by simp
  have hpow52 : (n : ℝ) ^ (5 / 2 : ℝ) = Real.sqrt (n : ℝ) * (n : ℝ) ^ (2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hnpos]; norm_num
  rw [hre52, Complex.re_ofNat, hpow52,
    show ‖(Λ n : ℂ)‖ = Λ n by rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]]
  have hbd := norm_gl2VonMangoldtChi_le_two_sqrt_mul_vonMangoldt hf n
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc ‖gl2VonMangoldtChi q χ f.1 n‖ * (n : ℝ) ^ (2 : ℝ)
      ≤ (2 * Real.sqrt (n : ℝ) * Λ n) * (n : ℝ) ^ (2 : ℝ) := mul_le_mul_of_nonneg_right hbd (by positivity)
    _ = 2 * Λ n * (Real.sqrt (n : ℝ) * (n : ℝ) ^ (2 : ℝ)) := by ring

lemma integrable_Hfn_mul_logDeriv_gl2LFunctionGamma1 {q : ℕ} [NeZero q] {k : ℤ} (hk : 2 ≤ k)
    {χ : DirichletCharacter ℂ q} {f : nebentypusSubmodule q k χ}
    (hf : IsNebentypusHeckeEigenform q k χ f)
    {k_test : ℝ → ℂ} (hk2 : ContDiff ℝ 2 k_test) (hkc : HasCompactSupport k_test) :
    Integrable (fun t : ℝ =>
      Zeta23.WeilEF.Hfn k_test ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) *
        logDeriv (gl2LFunctionGamma1 q (by omega) f.1) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I)) := by
  have hk0 : 0 < k := by omega
  obtain ⟨C_H, hC_H, hH_bd⟩ := norm_Hfn_le_wide hk2 hkc
  obtain ⟨C_L, hC_L, hL_bd⟩ := norm_logDeriv_gl2LFunctionGamma1_le_five_halves hk hf
  have hcont_L : Continuous (fun t : ℝ =>
      logDeriv (gl2LFunctionGamma1 q hk0 f.1) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I)) := by
    have hsplit : (fun t : ℝ => logDeriv (gl2LFunctionGamma1 q hk0 f.1) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
        fun t : ℝ => logDeriv (completedLStdGamma1 q hk0 f.1) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) -
          logDeriv (gl2GammaFactor q k) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
      ext t; linear_combination -(logDeriv_completedLStdGamma1_split_five_halves hk hf t)
    rw [hsplit]
    exact (continuous_logDeriv_completedLStdGamma1_five_halves hk hf).sub
      (continuous_logDeriv_gl2GammaFactor_five_halves (q := q) hk)
  have hcont_H : Continuous (fun t : ℝ => Zeta23.WeilEF.Hfn k_test ((5 / 2 : ℂ) + (t : ℂ) * Complex.I)) :=
    (Zeta23.WeilEF.continuous_Hfn_line hk2 hkc (5 / 2)).congr fun t => by congr 1; push_cast; ring
  have hcont := hcont_H.mul hcont_L
  refine (integrable_inv_one_add_sq.const_mul (C_H * C_L)).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  have hH1 : ‖Zeta23.WeilEF.Hfn k_test ((5 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_H / (1 + t ^ 2) := by
    have h := hH_bd (5 / 2) t (by norm_num) (by norm_num)
    simpa [show ((5 / 2 : ℝ) : ℂ) = (5 / 2 : ℂ) by push_cast; rfl] using h
  rw [norm_mul]
  calc _ ≤ (C_H / (1 + t ^ 2)) * C_L := mul_le_mul hH1 (hL_bd t) (norm_nonneg _) (by positivity)
    _ = C_H * C_L * (1 + t ^ 2)⁻¹ := by ring

/-! ## 3. Archimedean Term & Exact Level-Shift Identity -/

/-- Archimedean + conductor integral term on the zero-Deligne contour `Re s = 5/2`. -/
noncomputable def archTermGamma1 (q : ℕ) (k : ℤ) (k_test : ℝ → ℂ) : ℂ :=
  (1 / (2 * π) : ℂ) * ∫ t : ℝ,
    (Zeta23.WeilEF.Hfn k_test ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) +
      Zeta23.WeilEF.Hfn k_test ((-3 / 2 : ℂ) - (t : ℂ) * Complex.I)) *
    logDeriv (gl2GammaFactor q k) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I)

/-- Exact level-shift identity for `archTermGamma1`: changing the level from `Q` to `q` shifts
`archTermGamma1` by exactly `(log (q / Q)) * k_test 0`, because the digamma factors cancel identically. -/
theorem archTermGamma1_sub_eq {q Q : ℕ} [NeZero q] [NeZero Q] {k : ℤ} (hk : 2 ≤ k)
    {k_test : ℝ → ℂ} (hk2 : ContDiff ℝ 2 k_test) (hkc : HasCompactSupport k_test) :
    archTermGamma1 q k k_test - archTermGamma1 Q k k_test =
      ((Real.log ((q : ℝ) / (Q : ℝ)) : ℝ) : ℂ) * k_test 0 := by
  have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
  have hdiff_G : ∀ t : ℝ,
      logDeriv (gl2GammaFactor q k) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) -
        logDeriv (gl2GammaFactor Q k) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) =
      (((Real.log ((q : ℝ) / (Q : ℝ)) / 2 : ℝ) : ℂ)) := fun t => by
    have hpole : ∀ m : ℕ, ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) + ((k : ℂ) - 1) / 2 ≠ -(m : ℂ) := fun m hm => by
      have := congrArg Complex.re hm; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [logDeriv_gl2GammaFactor_eq (q := q) hpole, logDeriv_gl2GammaFactor_eq (q := Q) hpole]
    rw [add_sub_add_right_eq_sub, ← Complex.ofReal_log (by positivity), ← Complex.ofReal_log (by positivity),
      ← Complex.ofReal_sub]
    congr 1
    rw [← Real.log_div (by positivity) (by positivity),
      div_div_div_cancel_right₀ (by positivity : (2 * π : ℝ) ≠ 0),
      ← Real.sqrt_div hq_pos.le, Real.log_sqrt (by positivity)]
  have hint_q := integrable_Hfn_mul_logDeriv_gl2GammaFactor_wide (q := q) hk hk2 hkc
  have hint_Q := integrable_Hfn_mul_logDeriv_gl2GammaFactor_wide (q := Q) hk hk2 hkc
  have hkb2 := Zeta23.WeilEF.tilt_contDiff hk2 2
  have hkbc := Zeta23.WeilEF.tilt_hasCompactSupport hkc 2
  have hkneg2 : ContDiff ℝ 2 (fun u : ℝ => k_test (-u)) := hk2.comp contDiff_neg
  have hknegc : HasCompactSupport (fun u : ℝ => k_test (-u)) := hkc.comp_homeomorph (Homeomorph.neg ℝ)
  have hline52 : ∀ (g : ℝ → ℂ) (t : ℝ),
      Zeta23.WeilEF.Hfn g ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) =
        Zeta23.paperFT (Zeta23.WeilEF.tilt g 2) t := fun g t => by
    have hl := Zeta23.WeilEF.Hfn_line g (5 / 2) t
    rw [show (5 / 2 : ℝ) - 1 / 2 = (2 : ℝ) by norm_num] at hl
    simpa [show ((5 / 2 : ℝ) : ℂ) = (5 / 2 : ℂ) by push_cast; rfl] using hl
  have hmirror : ∀ t : ℝ, Zeta23.WeilEF.Hfn k_test ((-3 / 2 : ℂ) - (t : ℂ) * Complex.I) =
      Zeta23.WeilEF.Hfn (fun u => k_test (-u)) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) := fun t => by
    have hm := Zeta23.WeilEF.Hfn_mirror k_test (5 / 2) t
    have h1 : (1 : ℂ) - ((5 / 2 : ℝ) : ℂ) - (t : ℂ) * Complex.I = (-3 / 2 : ℂ) - (t : ℂ) * Complex.I := by
      push_cast; ring
    have h2 : ((5 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I = (5 / 2 : ℂ) + (t : ℂ) * Complex.I := by push_cast; rfl
    rwa [h1, h2] at hm
  have hint_H1 : Integrable (fun t : ℝ => Zeta23.WeilEF.Hfn k_test ((5 / 2 : ℂ) + (t : ℂ) * Complex.I)) :=
    (Zeta23.EF.integrable_paperFT_ofReal (Zeta23.EF.integrable_fourier_of_contDiff_two hkb2 hkbc)).congr
      (Filter.Eventually.of_forall fun t => (hline52 k_test t).symm)
  have hint_H2 : Integrable (fun t : ℝ => Zeta23.WeilEF.Hfn k_test ((-3 / 2 : ℂ) - (t : ℂ) * Complex.I)) :=
    (Zeta23.EF.integrable_paperFT_ofReal (Zeta23.EF.integrable_fourier_of_contDiff_two
      (Zeta23.WeilEF.tilt_contDiff hkneg2 2) (Zeta23.WeilEF.tilt_hasCompactSupport hknegc 2))).congr
      (Filter.Eventually.of_forall fun t => by dsimp only; rw [hmirror t, hline52])
  have hinv_zero : ∀ g : ℝ → ℂ, ContDiff ℝ 2 g → HasCompactSupport g →
      (1 / (2 * π) : ℂ) * ∫ t : ℝ, Zeta23.WeilEF.Hfn g ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) = g 0 :=
    fun g hg2 hgc => by
      have h := Zeta23.WeilEF.tilted_inversion hg2 hgc 2 0
      simp only [mul_zero, Real.exp_zero, Complex.ofReal_one, mul_one, Complex.ofReal_zero,
        Complex.exp_zero] at h
      have h1 : (∫ t : ℝ, Zeta23.WeilEF.Hfn g ((5 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
          ∫ t : ℝ, Zeta23.paperFT (Zeta23.WeilEF.tilt g 2) t :=
        integral_congr_ae (Filter.Eventually.of_forall fun t => hline52 g t)
      rw [h1]; exact h
  have hI1 := hinv_zero k_test hk2 hkc
  have hI2 : (1 / (2 * π) : ℂ) * ∫ t : ℝ, Zeta23.WeilEF.Hfn k_test ((-3 / 2 : ℂ) - (t : ℂ) * Complex.I) =
      k_test 0 := by
    simpa [hmirror, neg_zero] using hinv_zero (fun u => k_test (-u)) hkneg2 hknegc
  unfold archTermGamma1
  rw [← mul_sub, ← integral_sub hint_q hint_Q]
  have hsub_pt : ∀ t : ℝ,
      (Zeta23.WeilEF.Hfn k_test ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) +
        Zeta23.WeilEF.Hfn k_test ((-3 / 2 : ℂ) - (t : ℂ) * Complex.I)) *
        logDeriv (gl2GammaFactor q k) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) -
      (Zeta23.WeilEF.Hfn k_test ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) +
        Zeta23.WeilEF.Hfn k_test ((-3 / 2 : ℂ) - (t : ℂ) * Complex.I)) *
        logDeriv (gl2GammaFactor Q k) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) =
      (((Real.log ((q : ℝ) / (Q : ℝ)) / 2 : ℝ) : ℂ)) *
        (Zeta23.WeilEF.Hfn k_test ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) +
          Zeta23.WeilEF.Hfn k_test ((-3 / 2 : ℂ) - (t : ℂ) * Complex.I)) := fun t => by
    rw [← mul_sub, hdiff_G t, mul_comm]
  rw [integral_congr_ae (Filter.Eventually.of_forall hsub_pt), Zeta23.EF.cintegral_const_mul,
    integral_add hint_H1 hint_H2]
  have hcalc : (1 / (2 * (π : ℂ))) * ((((Real.log ((q : ℝ) / (Q : ℝ)) / 2 : ℝ) : ℂ)) *
      ((∫ t : ℝ, Zeta23.WeilEF.Hfn k_test ((5 / 2 : ℂ) + (t : ℂ) * Complex.I)) +
       (∫ t : ℝ, Zeta23.WeilEF.Hfn k_test ((-3 / 2 : ℂ) - (t : ℂ) * Complex.I)))) =
      (((Real.log ((q : ℝ) / (Q : ℝ)) / 2 : ℝ) : ℂ)) *
        (((1 / (2 * (π : ℂ))) * ∫ t : ℝ, Zeta23.WeilEF.Hfn k_test ((5 / 2 : ℂ) + (t : ℂ) * Complex.I)) +
         ((1 / (2 * (π : ℂ))) * ∫ t : ℝ, Zeta23.WeilEF.Hfn k_test ((-3 / 2 : ℂ) - (t : ℂ) * Complex.I))) := by
    ring
  rw [hcalc, hI1, hI2]
  push_cast; ring

/-! ## 4. Concrete Non-Vacuity Witness -/

/-- Witness: `archTermGamma1_sub_eq` (with genuine nonzero `log 5` level shift!) and
`norm_logDeriv_gl2LFunctionGamma1_le_five_halves` instantiate unconditionally (zero Deligne)
on `q = 5, Q = 1, k = 3` and `Δ ∈ S₁₂(Γ₁(1), 1)`. -/
example (k_test : ℝ → ℂ) (hk2 : ContDiff ℝ 2 k_test) (hkc : HasCompactSupport k_test) :
    (archTermGamma1 5 3 k_test - archTermGamma1 1 3 k_test =
      ((Real.log (5 : ℝ) : ℝ) : ℂ) * k_test 0) ∧
    (∃ C_L : ℝ, 0 ≤ C_L ∧ ∀ t : ℝ,
      ‖logDeriv (gl2LFunctionGamma1 1 (by decide : (0 : ℤ) < 12) discriminantNebentypus.1)
        ((5 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_L) := by
  have h1 := archTermGamma1_sub_eq (q := 5) (Q := 1) (k := 3) (by decide) hk2 hkc
  exact ⟨by simpa using h1,
    norm_logDeriv_gl2LFunctionGamma1_le_five_halves (q := 1) (k := 12) (f := discriminantNebentypus)
      (by decide) isNebentypusHeckeNewform_discriminantGamma1.toIsNebentypusHeckeEigenform⟩

end Foundations.LibGL2Gamma1.ExplicitFormula
