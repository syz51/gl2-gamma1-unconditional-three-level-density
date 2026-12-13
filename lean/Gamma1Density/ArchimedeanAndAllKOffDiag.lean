/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Foundations.LibGL2Gamma1.ExplicitFormula.Main
import Gamma1Density.ChiAndMassBounds
import FormalMath.Zeta23.WeilEF.VerticalLine

/-!
# `Gamma1Density` — Unified All-`k ≥ 2` Off-Diagonal Engine & Archimedean Contour Shift to `Re s = 1/2`

100% pure-Mathlib (`Bucket B = 0`, zero Deligne, zero external-hypothesis hypotheses) core analytic tools for
`Gamma1Density` Track 1 :

1. **Unified All-`k ≥ 2` Dyadic Off-Diagonal Engine (`gamma1_dyadic_offdiag_bound_all_k`,
   `gamma1_dyadic_offdiag_bound_one_all_k`):**
   Unifies `k = 2` (`Weight2Petersson`) and `k ≥ 3` (`Gamma1FamilyOffDiag`) under one signature.
2. **Rescaled 1-Level Kernel (`scaledKernel`) & Archimedean Contour Shift (`archTermGamma1_one_eq_half_line`,
   `norm_archTermGamma1_one_scaled_le`):**
   Shifts `archTermGamma1 1 k k_test` from `Re s = 5/2` to `Re s = 1/2` via
   `Zeta23.WeilEF.vertical_line_shift` and proves `‖archTermGamma1 1 k (scaledKernel Q ψ)‖ ≤ C / log Q`.
-/

set_option autoImplicit false

namespace Gamma1Density

open Complex Real Finset Filter Topology MeasureTheory CongruenceSubgroup
open FormalMath.ModularForms Foundations.LibGL2
open Foundations.LibGL2Gamma1
open Foundations.LibGL2Gamma1.ExplicitFormula
open Foundations.LibGL2.Weight2Petersson
open scoped Real BigOperators Classical ComplexConjugate

noncomputable section

/-! ## 1. Unified All-`k ≥ 2` Dyadic Off-Diagonal Engine -/

/-- **Unified All-`k ≥ 2` General `(m_pet, m_chi)` Dyadic Off-Diagonal Bound (ZERO external-hypothesis):**
Seamlessly unifies `k = 2` (`Weight2Petersson`) and `k ≥ 3` (`Gamma1FamilyOffDiag`). -/
theorem gamma1_dyadic_offdiag_bound_all_k {k m_pet Q P : ℕ} (hk : 2 ≤ k) (hm_pet : 1 ≤ m_pet)
    (hQ : 1 ≤ Q) (hP : 1 ≤ P) {S : Finset ℕ} (hS : S ⊆ Finset.Ico P (2 * P))
    (hS_ne : ∀ p ∈ S, m_pet ≠ p) {Qset : Finset ℕ} (hQsub : Qset ⊆ Finset.Ico Q (2 * Q))
    {C_W C_α : ℝ} (hCW : 0 ≤ C_W) (hCα : 0 ≤ C_α) (m_chi : ℕ) (W α : ℕ → ℂ)
    (hW_bd : ∀ q ∈ Qset, ‖W q‖ ≤ C_W / (Q : ℝ) ^ 2)
    (hα_bd : ∀ p ∈ S, ‖α p‖ ≤ C_α / Real.sqrt (P : ℝ))
    (B : Gamma1CuspBasis k Qset) :
    ‖gamma1FamilySum B W m_chi (fun q _ χ i =>
        conj (normHeckeCoeffGamma1 (B.b q χ i).1 m_pet) *
          ∑ p ∈ S, α p * normHeckeCoeffGamma1 (B.b q χ i).1 p)‖ ≤
      gamma1OffDiagConst k * C_W * C_α *
        (((4 * Nat.clog 2 ((2 * Q) ^ 4 * m_pet ^ 2 * P + 1) + 81 : ℕ) : ℝ)) *
        Real.sqrt ((m_pet * P : ℕ) : ℝ) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) := by
  by_cases hk2 : k = 2
  · subst hk2
    exact gamma1_weight2_dyadic_prime_offdiag_bound_unconditional hm_pet hQ hP hS hS_ne hQsub hCW hCα
      m_chi W α hW_bd hα_bd B
  · have hk3 : 3 ≤ k := by omega
    have h3 := gamma1_dyadic_prime_offdiag_bound hk3 hm_pet hQ hP hS hS_ne hQsub hCW hCα
      m_chi W α hW_bd hα_bd B
    have hle_arg : m_pet * P ≤ (2 * Q) ^ 4 * m_pet ^ 2 * P + 1 := by
      have h1 : 1 ≤ (2 * Q) ^ 4 := Nat.one_le_pow 4 (2 * Q) (by omega)
      have h2 : m_pet ≤ m_pet ^ 2 := by nlinarith
      have h3' : m_pet * P ≤ (2 * Q) ^ 4 * (m_pet ^ 2 * P) :=
        (Nat.mul_le_mul_right P h2).trans (Nat.le_mul_of_pos_left _ (by omega))
      linarith [show (2 * Q) ^ 4 * (m_pet ^ 2 * P) = (2 * Q) ^ 4 * m_pet ^ 2 * P by ring]
    have hclog : (Nat.clog 2 (m_pet * P) : ℝ) + 1 ≤
        (((4 * Nat.clog 2 ((2 * Q) ^ 4 * m_pet ^ 2 * P + 1) + 81 : ℕ) : ℝ)) := by
      have hc := Nat.clog_mono_right 2 hle_arg
      exact_mod_cast (by omega : Nat.clog 2 (m_pet * P) + 1 ≤
        4 * Nat.clog 2 ((2 * Q) ^ 4 * m_pet ^ 2 * P + 1) + 81)
    have hC_pos := gamma1OffDiagConst_pos k
    exact h3.trans (by gcongr)

/-- Specialization of `gamma1_dyadic_offdiag_bound_all_k` at `m_pet = 1` (ALL `k ≥ 2`). -/
theorem gamma1_dyadic_offdiag_bound_one_all_k {k Q P : ℕ} (hk : 2 ≤ k) (hQ : 1 ≤ Q) (hP : 1 ≤ P)
    {S : Finset ℕ} (hS : S ⊆ Finset.Ico P (2 * P)) (hS2 : ∀ p ∈ S, 2 ≤ p)
    {Qset : Finset ℕ} (hQsub : Qset ⊆ Finset.Ico Q (2 * Q))
    {C_W C_α : ℝ} (hCW : 0 ≤ C_W) (hCα : 0 ≤ C_α) (m_chi : ℕ) (W α : ℕ → ℂ)
    (hW_bd : ∀ q ∈ Qset, ‖W q‖ ≤ C_W / (Q : ℝ) ^ 2)
    (hα_bd : ∀ p ∈ S, ‖α p‖ ≤ C_α / Real.sqrt (P : ℝ))
    (B : Gamma1CuspBasis k Qset) :
    ‖gamma1FamilySum B W m_chi (fun q _ χ i => ∑ p ∈ S, α p * normHeckeCoeffGamma1 (B.b q χ i).1 p)‖ ≤
      gamma1OffDiagConst k * C_W * C_α *
        (((4 * Nat.clog 2 ((2 * Q) ^ 4 * P + 1) + 81 : ℕ) : ℝ)) *
        Real.sqrt (P : ℝ) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have h := gamma1_dyadic_offdiag_bound_all_k hk (m_pet := 1) le_rfl hQ hP hS
    (fun p hp => by have := hS2 p hp; omega) hQsub hCW hCα m_chi W α hW_bd hα_bd B
  have hcongr : gamma1FamilySum B W m_chi (fun q _ χ i =>
        conj (normHeckeCoeffGamma1 (B.b q χ i).1 1) * ∑ p ∈ S, α p * normHeckeCoeffGamma1 (B.b q χ i).1 p) =
      gamma1FamilySum B W m_chi (fun q _ χ i => ∑ p ∈ S, α p * normHeckeCoeffGamma1 (B.b q χ i).1 p) :=
    gamma1FamilySum_congr B W m_chi fun q hq _ χ hχ i => by
      simp [normHeckeCoeffGamma1, B.h1 q hq χ hχ i]
  simpa only [hcongr, one_pow, mul_one, one_mul] using h

/-! ## 2. Rescaled Test Function `scaledKernel` & Archimedean Contour Shift to `Re s = 1/2` -/

/-- Rescaled 1-level density kernel `k_Q(u) := (log Q)⁻¹ · ψ(u / log Q)` (for `Q ≥ 2`).
Under `Zeta23.WeilEF.Hfn`, `Hfn (scaledKernel Q ψ) (1/2 + i γ) = paperFT ψ (γ · log Q)`. -/
def scaledKernel (Q : ℕ) (ψ : ℝ → ℂ) (u : ℝ) : ℂ :=
  ((Real.log (Q : ℝ) : ℝ) : ℂ)⁻¹ * ψ (u / Real.log (Q : ℝ))

lemma contDiff_scaledKernel (Q : ℕ) {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 2 ψ) :
    ContDiff ℝ 2 (scaledKernel Q ψ) :=
  contDiff_const.mul (hψ.comp (contDiff_id.div_const (Real.log (Q : ℝ))))

lemma hasCompactSupport_scaledKernel {Q : ℕ} (hQ : 2 ≤ Q) {ψ : ℝ → ℂ} (hψc : HasCompactSupport ψ) :
    HasCompactSupport (scaledKernel Q ψ) := by
  have hlog : 0 < Real.log (Q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Q))
  have hcomp : HasCompactSupport (fun u : ℝ => ψ (u / Real.log (Q : ℝ))) := by
    have h := hψc.comp_homeomorph (Homeomorph.mulRight₀ (Real.log (Q : ℝ))⁻¹ (inv_ne_zero hlog.ne'))
    have heq : (ψ ∘ Homeomorph.mulRight₀ (Real.log (Q : ℝ))⁻¹ (inv_ne_zero hlog.ne')) =
        fun u : ℝ => ψ (u / Real.log (Q : ℝ)) := by ext u; simp [div_eq_mul_inv]
    rwa [heq] at h
  exact hcomp.mul_left

lemma scaledKernel_even (Q : ℕ) {ψ : ℝ → ℂ} (heven : ∀ u, ψ (-u) = ψ u) (u : ℝ) :
    scaledKernel Q ψ (-u) = scaledKernel Q ψ u := by
  simp [scaledKernel, neg_div, heven]

lemma scaledKernel_real (Q : ℕ) {ψ : ℝ → ℂ} (hreal : ∀ u, conj (ψ u) = ψ u) (u : ℝ) :
    conj (scaledKernel Q ψ u) = scaledKernel Q ψ u := by
  simp only [scaledKernel, map_mul, map_inv₀, Complex.conj_ofReal, hreal]

lemma scaledKernel_support {Q : ℕ} (hQ : 2 ≤ Q) {ψ : ℝ → ℂ} {σ : ℝ}
    (hsupp : ∀ v : ℝ, σ < |v| → ψ v = 0) {u : ℝ} (hu : σ * Real.log (Q : ℝ) < |u|) :
    scaledKernel Q ψ u = 0 := by
  have hlog : 0 < Real.log (Q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Q))
  have hgt : σ < |u / Real.log (Q : ℝ)| := by
    rw [abs_div, abs_of_pos hlog, lt_div_iff₀ hlog]; exact hu
  simp [scaledKernel, hsupp _ hgt]

lemma norm_scaledKernel_le {Q : ℕ} (hQ : 2 ≤ Q) {ψ : ℝ → ℂ} {M : ℝ}
    (hM : ∀ v : ℝ, ‖ψ v‖ ≤ M) (u : ℝ) :
    ‖scaledKernel Q ψ u‖ ≤ M / Real.log (Q : ℝ) := by
  have hlog : 0 < Real.log (Q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Q))
  rw [scaledKernel, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hlog.le,
    div_eq_inv_mul (a := M)]
  exact mul_le_mul_of_nonneg_left (hM _) (inv_nonneg.mpr hlog.le)

lemma paperFT_scaledKernel {Q : ℕ} (hQ : 2 ≤ Q) (ψ : ℝ → ℂ) (t : ℝ) :
    Zeta23.paperFT (scaledKernel Q ψ) (t : ℂ) = Zeta23.paperFT ψ ((t * Real.log (Q : ℝ) : ℝ) : ℂ) := by
  have hlog : 0 < Real.log (Q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Q))
  unfold Zeta23.paperFT scaledKernel
  have hsub := Measure.integral_comp_div
    (fun v : ℝ => ψ v * Complex.exp (Complex.I * ((t * Real.log (Q : ℝ) : ℝ) : ℂ) * (v : ℂ))) (Real.log (Q : ℝ))
  simp only [abs_of_pos hlog] at hsub
  have hrew : (fun u : ℝ => ((Real.log (Q : ℝ) : ℝ) : ℂ)⁻¹ * ψ (u / Real.log (Q : ℝ)) *
      Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))) =
      fun u : ℝ => ((Real.log (Q : ℝ) : ℝ) : ℂ)⁻¹ *
        (ψ (u / Real.log (Q : ℝ)) * Complex.exp (Complex.I * ((t * Real.log (Q : ℝ) : ℝ) : ℂ) * ((u / Real.log (Q : ℝ) : ℝ) : ℂ))) := by
    ext u; rw [mul_assoc]; congr 2; congr 1
    simp only [Complex.ofReal_mul, Complex.ofReal_div]
    field_simp [Complex.ofReal_ne_zero.mpr hlog.ne']
    rw [mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hlog.ne')]
  rw [hrew, integral_const_mul, hsub]
  simp only [Complex.real_smul, ← mul_assoc]
  rw [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hlog.ne'), one_mul]

private lemma analyticOnNhd_logDeriv_gl2GammaFactor {k : ℤ} (hk : 2 ≤ k) :
    AnalyticOnNhd ℂ (logDeriv (gl2GammaFactor 1 k)) {s : ℂ | (0 : ℝ) < s.re} := by
  have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hopen : IsOpen {z : ℂ | (0 : ℝ) < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hG_eq : Set.EqOn (logDeriv (gl2GammaFactor 1 k))
      (fun s => Complex.log (((Real.sqrt 1 / (2 * π) : ℝ) : ℂ)) +
        Complex.digamma (s + ((k : ℂ) - 1) / 2)) {s : ℂ | (0 : ℝ) < s.re} := fun s hs =>
    logDeriv_gl2GammaFactor_eq (q := 1) fun m hm => by
      have := congrArg Complex.re hm; simp at this; change (0 : ℝ) < s.re at hs
      linarith [Nat.cast_nonneg (α := ℝ) m]
  have hgam_an : AnalyticOnNhd ℂ Complex.Gamma {z : ℂ | (0 : ℝ) < z.re} :=
    DifferentiableOn.analyticOnNhd (fun z hz => (Complex.differentiableAt_Gamma z fun m hm => by
      have := congrArg Complex.re hm; simp at this; change (0 : ℝ) < z.re at hz
      linarith [Nat.cast_nonneg (α := ℝ) m]).differentiableWithinAt) hopen
  have hdig_an : AnalyticOnNhd ℂ Complex.digamma {z : ℂ | (0 : ℝ) < z.re} :=
    hgam_an.deriv.div hgam_an fun z hz => Complex.Gamma_ne_zero fun m hm => by
      have := congrArg Complex.re hm; simp at this; change (0 : ℝ) < z.re at hz
      linarith [Nat.cast_nonneg (α := ℝ) m]
  intro s hs
  have han_rhs : AnalyticAt ℂ (fun s => Complex.log (((Real.sqrt 1 / (2 * π) : ℝ) : ℂ)) +
      Complex.digamma (s + ((k : ℂ) - 1) / 2)) s :=
    analyticAt_const.add ((hdig_an _ (by
      change (0 : ℝ) < (s + ((k : ℂ) - 1) / 2).re; simp; change (0 : ℝ) < s.re at hs; linarith)).comp
      (analyticAt_id.add analyticAt_const))
  exact han_rhs.congr (Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨{z : ℂ | (0 : ℝ) < z.re}, hopen.mem_nhds hs, fun z hz => (hG_eq hz).symm⟩)

/-- **Exact Archimedean Contour Shift from `Re s = 5/2` to `Re s = 1/2` (`ALL k ≥ 2`):**
For every even `k_test ∈ C_c²(ℝ)` and `k ≥ 2`, `archTermGamma1 1 k k_test` shifts cleanly from
`Re s = 5/2` to the critical line `Re s = 1/2` (no poles of `gl2GammaFactor 1 k` in `Re s > 0`). -/
theorem archTermGamma1_one_eq_half_line {k : ℤ} (hk : 2 ≤ k)
    {k_test : ℝ → ℂ} (hk2 : ContDiff ℝ 2 k_test) (hkc : HasCompactSupport k_test)
    (heven : ∀ u : ℝ, k_test (-u) = k_test u) :
    archTermGamma1 1 k k_test =
      (1 / π : ℂ) * ∫ t : ℝ,
        Zeta23.paperFT k_test (t : ℂ) * logDeriv (gl2GammaFactor 1 k) ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
  have hmirror : ∀ t : ℝ, Zeta23.WeilEF.Hfn k_test ((-3 / 2 : ℂ) - (t : ℂ) * Complex.I) =
      Zeta23.WeilEF.Hfn k_test ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) := fun t => by
    have hm := Zeta23.WeilEF.Hfn_mirror k_test (5 / 2) t
    have hfun : (fun u : ℝ => k_test (-u)) = k_test := funext heven
    rw [hfun] at hm
    have h1 : (1 : ℂ) - ((5 / 2 : ℝ) : ℂ) - (t : ℂ) * Complex.I = (-3 / 2 : ℂ) - (t : ℂ) * Complex.I := by push_cast; ring
    have h2 : ((5 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I = (5 / 2 : ℂ) + (t : ℂ) * Complex.I := by push_cast; rfl
    rwa [h1, h2] at hm
  have harch_rw : archTermGamma1 1 k k_test =
      (1 / π : ℂ) * ∫ t : ℝ,
        Zeta23.WeilEF.Hfn k_test ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) *
          logDeriv (gl2GammaFactor 1 k) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
    unfold archTermGamma1
    have hint_pt : (fun t : ℝ =>
        (Zeta23.WeilEF.Hfn k_test ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) +
          Zeta23.WeilEF.Hfn k_test ((-3 / 2 : ℂ) - (t : ℂ) * Complex.I)) *
        logDeriv (gl2GammaFactor 1 k) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
        fun t : ℝ => (2 : ℂ) * (Zeta23.WeilEF.Hfn k_test ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) *
          logDeriv (gl2GammaFactor 1 k) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I)) := by
      ext t; rw [hmirror t]; ring
    rw [hint_pt, integral_const_mul, ← mul_assoc]
    congr 1; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_pos.ne']
  rw [harch_rw]
  refine congrArg ((1 / (π : ℂ)) * ·) ?_
  let F : ℂ → ℂ := fun s => Zeta23.WeilEF.Hfn k_test s * logDeriv (gl2GammaFactor 1 k) s
  have hG_an := analyticOnNhd_logDeriv_gl2GammaFactor hk
  have hF_diff : ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 5 / 2 → DifferentiableAt ℂ F s := fun s hs1 _ =>
    (((Zeta23.WeilEF.differentiable_paperFT hk2.continuous hkc).comp
      ((differentiable_id.sub_const _).div_const _)).differentiableAt).mul
      (hG_an s (by change (0 : ℝ) < s.re; linarith)).differentiableAt
  obtain ⟨C_H, hC_H, hH_bd⟩ := norm_Hfn_le_wide hk2 hkc
  obtain ⟨C_Γ, hC_Γ, hΓ_bd⟩ := norm_logDeriv_gl2GammaFactor_le_wide (q := 1) hk
  have hcomp_rect : IsCompact (Set.Icc (1 / 2 : ℝ) (5 / 2) ×ℂ Set.Icc (-1 : ℝ) 1) :=
    isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨M₁, hM₁⟩ := hcomp_rect.exists_bound_of_continuousOn
    (hG_an.continuousOn.mono fun z hz => by change (0 : ℝ) < z.re; linarith [hz.1.1])
  set M_G : ℝ := max (max M₁ C_Γ) 1
  have hMG_pos : 0 < M_G := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let φ : ℝ → ℝ := fun t => (C_H * M_G * 10) * (1 + t ^ 2) ^ (-(3 / 4 : ℝ))
  have hφ_int : Integrable φ := by
    have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 3 / 2) (by norm_num)
    exact (h.congr (Filter.Eventually.of_forall fun t => by
      dsimp only; rw [Real.norm_eq_abs, sq_abs]; congr 1; norm_num)).const_mul _
  have hφ_bd : ∀ σ t : ℝ, (1 / 2 : ℝ) ≤ σ → σ ≤ 5 / 2 → ‖F ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ φ t := fun σ t h1 h2 => by
    have hH := hH_bd σ t (by linarith) h2
    have hG : ‖logDeriv (gl2GammaFactor 1 k) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M_G * Real.log (|t| + 3) := by
      by_cases ht : 1 ≤ |t|
      · have hbd := hΓ_bd ((σ : ℂ) + (t : ℂ) * Complex.I) (by simp; linarith) (by simp; linarith) (by simpa using ht)
        simp only [Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im, Complex.I_im,
          mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at hbd
        exact hbd.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
          (Real.log_nonneg (by linarith [abs_nonneg t])))
      · push Not at ht
        have hmem : ((σ : ℂ) + (t : ℂ) * Complex.I) ∈ Set.Icc (1 / 2 : ℝ) (5 / 2) ×ℂ Set.Icc (-1 : ℝ) 1 := by
          simp only [Complex.mem_reProdIm, Set.mem_Icc, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
            Complex.add_im, Complex.mul_im, zero_add]
          exact ⟨⟨h1, h2⟩, abs_le.mp ht.le⟩
        have hlog1 : 1 ≤ Real.log (|t| + 3) := by
          rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9, abs_nonneg t])
        exact (hM₁ _ hmem).trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_mul_of_one_le_right hMG_pos.le hlog1))
    have hlog_le : Real.log (|t| + 3) ≤ 10 * (1 + t ^ 2) ^ (1 / 4 : ℝ) := by
      have h1' := Zeta23.WeilEF.log_two_add_le (abs_nonneg t)
      have h2' : Real.log (|t| + 3) ≤ 2 * Real.log (2 + |t|) := by
        calc Real.log (|t| + 3) ≤ Real.log ((2 + |t|) ^ 2) := Real.log_le_log (by positivity) (by nlinarith [abs_nonneg t])
          _ = 2 * Real.log (2 + |t|) := by rw [Real.log_pow]; push_cast; rfl
      rw [sq_abs] at h1'; linarith
    rw [norm_mul]
    calc ‖Zeta23.WeilEF.Hfn k_test ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * ‖logDeriv (gl2GammaFactor 1 k) _‖
        ≤ (C_H / (1 + t ^ 2)) * (M_G * (10 * (1 + t ^ 2) ^ (1 / 4 : ℝ))) :=
          mul_le_mul hH (hG.trans (mul_le_mul_of_nonneg_left hlog_le hMG_pos.le)) (norm_nonneg _) (by positivity)
      _ = (C_H * M_G * 10) * ((1 + t ^ 2) ^ (1 / 4 : ℝ) / (1 + t ^ 2)) := by ring
      _ = φ t := by
          dsimp only [φ]; congr 1
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add (by positivity)]; congr 1; norm_num
  have hφ_top : Tendsto φ atTop (nhds 0) := by
    have h1 : Tendsto (fun t : ℝ => (1 + t ^ 2) ^ (-(3 / 4 : ℝ))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
        (tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop (by norm_num)))
    simpa [φ] using h1.const_mul (C_H * M_G * 10)
  have hφ_bot : Tendsto φ atBot (nhds 0) := by
    have hev : (fun t : ℝ => φ (-t)) = φ := by ext t; simp [φ]
    rw [← hev]
    exact hφ_top.comp tendsto_neg_atBot_atTop
  have hshift := Zeta23.WeilEF.vertical_line_shift (f := F) (a := 1 / 2) (b := 5 / 2) (by norm_num)
    hF_diff hφ_int hφ_bd hφ_top hφ_bot
  have hH_half : ∀ t : ℝ, Zeta23.WeilEF.Hfn k_test ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) =
      Zeta23.paperFT k_test (t : ℂ) := fun t => by
    have h1 : ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) = (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by push_cast; rfl
    rw [h1, Zeta23.WeilEF.Hfn_apply]; simp
  simpa only [F, hH_half, show ((5 / 2 : ℝ) : ℂ) = (5 / 2 : ℂ) by push_cast; rfl,
    show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by push_cast; rfl] using hshift

/-- **Uniform `O_{k, ψ}(1 / log Q)` Decay of `archTermGamma1 1 k (scaledKernel Q ψ)` (`ALL k ≥ 2`):** -/
theorem norm_archTermGamma1_one_scaled_le {k : ℤ} (hk : 2 ≤ k)
    {ψ : ℝ → ℂ} (hψ2 : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ)
    (heven : ∀ u : ℝ, ψ (-u) = ψ u) :
    ∃ C_arch : ℝ, 0 ≤ C_arch ∧ ∀ Q : ℕ, 3 ≤ Q →
      ‖archTermGamma1 1 k (scaledKernel Q ψ)‖ ≤ C_arch / Real.log (Q : ℝ) := by
  obtain ⟨C_H, hC_H, hH_bd⟩ := norm_Hfn_le_wide hψ2 hψc
  obtain ⟨C_Γ, hC_Γ, hΓ_bd⟩ := norm_logDeriv_gl2GammaFactor_le_wide (q := 1) hk
  have hcont_G : Continuous (fun t : ℝ => logDeriv (gl2GammaFactor 1 k) ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) :=
    (analyticOnNhd_logDeriv_gl2GammaFactor hk).continuousOn.comp_continuous (by fun_prop) fun t => by
      change (0 : ℝ) < ((1 / 2 : ℂ) + (t : ℂ) * Complex.I).re; simp
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont_G.continuousOn (s := Set.Icc (-1 : ℝ) 1))
  set M_G : ℝ := max (max M₁ C_Γ) 1
  have hMG_pos : 0 < M_G := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hG_all : ∀ t : ℝ, ‖logDeriv (gl2GammaFactor 1 k) ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      M_G * Real.log (|t| + 3) := fun t => by
    by_cases ht : 1 ≤ |t|
    · have hbd := hΓ_bd ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) (by simp; norm_num) (by simp; norm_num) (by simpa using ht)
      simp only [Complex.add_im, Complex.div_ofNat_im, Complex.one_im, zero_div, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero,
        add_zero, zero_add] at hbd
      exact hbd.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
        (Real.log_nonneg (by linarith [abs_nonneg t])))
    · push Not at ht
      have hlog1 : 1 ≤ Real.log (|t| + 3) := by
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9, abs_nonneg t])
      exact (hM₁ t (abs_le.mp ht.le)).trans
        (((le_max_left _ _).trans (le_max_left _ _)).trans (le_mul_of_one_le_right hMG_pos.le hlog1))
  have hdom_int : Integrable (fun x : ℝ => (1 + x ^ 2) ^ (-(3 / 4 : ℝ))) := by
    have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 3 / 2) (by norm_num)
    exact h.congr (Filter.Eventually.of_forall fun t => by
      dsimp only; rw [Real.norm_eq_abs, sq_abs]; congr 1; norm_num)
  set I₀ : ℝ := ∫ x : ℝ, (1 + x ^ 2) ^ (-(3 / 4 : ℝ))
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun _ => by positivity
  refine ⟨(1 / π) * (C_H * M_G * 10 * I₀), by positivity, fun Q hQ => ?_⟩
  have hlog1 : 1 ≤ Real.log (Q : ℝ) := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by
      have : (3 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
      linarith [Real.exp_one_lt_d9])
  have hlog_pos : 0 < Real.log (Q : ℝ) := by linarith
  rw [archTermGamma1_one_eq_half_line hk (contDiff_scaledKernel Q hψ2)
    (hasCompactSupport_scaledKernel (by omega) hψc) (scaledKernel_even Q heven)]
  have hchg : ∫ t : ℝ, Zeta23.paperFT (scaledKernel Q ψ) (t : ℂ) *
        logDeriv (gl2GammaFactor 1 k) ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) =
      ((Real.log (Q : ℝ) : ℝ) : ℂ)⁻¹ * ∫ x : ℝ, Zeta23.paperFT ψ (x : ℂ) *
        logDeriv (gl2GammaFactor 1 k) ((1 / 2 : ℂ) + ((x / Real.log (Q : ℝ) : ℝ) : ℂ) * Complex.I) := by
    have h1 := Measure.integral_comp_mul_right
      (fun x : ℝ => Zeta23.paperFT ψ (x : ℂ) *
        logDeriv (gl2GammaFactor 1 k) ((1 / 2 : ℂ) + ((x / Real.log (Q : ℝ) : ℝ) : ℂ) * Complex.I))
      (Real.log (Q : ℝ))
    simp only [abs_of_pos (inv_pos.mpr hlog_pos), Complex.real_smul, Complex.ofReal_inv] at h1
    rw [← h1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [paperFT_scaledKernel (by omega : 2 ≤ Q) ψ t, mul_div_cancel_right₀ t hlog_pos.ne']
  rw [hchg, norm_mul, norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    norm_inv, Complex.norm_real, Real.norm_of_nonneg hlog_pos.le]
  have hint_bd : ‖∫ x : ℝ, Zeta23.paperFT ψ (x : ℂ) *
      logDeriv (gl2GammaFactor 1 k) ((1 / 2 : ℂ) + ((x / Real.log (Q : ℝ) : ℝ) : ℂ) * Complex.I)‖ ≤
      C_H * M_G * 10 * I₀ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hpt : ∀ x : ℝ, ‖Zeta23.paperFT ψ (x : ℂ) *
        logDeriv (gl2GammaFactor 1 k) ((1 / 2 : ℂ) + ((x / Real.log (Q : ℝ) : ℝ) : ℂ) * Complex.I)‖ ≤
        (C_H * M_G * 10) * (1 + x ^ 2) ^ (-(3 / 4 : ℝ)) := fun x => by
      have hH : ‖Zeta23.paperFT ψ (x : ℂ)‖ ≤ C_H / (1 + x ^ 2) := by
        have h := hH_bd (1 / 2) x (by norm_num) (by norm_num)
        rw [Zeta23.WeilEF.Hfn_apply] at h
        simpa using h
      have hdiv_le : |x / Real.log (Q : ℝ)| ≤ |x| := by
        rw [abs_div, abs_of_pos hlog_pos]; exact div_le_self (abs_nonneg x) hlog1
      have hG : ‖logDeriv (gl2GammaFactor 1 k) ((1 / 2 : ℂ) + ((x / Real.log (Q : ℝ) : ℝ) : ℂ) * Complex.I)‖ ≤
          M_G * (10 * (1 + x ^ 2) ^ (1 / 4 : ℝ)) := by
        have h1 := hG_all (x / Real.log (Q : ℝ))
        have h2 : Real.log (|x / Real.log (Q : ℝ)| + 3) ≤ Real.log (|x| + 3) :=
          Real.log_le_log (by positivity) (by linarith)
        have h3 : Real.log (|x| + 3) ≤ 10 * (1 + x ^ 2) ^ (1 / 4 : ℝ) := by
          have ha := Zeta23.WeilEF.log_two_add_le (abs_nonneg x)
          have hb : Real.log (|x| + 3) ≤ 2 * Real.log (2 + |x|) := by
            calc Real.log (|x| + 3) ≤ Real.log ((2 + |x|) ^ 2) := Real.log_le_log (by positivity) (by nlinarith [abs_nonneg x])
              _ = 2 * Real.log (2 + |x|) := by rw [Real.log_pow]; push_cast; rfl
          rw [sq_abs] at ha; linarith
        exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) hMG_pos.le)
      rw [norm_mul]
      calc _ ≤ (C_H / (1 + x ^ 2)) * (M_G * (10 * (1 + x ^ 2) ^ (1 / 4 : ℝ))) :=
            mul_le_mul hH hG (norm_nonneg _) (by positivity)
        _ = (C_H * M_G * 10) * ((1 + x ^ 2) ^ (1 / 4 : ℝ) / (1 + x ^ 2)) := by ring
        _ = (C_H * M_G * 10) * (1 + x ^ 2) ^ (-(3 / 4 : ℝ)) := by
            congr 1; rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add (by positivity)]; congr 1; norm_num
    have hcont_int : Continuous (fun x : ℝ => ‖Zeta23.paperFT ψ (x : ℂ) *
        logDeriv (gl2GammaFactor 1 k) ((1 / 2 : ℂ) + ((x / Real.log (Q : ℝ) : ℝ) : ℂ) * Complex.I)‖) := by
      have hc1 : Continuous (fun x : ℝ => Zeta23.paperFT ψ (x : ℂ)) :=
        (Zeta23.WeilEF.differentiable_paperFT hψ2.continuous hψc).continuous.comp Complex.continuous_ofReal
      have hc2 : Continuous (fun x : ℝ => logDeriv (gl2GammaFactor 1 k)
          ((1 / 2 : ℂ) + ((x / Real.log (Q : ℝ) : ℝ) : ℂ) * Complex.I)) :=
        hcont_G.comp (continuous_id.div_const _)
      exact (hc1.mul hc2).norm
    have hint_lhs : Integrable (fun x : ℝ => ‖Zeta23.paperFT ψ (x : ℂ) *
        logDeriv (gl2GammaFactor 1 k) ((1 / 2 : ℂ) + ((x / Real.log (Q : ℝ) : ℝ) : ℂ) * Complex.I)‖) :=
      (hdom_int.const_mul (C_H * M_G * 10)).mono' hcont_int.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt x)
    calc ∫ x : ℝ, ‖Zeta23.paperFT ψ (x : ℂ) * _‖ ≤ ∫ x : ℝ, (C_H * M_G * 10) * (1 + x ^ 2) ^ (-(3 / 4 : ℝ)) :=
          integral_mono hint_lhs (hdom_int.const_mul _) hpt
      _ = C_H * M_G * 10 * I₀ := integral_const_mul _ _
  calc 1 / π * ((Real.log (Q : ℝ))⁻¹ * ‖∫ x : ℝ, _‖)
      ≤ 1 / π * ((Real.log (Q : ℝ))⁻¹ * (C_H * M_G * 10 * I₀)) := by gcongr
    _ = (1 / π * (C_H * M_G * 10 * I₀)) / Real.log (Q : ℝ) := by ring

/-! ## 3. Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `archTermGamma1 1 2 (scaledKernel Q quinticBump) = O(1 / log Q)`
and unified `k = 2` dyadic off-diagonal bound on `Qset = {5}`! -/
example (B5 : Gamma1CuspBasis 2 {5}) :
    (∃ C_arch : ℝ, 0 ≤ C_arch ∧ ∀ Q : ℕ, 3 ≤ Q →
      ‖archTermGamma1 1 2 (scaledKernel Q quinticBump)‖ ≤ C_arch / Real.log (Q : ℝ)) ∧
    ‖gamma1FamilySum B5 (fun _ => (1 : ℂ)) 1 (fun q _ χ i =>
        ∑ p ∈ ({2, 3} : Finset ℕ), (1 : ℂ) * normHeckeCoeffGamma1 (B5.b q χ i).1 p)‖ ≤
      gamma1OffDiagConst 2 * 25 * 2 *
        (((4 * Nat.clog 2 ((2 * 5) ^ 4 * 2 + 1) + 81 : ℕ) : ℝ)) *
        Real.sqrt (2 : ℝ) * (5 : ℝ) ^ (-(3 / 2 : ℝ)) :=
  ⟨norm_archTermGamma1_one_scaled_le (k := 2) le_rfl contDiff_quinticBump
     hasCompactSupport_quinticBump quinticBump_even,
   gamma1_dyadic_offdiag_bound_one_all_k (k := 2) (Q := 5) (P := 2) le_rfl (by omega) (by omega)
     (S := {2, 3}) (by decide) (by decide) (Qset := {5}) (by decide) (C_W := 25) (C_α := 2)
     (by norm_num) (by norm_num) 1 (fun _ => 1) (fun _ => 1)
     (fun _ _ => by simp; norm_num)
     (fun _ _ => by
       simp only [norm_one, Nat.cast_ofNat]; rw [le_div_iff₀ (by positivity)]
       have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
       linarith) B5⟩

end

end Gamma1Density
