/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Foundations.LibGL2Gamma1.ExplicitFormula.ContourSetup

set_option autoImplicit false

namespace Foundations.LibGL2Gamma1.ExplicitFormula

open Complex MeasureTheory Filter Set Finset CongruenceSubgroup Topology
open FormalMath.ModularForms Foundations.LibGL2
open scoped Real BigOperators ArithmeticFunction

/-! ## 1. Prime-Side Tilted Fourier Inversion (`c = 5/2`, tilt `2`) -/

/-- **Zero-Deligne Prime-Side Tilted Fourier Inversion (`c = 5/2`, tilt `2`):** -/
theorem gamma1_prime_side_line {q : ℕ} [NeZero q] {k : ℤ} (hk : 2 ≤ k)
    {χ : DirichletCharacter ℂ q} {f : nebentypusSubmodule q k χ}
    (hf : IsNebentypusHeckeEigenform q k χ f)
    {k_test : ℝ → ℂ} (hk2 : ContDiff ℝ 2 k_test) (hkc : HasCompactSupport k_test) :
    (1 / (2 * π) : ℂ) * ∫ t : ℝ,
        Zeta23.WeilEF.Hfn k_test ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) *
          (-logDeriv (gl2LFunctionGamma1 q (by omega) f.1) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
      ∑' n : ℕ, (gl2VonMangoldtChi q χ f.1 n / (Real.sqrt n : ℂ)) * k_test (Real.log n) := by
  have hpt : ∀ t : ℝ,
      Zeta23.WeilEF.Hfn k_test ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) *
        (-logDeriv (gl2LFunctionGamma1 q (by omega) f.1) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
      ∑' n : ℕ, Zeta23.paperFT (Zeta23.WeilEF.tilt k_test 2) t *
        LSeries.term (gl2VonMangoldtChi q χ f.1) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) n := fun t => by
    have h1 := neg_logDeriv_gl2LFunctionGamma1_eq_LSeries (by omega) hf
      (s := (5 / 2 : ℂ) + (t : ℂ) * Complex.I) (by simp; norm_num)
    have hH : Zeta23.WeilEF.Hfn k_test ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) =
        Zeta23.paperFT (Zeta23.WeilEF.tilt k_test 2) t := by
      have h := Zeta23.WeilEF.Hfn_line k_test (5 / 2) t
      rw [show (5 / 2 : ℝ) - 1 / 2 = (2 : ℝ) by norm_num] at h
      simpa [show ((5 / 2 : ℝ) : ℂ) = (5 / 2 : ℂ) by push_cast; rfl] using h
    rw [hH, h1, LSeries, ← tsum_mul_left]
  have hkb2 := Zeta23.WeilEF.tilt_contDiff hk2 2
  have hkbc := Zeta23.WeilEF.tilt_hasCompactSupport hkc 2
  have hpfi : Integrable (fun t : ℝ => Zeta23.paperFT (Zeta23.WeilEF.tilt k_test 2) t) :=
    Zeta23.EF.integrable_paperFT_ofReal (Zeta23.EF.integrable_fourier_of_contDiff_two hkb2 hkbc)
  have hswap : ∫ t : ℝ, (∑' n : ℕ, Zeta23.paperFT (Zeta23.WeilEF.tilt k_test 2) t *
        LSeries.term (gl2VonMangoldtChi q χ f.1) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) n) =
      ∑' n : ℕ, ∫ t : ℝ, Zeta23.paperFT (Zeta23.WeilEF.tilt k_test 2) t *
        LSeries.term (gl2VonMangoldtChi q χ f.1) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) n := by
    refine MeasureTheory.integral_tsum (fun n => ?_) ?_
    · have hcont_n : Continuous (fun t : ℝ =>
          LSeries.term (gl2VonMangoldtChi q χ f.1) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) n) := by
        rcases eq_or_ne n 0 with rfl | hn
        · simpa [LSeries.term] using continuous_const
        · simp only [LSeries.term_of_ne_zero hn]
          exact continuous_const.div ((by fun_prop : Continuous fun t : ℝ => (5 / 2 : ℂ) + (t : ℂ) * Complex.I).const_cpow
            (Or.inl (Nat.cast_ne_zero.mpr hn))) fun t => cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hn))
      exact hpfi.aestronglyMeasurable.mul hcont_n.aestronglyMeasurable
    · have hvm := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (2 : ℂ)) (by simp)
      have hbd_n : ∀ n : ℕ, ∫⁻ t : ℝ, ‖Zeta23.paperFT (Zeta23.WeilEF.tilt k_test 2) t *
          LSeries.term (gl2VonMangoldtChi q χ f.1) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) n‖ₑ ≤
          ENNReal.ofReal (2 * ‖LSeries.term (fun m => (Λ m : ℂ)) (2 : ℂ) n‖) *
            ∫⁻ t : ℝ, ‖Zeta23.paperFT (Zeta23.WeilEF.tilt k_test 2) t‖ₑ := fun n => by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun t => ?_
        rw [eNorm_mul, ← ofReal_norm, ← ofReal_norm, mul_comm]
        refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le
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
            ≤ (2 * Real.sqrt (n : ℝ) * Λ n) * (n : ℝ) ^ (2 : ℝ) :=
              mul_le_mul_of_nonneg_right hbd (by positivity)
          _ = 2 * Λ n * (Real.sqrt (n : ℝ) * (n : ℝ) ^ (2 : ℝ)) := by ring
      refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hbd_n) ?_)
      rw [ENNReal.tsum_mul_right]
      refine ENNReal.mul_lt_top ?_ hpfi.hasFiniteIntegral
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hvm.norm.mul_left 2)]
      exact ENNReal.ofReal_lt_top
  rw [show (∫ t : ℝ, Zeta23.WeilEF.Hfn k_test ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) *
      (-logDeriv (gl2LFunctionGamma1 q (by omega) f.1) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I))) =
      ∫ t : ℝ, ∑' n : ℕ, Zeta23.paperFT (Zeta23.WeilEF.tilt k_test 2) t *
        LSeries.term (gl2VonMangoldtChi q χ f.1) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) n from
      integral_congr_ae (Filter.Eventually.of_forall hpt), hswap, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hterm : ∀ t : ℝ, LSeries.term (gl2VonMangoldtChi q χ f.1) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) n =
      gl2VonMangoldtChi q χ f.1 n * (((n : ℝ) ^ (-(5 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * t * Real.log n) := fun t => by
    rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg,
      show -((5 / 2 : ℂ) + (t : ℂ) * Complex.I) = (-(5 / 2 : ℂ)) + (-(Complex.I * t)) by ring,
      Complex.cpow_add _ _ hnC]
    have h1 : (n : ℂ) ^ (-(5 / 2 : ℂ)) = (((n : ℝ) ^ (-(5 / 2 : ℝ)) : ℝ) : ℂ) := by
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl,
        show (-(5 / 2 : ℂ)) = ((-(5 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow hnpos.le]
    have h2 : (n : ℂ) ^ (-(Complex.I * t)) = Complex.exp (-Complex.I * t * Real.log n) := by
      rw [Complex.cpow_def_of_ne_zero hnC]; congr 1
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_log hnpos.le]; ring
    rw [h1, h2]; ring
  simp_rw [hterm]
  have hre : (fun t : ℝ => Zeta23.paperFT (Zeta23.WeilEF.tilt k_test 2) t *
      (gl2VonMangoldtChi q χ f.1 n * (((n : ℝ) ^ (-(5 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * t * Real.log n))) =
      fun t : ℝ => (gl2VonMangoldtChi q χ f.1 n * (((n : ℝ) ^ (-(5 / 2 : ℝ)) : ℝ) : ℂ)) *
        (Zeta23.paperFT (Zeta23.WeilEF.tilt k_test 2) t * Complex.exp (-Complex.I * t * Real.log n)) := by
    ext t; ring
  rw [hre, Zeta23.EF.cintegral_const_mul]
  have hinv := Zeta23.WeilEF.tilted_inversion hk2 hkc 2 (Real.log n)
  have hreassoc : (1 / (2 * (π : ℂ))) * ((gl2VonMangoldtChi q χ f.1 n * (((n : ℝ) ^ (-(5 / 2 : ℝ)) : ℝ) : ℂ)) *
      ∫ t : ℝ, Zeta23.paperFT (Zeta23.WeilEF.tilt k_test 2) t * Complex.exp (-Complex.I * t * Real.log n)) =
      (gl2VonMangoldtChi q χ f.1 n * (((n : ℝ) ^ (-(5 / 2 : ℝ)) : ℝ) : ℂ)) *
        ((1 / (2 * (π : ℂ))) * ∫ t : ℝ, Zeta23.paperFT (Zeta23.WeilEF.tilt k_test 2) t *
          Complex.exp (-Complex.I * t * Real.log n)) := by ring
  rw [hreassoc, hinv]
  have hexp : Real.exp (2 * Real.log n) = (n : ℝ) ^ (2 : ℝ) := by
    rw [Real.rpow_def_of_pos hnpos]; ring_nf
  have hpow : (n : ℝ) ^ (-(5 / 2 : ℝ)) * (n : ℝ) ^ (2 : ℝ) = (Real.sqrt (n : ℝ))⁻¹ := by
    rw [← Real.rpow_add hnpos, show -(5 / 2 : ℝ) + 2 = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg hnpos.le, Real.sqrt_eq_rpow]
  rw [hexp]
  calc gl2VonMangoldtChi q χ f.1 n * (((n : ℝ) ^ (-(5 / 2 : ℝ)) : ℝ) : ℂ) *
        (k_test (Real.log n) * (((n : ℝ) ^ (2 : ℝ) : ℝ) : ℂ))
      = gl2VonMangoldtChi q χ f.1 n * ((((n : ℝ) ^ (-(5 / 2 : ℝ)) * (n : ℝ) ^ (2 : ℝ) : ℝ) : ℂ)) *
          k_test (Real.log n) := by push_cast; ring
    _ = (gl2VonMangoldtChi q χ f.1 n / (Real.sqrt n : ℂ)) * k_test (Real.log n) := by
        rw [hpow, Complex.ofReal_inv, div_eq_mul_inv]

/-! ## 2. Full-Line Zero-Deligne Nebentypus `GL₂` Weil Explicit Formula -/

/-- **Zero-Deligne Nebentypus `GL₂` Full-Line Weil Explicit Formula (`nebentypus_weil_explicit_formula`):**
For every `q ≥ 1`, `k ≥ 2`, Dirichlet character `χ mod q`, Hecke newform `f ∈ nebentypusSubmodule q k χ`,
and compactly supported `C²` test function `k_test : ℝ → ℂ` (with **ZERO Deligne**):
```
∑' ρ, m_ρ Hfn(k_test)(ρ) = archTermGamma1 q k k_test
  - ∑' n, (Λ_{f,χ}(n) / √n) k_test(log n)
  - ∑' n, (Λ_{f̄,χ⁻¹}(n) / √n) k_test(-log n).
``` -/
theorem nebentypus_weil_explicit_formula {q : ℕ} [NeZero q] {k : ℤ} (hk : 2 ≤ k)
    {χ : DirichletCharacter ℂ q} {f : nebentypusSubmodule q k χ}
    (hf : IsNebentypusHeckeNewform q k χ f)
    {k_test : ℝ → ℂ} (hk2 : ContDiff ℝ 2 k_test) (hkc : HasCompactSupport k_test) :
    ∑' ρ : Gamma1ZeroCarrier q (by omega) f.1,
        (analyticOrderNatAt (completedLStdGamma1 q (by omega) f.1) ρ.1 : ℂ) * Zeta23.WeilEF.Hfn k_test ρ.1 =
      archTermGamma1 q k k_test -
      (∑' n : ℕ, (gl2VonMangoldtChi q χ f.1 n / (Real.sqrt n : ℂ)) * k_test (Real.log n)) -
      (∑' n : ℕ, (gl2VonMangoldtChi q χ⁻¹ (conjNebentypus f).1 n / (Real.sqrt n : ℂ)) * k_test (-Real.log n)) := by
  classical
  have hk0 : 0 < k := by omega
  obtain ⟨w_f, hw_ne, hw_eig⟩ := hf.fricke_dual
  have hf_eig := hf.toIsNebentypusHeckeEigenform
  have hfc_eig := hf_eig.conj
  obtain ⟨Cg, hCg, hgh⟩ := gamma1_good_heights hk hf
  have hR_ex : ∀ j : ℕ, ∃ R : ℝ, ((j + 10 : ℕ) : ℝ) ≤ R ∧ R ≤ ((j + 10 : ℕ) : ℝ) + 1 ∧
      ∀ s : ℂ, (s.im = R ∨ s.im = -R) → -3 / 2 ≤ s.re → s.re ≤ 5 / 2 →
        completedLStdGamma1 q hk0 f.1 s ≠ 0 ∧
          ‖logDeriv (completedLStdGamma1 q hk0 f.1) s‖ ≤ Cg * (Real.log (((j + 10 : ℕ) : ℝ) + 3)) ^ 2 :=
    fun j => hgh (j + 10) (by omega)
  choose R hR1 hR2 hRbd using hR_ex
  set F_int : ℂ → ℂ := fun s => Zeta23.WeilEF.Hfn k_test s * logDeriv (completedLStdGamma1 q hk0 f.1) s
  have hrect : ∀ j : ℕ, ∃ Z : Finset ℂ,
      ((Z : Set ℂ) = {ρ : ℂ | completedLStdGamma1 q hk0 f.1 ρ = 0 ∧ -R j < ρ.im ∧ ρ.im < R j}) ∧
      RectangleIntegral' F_int ((-3 / 2 : ℝ) - R j * I) ((5 / 2 : ℝ) + R j * I) =
        ∑ ρ ∈ Z, (analyticOrderNatAt (completedLStdGamma1 q hk0 f.1) ρ : ℂ) * Zeta23.WeilEF.Hfn k_test ρ := fun j =>
    gamma1_rectangle_identity hk hf hk2 hkc (by have := hR1 j; push_cast at this; linarith)
      (fun s him h1 h2 => (hRbd j s him h1 h2).1)
  choose Z hZ hE using hrect
  have hkneg2 : ContDiff ℝ 2 (fun u : ℝ => k_test (-u)) := hk2.comp contDiff_neg
  have hknegc : HasCompactSupport (fun u : ℝ => k_test (-u)) := hkc.comp_homeomorph (Homeomorph.neg ℝ)
  have hmirror : ∀ t : ℝ, Zeta23.WeilEF.Hfn k_test ((-3 / 2 : ℂ) - (t : ℂ) * Complex.I) =
      Zeta23.WeilEF.Hfn (fun u => k_test (-u)) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) := fun t => by
    have hm := Zeta23.WeilEF.Hfn_mirror k_test (5 / 2) t
    have h1 : (1 : ℂ) - ((5 / 2 : ℝ) : ℂ) - (t : ℂ) * Complex.I = (-3 / 2 : ℂ) - (t : ℂ) * Complex.I := by
      push_cast; ring
    have h2 : ((5 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I = (5 / 2 : ℂ) + (t : ℂ) * Complex.I := by push_cast; rfl
    rwa [h1, h2] at hm
  set gG : ℝ → ℂ := fun t =>
    (Zeta23.WeilEF.Hfn k_test ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) +
      Zeta23.WeilEF.Hfn k_test ((-3 / 2 : ℂ) - (t : ℂ) * Complex.I)) *
    logDeriv (gl2GammaFactor q k) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I)
  set gL1 : ℝ → ℂ := fun t =>
    Zeta23.WeilEF.Hfn k_test ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) *
      logDeriv (gl2LFunctionGamma1 q hk0 f.1) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I)
  set gL2 : ℝ → ℂ := fun t =>
    Zeta23.WeilEF.Hfn k_test ((-3 / 2 : ℂ) - (t : ℂ) * Complex.I) *
      logDeriv (gl2LFunctionGamma1 q hk0 (conjNebentypus f).1) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I)
  have hint_G : Integrable gG := integrable_Hfn_mul_logDeriv_gl2GammaFactor_wide (q := q) hk hk2 hkc
  have hint_L1 : Integrable gL1 := integrable_Hfn_mul_logDeriv_gl2LFunctionGamma1 hk hf_eig hk2 hkc
  have hint_L2 : Integrable gL2 :=
    (integrable_Hfn_mul_logDeriv_gl2LFunctionGamma1 hk hfc_eig hkneg2 hknegc).congr
      (Filter.Eventually.of_forall fun t => by simp only [gL2, hmirror t])
  set Fline : ℝ → ℂ := fun t =>
    Zeta23.WeilEF.Hfn k_test ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) *
      logDeriv (completedLStdGamma1 q hk0 f.1) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) +
    Zeta23.WeilEF.Hfn k_test ((-3 / 2 : ℂ) - (t : ℂ) * Complex.I) *
      logDeriv (completedLStdGamma1 q hk0 (conjNebentypus f).1) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I)
  have hF_eq : ∀ t : ℝ, Fline t = (gG t + gL1 t) + gL2 t := fun t => by
    simp only [Fline, gG, gL1, gL2, logDeriv_completedLStdGamma1_split_five_halves hk hf_eig t,
      logDeriv_completedLStdGamma1_split_five_halves hk hfc_eig t]
    ring
  have hint_F : Integrable Fline :=
    ((hint_G.add hint_L1).add hint_L2).congr (Filter.Eventually.of_forall fun t => (hF_eq t).symm)
  obtain ⟨C_H, hC_H, hH_bd⟩ := norm_Hfn_le_wide hk2 hkc
  have hH_vanish : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      Tendsto (fun j : ℕ => HIntegral F_int (-3 / 2) (5 / 2) (sgn * R j)) atTop (nhds 0) := by
    intro sgn hsgn
    have hlog_t : Tendsto (fun j : ℕ => (Real.log ((j : ℝ) + 13)) ^ 2 / ((j : ℝ) + 10) ^ 2) atTop (nhds 0) := by
      have hdom : Tendsto (fun j : ℕ => (32 : ℝ) / ((j : ℝ) + 10)) atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := (32 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      refine squeeze_zero (fun _ => by positivity) (fun j => ?_) hdom
      have hlog := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ (j : ℝ) + 13) (by norm_num : (0 : ℝ) < 1 / 2)
      have hsq : (Real.log ((j : ℝ) + 13)) ^ 2 ≤ 4 * ((j : ℝ) + 13) := by
        have h1 : Real.log ((j : ℝ) + 13) ≤ 2 * ((j : ℝ) + 13) ^ (1 / 2 : ℝ) := by linarith
        calc (Real.log ((j : ℝ) + 13)) ^ 2 ≤ (2 * ((j : ℝ) + 13) ^ (1 / 2 : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (Real.log_nonneg (by linarith)) h1 2
          _ = 4 * (((j : ℝ) + 13) ^ (1 / 2 : ℝ)) ^ 2 := by ring
          _ = 4 * ((j : ℝ) + 13) := by
              rw [← Real.rpow_natCast (((j : ℝ) + 13) ^ _), ← Real.rpow_mul (by positivity)]; norm_num
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    refine squeeze_zero_norm (fun j => ?_) (by simpa using hlog_t.const_mul (4 * (C_H * Cg)))
    unfold HIntegral
    have hbd_seg : ∀ σ ∈ Set.uIoc (-3 / 2 : ℝ) (5 / 2),
        ‖F_int ((σ : ℂ) + ((sgn * R j : ℝ) : ℂ) * Complex.I)‖ ≤
          (C_H * Cg) * ((Real.log ((j : ℝ) + 13)) ^ 2 / ((j : ℝ) + 10) ^ 2) := fun σ hσ => by
      rw [Set.uIoc_of_le (by norm_num : (-3 / 2 : ℝ) ≤ 5 / 2)] at hσ
      have hRj10 : (j : ℝ) + 10 ≤ R j := by have := hR1 j; push_cast at this; linarith
      have hH1 : ‖Zeta23.WeilEF.Hfn k_test ((σ : ℂ) + ((sgn * R j : ℝ) : ℂ) * Complex.I)‖ ≤
          C_H / ((j : ℝ) + 10) ^ 2 :=
        (hH_bd σ (sgn * R j) hσ.1.le hσ.2).trans (div_le_div_of_nonneg_left hC_H (by positivity)
          (by rcases hsgn with rfl | rfl <;> nlinarith))
      have hG1 : ‖logDeriv (completedLStdGamma1 q hk0 f.1) ((σ : ℂ) + ((sgn * R j : ℝ) : ℂ) * Complex.I)‖ ≤
          Cg * (Real.log ((j : ℝ) + 13)) ^ 2 := by
        have him : ((σ : ℂ) + ((sgn * R j : ℝ) : ℂ) * Complex.I).im = R j ∨
            ((σ : ℂ) + ((sgn * R j : ℝ) : ℂ) * Complex.I).im = -R j := by
          rcases hsgn with rfl | rfl <;> simp
        have h := (hRbd j _ him (by simp; linarith [hσ.1]) (by simp; linarith [hσ.2])).2
        rwa [show ((j + 10 : ℕ) : ℝ) + 3 = (j : ℝ) + 13 by push_cast; ring] at h
      rw [show F_int _ = _ from rfl, norm_mul]
      calc _ ≤ (C_H / ((j : ℝ) + 10) ^ 2) * (Cg * (Real.log ((j : ℝ) + 13)) ^ 2) :=
            mul_le_mul hH1 hG1 (norm_nonneg _) (by positivity)
        _ = (C_H * Cg) * ((Real.log ((j : ℝ) + 13)) ^ 2 / ((j : ℝ) + 10) ^ 2) := by ring
    calc ‖∫ σ in (-3 / 2 : ℝ)..(5 / 2), F_int ((σ : ℂ) + ((sgn * R j : ℝ) : ℂ) * Complex.I)‖
        ≤ ((C_H * Cg) * ((Real.log ((j : ℝ) + 13)) ^ 2 / ((j : ℝ) + 10) ^ 2)) * |(5 / 2 : ℝ) - (-3 / 2 : ℝ)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hbd_seg
      _ = 4 * (C_H * Cg) * ((Real.log ((j : ℝ) + 13)) ^ 2 / ((j : ℝ) + 10) ^ 2) := by norm_num; ring
  have hV_lim : Tendsto (fun j : ℕ => ∫ t in (-R j)..R j, Fline t) atTop (nhds (∫ t : ℝ, Fline t)) := by
    have hR_top : Tendsto R atTop atTop := tendsto_atTop_mono (fun j => by
      have := hR1 j; push_cast at this; linarith) tendsto_natCast_atTop_atTop
    exact MeasureTheory.intervalIntegral_tendsto_integral hint_F (tendsto_neg_atBot_iff.mpr hR_top) hR_top
  have hZ_lim : Tendsto (fun j : ℕ => ∑ ρ ∈ Z j, (analyticOrderNatAt (completedLStdGamma1 q hk0 f.1) ρ : ℂ) *
      Zeta23.WeilEF.Hfn k_test ρ) atTop
      (nhds (∑' ρ : Gamma1ZeroCarrier q hk0 f.1,
        (analyticOrderNatAt (completedLStdGamma1 q hk0 f.1) ρ.1 : ℂ) * Zeta23.WeilEF.Hfn k_test ρ.1)) := by
    have hsum := gamma1_zero_sum_summable hk hf hk2 hkc
    set s : ℕ → Finset (Gamma1ZeroCarrier q hk0 f.1) := fun j =>
      (Z j).subtype (fun ρ => completedLStdGamma1 q hk0 f.1 ρ = 0)
    have hmemZ : ∀ j ρ, ρ ∈ Z j ↔ completedLStdGamma1 q hk0 f.1 ρ = 0 ∧ -R j < ρ.im ∧ ρ.im < R j := fun j ρ => by
      rw [← Finset.mem_coe, hZ j]; rfl
    have hsum_eq : ∀ j, ∑ x ∈ s j, (analyticOrderNatAt (completedLStdGamma1 q hk0 f.1) x.1 : ℂ) *
        Zeta23.WeilEF.Hfn k_test x.1 =
        ∑ ρ ∈ Z j, (analyticOrderNatAt (completedLStdGamma1 q hk0 f.1) ρ : ℂ) * Zeta23.WeilEF.Hfn k_test ρ := fun j => by
      have h1 := Finset.sum_subtype_eq_sum_filter (s := Z j) (p := fun ρ => completedLStdGamma1 q hk0 f.1 ρ = 0)
        (fun ρ : ℂ => (analyticOrderNatAt (completedLStdGamma1 q hk0 f.1) ρ : ℂ) * Zeta23.WeilEF.Hfn k_test ρ)
      have h2 : (Z j).filter (fun ρ => completedLStdGamma1 q hk0 f.1 ρ = 0) = Z j :=
        Finset.filter_true_of_mem fun ρ hρ => ((hmemZ j ρ).mp hρ).1
      rw [h2] at h1; exact h1
    have hmono : Monotone s := fun i j hij x hx => by
      rw [Finset.mem_subtype, hmemZ] at hx ⊢
      have hRij : R i ≤ R j := by
        rcases hij.eq_or_lt with rfl | hlt
        · exact le_rfl
        · have : ((i + 10 : ℕ) : ℝ) + 1 ≤ ((j + 10 : ℕ) : ℝ) := by exact_mod_cast (show i + 11 ≤ j + 10 by omega)
          linarith [hR2 i, hR1 j]
      exact ⟨hx.1, by linarith [hx.2.1], by linarith [hx.2.2]⟩
    have hexh : ∀ b : Finset (Gamma1ZeroCarrier q hk0 f.1), ∃ j, b ≤ s j := fun b => by
      set M : ℝ := ∑ x ∈ b, |x.1.im|
      obtain ⟨j, hj⟩ := exists_nat_gt M
      refine ⟨j, fun x hx => ?_⟩
      rw [Finset.mem_subtype, hmemZ]
      have hle : |x.1.im| ≤ M :=
        Finset.single_le_sum (f := fun y : Gamma1ZeroCarrier q hk0 f.1 => |y.1.im|) (fun _ _ => abs_nonneg _) hx
      have hRj : (j : ℝ) < R j := by have := hR1 j; push_cast at this; linarith
      exact ⟨x.2, by linarith [(abs_le.mp hle).1], by linarith [(abs_le.mp hle).2]⟩
    exact (hsum.hasSum.comp (tendsto_atTop_atTop_of_monotone hmono hexh)).congr hsum_eq
  have hdec : ∀ j : ℕ, RectangleIntegral' F_int ((-3 / 2 : ℝ) - R j * I) ((5 / 2 : ℝ) + R j * I) =
      (1 / (2 * π * Complex.I) : ℂ) * (HIntegral F_int (-3 / 2) (5 / 2) (-R j) - HIntegral F_int (-3 / 2) (5 / 2) (R j)) +
      (1 / (2 * π) : ℂ) * ∫ t in (-R j)..R j, Fline t := fun j => by
    have h1_cont : Continuous (fun t : ℝ => Zeta23.WeilEF.Hfn k_test ((5 / 2 : ℂ) + (t : ℂ) * Complex.I)) :=
      (Zeta23.WeilEF.continuous_Hfn_line hk2 hkc (5 / 2)).congr fun t => by congr 1; push_cast; ring
    have h2_cont : Continuous (fun t : ℝ => Zeta23.WeilEF.Hfn k_test ((-3 / 2 : ℂ) - (t : ℂ) * Complex.I)) :=
      (Zeta23.WeilEF.continuous_Hfn_reflect hk2 hkc (5 / 2)).congr fun t => by congr 1; push_cast; ring
    have hv : VIntegral F_int (5 / 2) (-R j) (R j) - VIntegral F_int (-3 / 2) (-R j) (R j) =
        Complex.I * ∫ t in (-R j)..R j, Fline t := by
      unfold VIntegral
      have hneg : ∫ t in (-R j)..R j, F_int (((-3 / 2 : ℝ) : ℂ) + t * Complex.I) =
          -(∫ t in (-R j)..R j, Zeta23.WeilEF.Hfn k_test ((-3 / 2 : ℂ) - t * Complex.I) *
            logDeriv (completedLStdGamma1 q hk0 (conjNebentypus f).1) ((5 / 2 : ℂ) + t * Complex.I)) := by
        have hcomp := intervalIntegral.integral_comp_neg (a := -R j) (b := R j)
          (f := fun t : ℝ => F_int (((-3 / 2 : ℝ) : ℂ) + t * Complex.I))
        rw [neg_neg] at hcomp; rw [← hcomp, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun t _ => ?_
        have harg : (((-3 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) = 1 - ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
          push_cast; ring
        have harg2 : (((-3 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) = (-3 / 2 : ℂ) - (t : ℂ) * Complex.I := by
          push_cast; ring
        simp only [F_int]
        rw [harg, logDeriv_completedLStdGamma1_one_sub_conj hk0 hw_ne hw_eig, ← harg, harg2]
        change _ = -(Zeta23.WeilEF.Hfn k_test ((-3 / 2 : ℂ) - (t : ℂ) * Complex.I) *
          logDeriv (completedLStdGamma1 q hk0 (conjCuspFormGamma1 f.1)) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I))
        ring
      have hc1 : Continuous (fun t : ℝ => Zeta23.WeilEF.Hfn k_test ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) *
          logDeriv (completedLStdGamma1 q hk0 f.1) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I)) :=
        h1_cont.mul (continuous_logDeriv_completedLStdGamma1_five_halves hk hf_eig)
      have hc2 : Continuous (fun t : ℝ => Zeta23.WeilEF.Hfn k_test ((-3 / 2 : ℂ) - (t : ℂ) * Complex.I) *
          logDeriv (completedLStdGamma1 q hk0 (conjNebentypus f).1) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I)) :=
        h2_cont.mul (continuous_logDeriv_completedLStdGamma1_five_halves hk hfc_eig)
      rw [hneg, smul_eq_mul, smul_eq_mul, ← mul_sub, sub_neg_eq_add]; congr 1
      rw [show (∫ t in (-R j)..R j, F_int (((5 / 2 : ℝ) : ℂ) + t * Complex.I)) =
        ∫ t in (-R j)..R j, Zeta23.WeilEF.Hfn k_test ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) *
          logDeriv (completedLStdGamma1 q hk0 f.1) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) from
        intervalIntegral.integral_congr fun t _ => by simp [F_int]]
      rw [← intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    have hc := Zeta23.WeilEF.corner_re_im (5 / 2) (R j)
    rw [show (1 - (5 / 2 : ℝ)) = (-3 / 2 : ℝ) by norm_num] at hc
    rw [RectangleIntegral', RectangleIntegral, smul_eq_mul, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2,
      show ∀ A B V₁ V₂ : ℂ, A - B + V₁ - V₂ = (A - B) + (V₁ - V₂) from fun _ _ _ _ => by ring,
      hv, mul_add, Zeta23.WeilEF.inv_two_pi_I_mul_I]
  have hfull : (1 / (2 * π) : ℂ) * ∫ t : ℝ, Fline t =
      ∑' ρ : Gamma1ZeroCarrier q hk0 f.1,
        (analyticOrderNatAt (completedLStdGamma1 q hk0 f.1) ρ.1 : ℂ) * Zeta23.WeilEF.Hfn k_test ρ.1 := by
    have htop := hH_vanish 1 (Or.inl rfl)
    have hbot := hH_vanish (-1) (Or.inr rfl)
    simp only [one_mul, neg_one_mul] at htop hbot
    have hL : Tendsto (fun j : ℕ => RectangleIntegral' F_int ((-3 / 2 : ℝ) - R j * I) ((5 / 2 : ℝ) + R j * I))
        atTop (nhds ((1 / (2 * π) : ℂ) * ∫ t : ℝ, Fline t)) := by
      have h := ((hbot.sub htop).const_mul (1 / (2 * π * Complex.I) : ℂ)).add (hV_lim.const_mul (1 / (2 * π) : ℂ))
      simp only [sub_zero, mul_zero, zero_add] at h
      exact h.congr fun j => (hdec j).symm
    exact tendsto_nhds_unique (hL.congr hE) hZ_lim
  have hsplit_int : ∫ t : ℝ, Fline t = (∫ t : ℝ, gG t) + (∫ t : ℝ, gL1 t) + (∫ t : ℝ, gL2 t) := by
    have hadd1 : Integrable (fun t : ℝ => gG t + gL1 t) := hint_G.add hint_L1
    calc ∫ t : ℝ, Fline t = ∫ t : ℝ, ((gG t + gL1 t) + gL2 t) :=
          integral_congr_ae (Filter.Eventually.of_forall hF_eq)
      _ = (∫ t : ℝ, (gG t + gL1 t)) + ∫ t : ℝ, gL2 t := integral_add hadd1 hint_L2
      _ = (∫ t : ℝ, gG t) + (∫ t : ℝ, gL1 t) + ∫ t : ℝ, gL2 t := by rw [integral_add hint_G hint_L1]
  have hp1 : (1 / (2 * π) : ℂ) * ∫ t : ℝ, gL1 t =
      -∑' n : ℕ, (gl2VonMangoldtChi q χ f.1 n / (Real.sqrt n : ℂ)) * k_test (Real.log n) := by
    have h := gamma1_prime_side_line hk hf_eig hk2 hkc
    have h2 : (∫ t : ℝ, Zeta23.WeilEF.Hfn k_test ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) *
        (-logDeriv (gl2LFunctionGamma1 q hk0 f.1) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I))) = -(∫ t : ℝ, gL1 t) := by
      rw [← integral_neg]; refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp only [gL1]; ring
    rw [h2] at h; linear_combination -h
  have hp2 : (1 / (2 * π) : ℂ) * ∫ t : ℝ, gL2 t =
      -∑' n : ℕ, (gl2VonMangoldtChi q χ⁻¹ (conjNebentypus f).1 n / (Real.sqrt n : ℂ)) * k_test (-Real.log n) := by
    have h := gamma1_prime_side_line hk hfc_eig hkneg2 hknegc
    have h2 : (∫ t : ℝ, Zeta23.WeilEF.Hfn (fun u => k_test (-u)) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) *
        (-logDeriv (gl2LFunctionGamma1 q hk0 (conjNebentypus f).1) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I))) =
        -(∫ t : ℝ, gL2 t) := by
      rw [← integral_neg]; refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp only [gL2]; rw [hmirror t]; ring
    rw [h2] at h; linear_combination -h
  rw [← hfull, hsplit_int, mul_add, mul_add, hp1, hp2]
  unfold archTermGamma1; ring

/-! ## 3. Concrete Non-Vacuity Witness (`discriminantNebentypus`, Zero Deligne) -/

/-- Witness: `nebentypus_weil_explicit_formula` instantiates unconditionally (zero Deligne!)
on Ramanujan's `Δ ∈ nebentypusSubmodule 1 12 1` for arbitrary `k_test ∈ C_c²(ℝ)` (non-trivial identity). -/
example (k_test : ℝ → ℂ) (hk2 : ContDiff ℝ 2 k_test) (hkc : HasCompactSupport k_test) :
    ∑' ρ : Gamma1ZeroCarrier 1 (by decide : (0 : ℤ) < 12) discriminantNebentypus.1,
        (analyticOrderNatAt (completedLStdGamma1 1 (by decide) discriminantNebentypus.1) ρ.1 : ℂ) *
          Zeta23.WeilEF.Hfn k_test ρ.1 =
      archTermGamma1 1 12 k_test -
      (∑' n : ℕ, (gl2VonMangoldtChi 1 1 discriminantNebentypus.1 n / (Real.sqrt n : ℂ)) * k_test (Real.log n)) -
      (∑' n : ℕ, (gl2VonMangoldtChi 1 (1 : DirichletCharacter ℂ 1)⁻¹ (conjNebentypus discriminantNebentypus).1 n /
        (Real.sqrt n : ℂ)) * k_test (-Real.log n)) :=
  nebentypus_weil_explicit_formula (q := 1) (k := 12) (f := discriminantNebentypus)
    (by decide) isNebentypusHeckeNewform_discriminantGamma1 hk2 hkc

end Foundations.LibGL2Gamma1.ExplicitFormula
