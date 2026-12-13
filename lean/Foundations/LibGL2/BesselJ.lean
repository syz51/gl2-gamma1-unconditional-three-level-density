/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-GL2` :
Integer-order Bessel function `J_ν(z) = Complex.besselJ ν z` (`ν : ℕ`): exact power series
`HasSum`, smoothness, Poisson integral representation & global small-`x` bound
`|J_ν(x)| ≤ (|x|/2)^ν / ν!`, and Bessel ODE + Sonine energy decay
`|J_ν(x)| ≤ C_ν min(x^ν, x^(-1/2))`.
-/
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option autoImplicit false

namespace Foundations.LibGL2

open Complex MeasureTheory Set Filter Topology
open scoped Real BigOperators

/-! ## 1. Power Series Representation & Real Specialization -/

/-- Exact coefficient formula for `regularizedHGFunCoeff 0 {ν + 1} r = 1 / (r! * (r + ν)!)`. -/
lemma regularizedHGFunCoeff_bessel (ν r : ℕ) :
    Complex.regularizedHGFunCoeff 0 {(ν : ℂ) + 1} r =
      1 / ((r.factorial : ℂ) * ((r + ν).factorial : ℂ)) := by
  unfold Complex.regularizedHGFunCoeff
  simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.map_singleton, Multiset.prod_singleton]
  have harg : (ν : ℂ) + 1 + (r : ℂ) = ((r + ν : ℕ) : ℂ) + 1 := by push_cast; ring
  rw [harg, Complex.Gamma_nat_eq_factorial]

/-- Power-series `HasSum` for `Complex.besselJ (ν : ℕ) z`. -/
theorem besselJ_nat_hasSum (ν : ℕ) (z : ℂ) :
    HasSum (fun r : ℕ => (-1 : ℂ) ^ r / ((r.factorial : ℂ) * ((r + ν).factorial : ℂ)) *
      (z / 2) ^ (2 * r + ν)) (Complex.besselJ (ν : ℂ) z) := by
  rw [Complex.besselJ_def]
  dsimp only
  have hsum := Complex.summable_pow_mul_regularizedHGFunCoeff_zero
    (b := {(ν : ℂ) + 1}) (-(z / 2) ^ 2) |>.hasSum
  have hval : (∑' r : ℕ, (-(z / 2) ^ 2) ^ r * Complex.regularizedHGFunCoeff 0 {(ν : ℂ) + 1} r) =
      Complex.regularizedHGFun 0 {(ν : ℂ) + 1} (-(z / 2) ^ 2) := by
    rw [Complex.regularizedHGFun, FormalMultilinearSeries.sum]
    refine tsum_congr fun r => ?_
    simp [Complex.regularizedHGFunSeries, smul_eq_mul]
  rw [hval] at hsum
  have hmul := hsum.mul_left ((z / 2) ^ ν)
  rw [Complex.cpow_natCast]
  refine hmul.congr_fun fun r => ?_
  rw [regularizedHGFunCoeff_bessel, neg_pow ((z / 2) ^ 2), ← pow_mul, pow_add]
  ring

theorem besselJ_nat_eq_tsum (ν : ℕ) (z : ℂ) :
    Complex.besselJ (ν : ℂ) z =
      ∑' r : ℕ, (-1 : ℂ) ^ r / ((r.factorial : ℂ) * ((r + ν).factorial : ℂ)) *
        (z / 2) ^ (2 * r + ν) :=
  (besselJ_nat_hasSum ν z).tsum_eq.symm

/-- `Complex.besselJ ν` is entire for every integer order `ν : ℕ`. -/
@[fun_prop]
theorem differentiable_besselJ_nat (ν : ℕ) : Differentiable ℂ (Complex.besselJ (ν : ℂ)) := by
  have h := Complex.analyticOnNhd_besselJ_int (ν : ℤ)
  intro z
  exact (h z (Set.mem_univ z)).differentiableAt

/-- Real-valued integer-order Bessel function `J_ν(x)` for `x : ℝ`. -/
noncomputable def realBesselJ (ν : ℕ) (x : ℝ) : ℝ :=
  (Complex.besselJ (ν : ℂ) (x : ℂ)).re

/-- Power-series `HasSum` for `realBesselJ ν x`. -/
theorem realBesselJ_hasSum (ν : ℕ) (x : ℝ) :
    HasSum (fun r : ℕ => (-1 : ℝ) ^ r / ((r.factorial : ℝ) * ((r + ν).factorial : ℝ)) *
      (x / 2) ^ (2 * r + ν)) (realBesselJ ν x) := by
  have hc := besselJ_nat_hasSum ν (x : ℂ)
  have hre := Complex.reCLM.hasSum hc
  refine hre.congr_fun fun r => ?_
  have hcast : (-1 : ℂ) ^ r / ((r.factorial : ℂ) * ((r + ν).factorial : ℂ)) * ((x : ℂ) / 2) ^ (2 * r + ν) =
      ((((-1 : ℝ) ^ r / ((r.factorial : ℝ) * ((r + ν).factorial : ℝ)) * (x / 2) ^ (2 * r + ν)) : ℝ) : ℂ) := by
    push_cast; rfl
  simp only [Complex.reCLM_apply, hcast, Complex.ofReal_re]

theorem realBesselJ_eq_tsum (ν : ℕ) (x : ℝ) :
    realBesselJ ν x =
      ∑' r : ℕ, (-1 : ℝ) ^ r / ((r.factorial : ℝ) * ((r + ν).factorial : ℝ)) *
        (x / 2) ^ (2 * r + ν) :=
  (realBesselJ_hasSum ν x).tsum_eq.symm

/-- For real `x`, `Complex.besselJ ν x` is purely real and equals `(realBesselJ ν x : ℂ)`. -/
theorem besselJ_ofReal (ν : ℕ) (x : ℝ) :
    Complex.besselJ (ν : ℂ) (x : ℂ) = (realBesselJ ν x : ℂ) := by
  have h1 := besselJ_nat_hasSum ν (x : ℂ)
  have h2 := Complex.ofRealCLM.hasSum (realBesselJ_hasSum ν x)
  refine h1.unique (h2.congr_fun fun r => ?_)
  simp only [Complex.ofRealCLM_apply]
  push_cast; rfl

/-- `realBesselJ ν` is `C^∞` on `ℝ`. -/
theorem contDiff_realBesselJ (ν : ℕ) : ContDiff ℝ ⊤ (realBesselJ ν) := by
  have hC : ContDiff ℂ ⊤ (Complex.besselJ (ν : ℂ)) :=
    (differentiable_besselJ_nat ν).contDiff
  have hR : ContDiff ℝ ⊤ (fun x : ℝ => Complex.besselJ (ν : ℂ) (x : ℂ)) :=
    (hC.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff
  exact Complex.reCLM.contDiff.comp hR

/-! ## 2. Poisson Integral Representation & Global Small-`x` Bound -/

/-- Double-factorial Gamma identity: `Γ(r + 1/2) / Γ(1/2) = (2r)! / (4^r * r!)`. -/
lemma realGamma_add_half (r : ℕ) :
    Real.Gamma ((r : ℝ) + 1 / 2) =
      (((2 * r).factorial : ℝ) / ((4 : ℝ) ^ r * (r.factorial : ℝ))) * Real.Gamma (1 / 2) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have harg : ((r + 1 : ℕ) : ℝ) + 1 / 2 = ((r : ℝ) + 1 / 2) + 1 := by push_cast; ring
    rw [harg, Real.Gamma_add_one (by positivity), ih]
    have hfac : ((2 * (r + 1)).factorial : ℝ) =
        ((2 * r + 2 : ℝ) * (2 * r + 1 : ℝ)) * ((2 * r).factorial : ℝ) := by
      rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    rw [hfac, pow_succ, Nat.factorial_succ]
    have h4 : (4 : ℝ) ^ r ≠ 0 := by positivity
    have hrf : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hr1 : ((r : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [h4, hrf, hr1]
    ring

/-- Integrability of the Beta kernel `u^(-1/2) (1 - u)^(ν - 1/2)` on `(0, 1)`. -/
private lemma integrableOn_beta_half (ν : ℕ) :
    IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ)) * (1 - u) ^ ((ν : ℝ) - 1 / 2))
      (Ioo (0 : ℝ) 1) volume := by
  have hbc := Complex.betaIntegral_convergent (u := (1 / 2 : ℂ)) (v := (ν : ℂ) + 1 / 2)
    (by norm_num) (by simp; positivity)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hbc
  have hmeas : Measurable (fun u : ℝ => u ^ (-(1 / 2 : ℝ)) * (1 - u) ^ ((ν : ℝ) - 1 / 2)) :=
    (measurable_id.pow_const (-(1 / 2 : ℝ))).mul
      ((measurable_const.sub measurable_id).pow_const ((ν : ℝ) - 1 / 2))
  refine Integrable.mono' hbc.norm hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hu0 : 0 < u := hu.1
  have h1u : 0 < 1 - u := by linarith [hu.2]
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu0.le _) (Real.rpow_nonneg h1u.le _))]
  have h1 : ‖(u : ℂ) ^ ((1 / 2 : ℂ) - 1)‖ = u ^ (-(1 / 2 : ℝ)) := by
    rw [show ((1 / 2 : ℂ) - 1) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow hu0.le, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _)]
  have h2 : ‖((1 - u : ℝ) : ℂ) ^ (((ν : ℂ) + 1 / 2) - 1)‖ = (1 - u) ^ ((ν : ℝ) - 1 / 2) := by
    rw [show (((ν : ℂ) + 1 / 2) - 1) = (((ν : ℝ) - 1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow h1u.le, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg h1u.le _)]
  have hsub : (1 : ℂ) - (u : ℂ) = ((1 - u : ℝ) : ℂ) := by push_cast; rfl
  rw [norm_mul, hsub, h1, h2]

/-- Real Beta integral on `(0, 1)` for `r, ν : ℕ`:
`∫ u in Ioo 0 1, u^(r - 1/2) * (1 - u)^(ν - 1/2) = Γ(r + 1/2) * Γ(ν + 1/2) / (r + ν)!`. -/
lemma integral_Ioo_beta_half (r ν : ℕ) :
    ∫ u in Ioo (0 : ℝ) 1, u ^ ((r : ℝ) - 1 / 2) * (1 - u) ^ ((ν : ℝ) - 1 / 2) =
      Real.Gamma ((r : ℝ) + 1 / 2) * Real.Gamma ((ν : ℝ) + 1 / 2) / ((r + ν).factorial : ℝ) := by
  have hu : 0 < ((r : ℂ) + 1 / 2).re := by simp; positivity
  have hv : 0 < ((ν : ℂ) + 1 / 2).re := by simp; positivity
  have hbeta := Complex.betaIntegral_eq_Gamma_mul_div ((r : ℂ) + 1 / 2) ((ν : ℂ) + 1 / 2) hu hv
  have hIoo_eq : (∫ u in Ioo (0 : ℝ) 1, ((u ^ ((r : ℝ) - 1 / 2) * (1 - u) ^ ((ν : ℝ) - 1 / 2) : ℝ) : ℂ)) =
      Complex.betaIntegral ((r : ℂ) + 1 / 2) ((ν : ℂ) + 1 / 2) := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu' => ?_
    have hu0 : 0 ≤ u := hu'.1.le
    have h1u : 0 ≤ 1 - u := by linarith [hu'.2]
    have hexp1 : ((r : ℂ) + 1 / 2 - 1) = (((r : ℝ) - 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    have hexp2 : ((ν : ℂ) + 1 / 2 - 1) = (((ν : ℝ) - 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    have h1sub : ((1 - u : ℝ) : ℂ) = 1 - (u : ℂ) := by push_cast; rfl
    rw [hexp1, hexp2, Complex.ofReal_mul, Complex.ofReal_cpow hu0, Complex.ofReal_cpow h1u, h1sub]
  have hofReal : (∫ u in Ioo (0 : ℝ) 1, ((u ^ ((r : ℝ) - 1 / 2) * (1 - u) ^ ((ν : ℝ) - 1 / 2) : ℝ) : ℂ)) =
      ((∫ u in Ioo (0 : ℝ) 1, u ^ ((r : ℝ) - 1 / 2) * (1 - u) ^ ((ν : ℝ) - 1 / 2) : ℝ) : ℂ) :=
    integral_ofReal
  have hre := congrArg Complex.re (hofReal.symm.trans (hIoo_eq.trans hbeta))
  rw [Complex.ofReal_re] at hre
  rw [hre]
  have hsum : ((r : ℂ) + 1 / 2) + ((ν : ℂ) + 1 / 2) = ((r + ν : ℕ) : ℂ) + 1 := by push_cast; ring
  rw [hsum, Complex.Gamma_nat_eq_factorial]
  have hG1 : Complex.Gamma ((r : ℂ) + 1 / 2) = (Real.Gamma ((r : ℝ) + 1 / 2) : ℂ) := by
    rw [← Complex.Gamma_ofReal]; congr 1; push_cast; ring
  have hG2 : Complex.Gamma ((ν : ℂ) + 1 / 2) = (Real.Gamma ((ν : ℝ) + 1 / 2) : ℂ) := by
    rw [← Complex.Gamma_ofReal]; congr 1; push_cast; ring
  rw [hG1, hG2, ← Complex.ofReal_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]

/-- **Poisson Integral Representation of `J_ν(x)`** (valid for ALL `ν : ℕ`, `x : ℝ`):
`J_ν(x) = ((x/2)^ν / (Γ(ν + 1/2) Γ(1/2))) ∫₀¹ u^(-1/2) (1 - u)^(ν - 1/2) cos(x √u) du`. -/
theorem realBesselJ_poisson_integral (ν : ℕ) (x : ℝ) :
    realBesselJ ν x =
      ((x / 2) ^ ν / (Real.Gamma ((ν : ℝ) + 1 / 2) * Real.Gamma (1 / 2))) *
        ∫ u in Ioo (0 : ℝ) 1, u ^ (-(1 / 2 : ℝ)) * (1 - u) ^ ((ν : ℝ) - 1 / 2) *
          Real.cos (x * Real.sqrt u) := by
  have hGν : 0 < Real.Gamma ((ν : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hGhalf : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hker_int := integrableOn_beta_half ν
  let fTerm (r : ℕ) (u : ℝ) : ℝ :=
    u ^ (-(1 / 2 : ℝ)) * (1 - u) ^ ((ν : ℝ) - 1 / 2) *
      ((-1 : ℝ) ^ r * (x * Real.sqrt u) ^ (2 * r) / ((2 * r).factorial : ℝ))
  have hf_bd : ∀ (r : ℕ) (u : ℝ), u ∈ Ioo (0 : ℝ) 1 → ‖fTerm r u‖ ≤
      (|x| ^ (2 * r) / ((2 * r).factorial : ℝ)) *
        (u ^ (-(1 / 2 : ℝ)) * (1 - u) ^ ((ν : ℝ) - 1 / 2)) := by
    intro r u hu
    have hu0 : 0 < u := hu.1
    have h1u : 0 < 1 - u := by linarith [hu.2]
    have hsq : Real.sqrt u ≤ 1 := Real.sqrt_le_one.mpr hu.2.le
    simp only [fTerm, norm_mul, norm_div, norm_pow, Real.norm_eq_abs, abs_neg, abs_one, one_pow,
      one_mul, Nat.abs_cast]
    rw [abs_of_nonneg (Real.rpow_nonneg hu0.le _), abs_of_nonneg (Real.rpow_nonneg h1u.le _),
      abs_of_nonneg (Real.sqrt_nonneg u), mul_pow, mul_comm (u ^ _ * _)]
    have hle : |x| ^ (2 * r) * Real.sqrt u ^ (2 * r) ≤ |x| ^ (2 * r) := by
      calc |x| ^ (2 * r) * Real.sqrt u ^ (2 * r)
          ≤ |x| ^ (2 * r) * 1 ^ (2 * r) := by gcongr
        _ = |x| ^ (2 * r) := by simp
    have hnn : 0 ≤ u ^ (-(1 / 2 : ℝ)) * (1 - u) ^ ((ν : ℝ) - 1 / 2) :=
      mul_nonneg (Real.rpow_nonneg hu0.le _) (Real.rpow_nonneg h1u.le _)
    gcongr
  have hf_int : ∀ r : ℕ, IntegrableOn (fTerm r) (Ioo (0 : ℝ) 1) volume := fun r => by
    have hmeas : Measurable (fTerm r) :=
      ((measurable_id.pow_const (-(1 / 2 : ℝ))).mul
        ((measurable_const.sub measurable_id).pow_const ((ν : ℝ) - 1 / 2))).mul
      (((measurable_const.mul ((measurable_const.mul Real.continuous_sqrt.measurable).pow_const (2 * r))).div_const _))
    refine Integrable.mono' (hker_int.const_mul (|x| ^ (2 * r) / ((2 * r).factorial : ℝ)))
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu using hf_bd r u hu
  have hsum_int : Summable fun r : ℕ => ∫ u in Ioo (0 : ℝ) 1, ‖fTerm r u‖ := by
    have hdom : Summable fun r : ℕ =>
        (|x| ^ (2 * r) / ((2 * r).factorial : ℝ)) *
          ∫ u in Ioo (0 : ℝ) 1, u ^ (-(1 / 2 : ℝ)) * (1 - u) ^ ((ν : ℝ) - 1 / 2) := by
      have hexp : Summable fun n : ℕ => |x| ^ n / (n.factorial : ℝ) :=
        Real.summable_pow_div_factorial |x|
      have hinj : Function.Injective (fun r : ℕ => 2 * r) := fun _ _ h => by dsimp at h; omega
      exact (hexp.comp_injective hinj).mul_right _
    refine Summable.of_nonneg_of_le (fun r => integral_nonneg fun _ => norm_nonneg _) (fun r => ?_) hdom
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hf_int r).norm (hker_int.const_mul _) measurableSet_Ioo (hf_bd r)
  have hpt : ∀ u ∈ Ioo (0 : ℝ) 1,
      u ^ (-(1 / 2 : ℝ)) * (1 - u) ^ ((ν : ℝ) - 1 / 2) * Real.cos (x * Real.sqrt u) =
        ∑' r : ℕ, fTerm r u := by
    intro u _
    have hcos := Real.hasSum_cos (x * Real.sqrt u)
    exact (hcos.mul_left (u ^ (-(1 / 2 : ℝ)) * (1 - u) ^ ((ν : ℝ) - 1 / 2))).tsum_eq.symm
  have hint_eq : (∫ u in Ioo (0 : ℝ) 1,
      u ^ (-(1 / 2 : ℝ)) * (1 - u) ^ ((ν : ℝ) - 1 / 2) * Real.cos (x * Real.sqrt u)) =
      ∑' r : ℕ, ∫ u in Ioo (0 : ℝ) 1, fTerm r u := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hpt]
    refine MeasureTheory.integral_tsum (fun r => (hf_int r).aestronglyMeasurable) ?_
    have hne : (∑' r : ℕ, ENNReal.ofReal (∫ u in Ioo (0 : ℝ) 1, ‖fTerm r u‖)) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => norm_nonneg _) hsum_int]
      exact ENNReal.ofReal_ne_top
    simp_rw [← MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm (hf_int _)]
    exact hne
  rw [hint_eq, ← tsum_mul_left, realBesselJ_eq_tsum]
  refine tsum_congr fun r => ?_
  have hterm_eq : ∫ u in Ioo (0 : ℝ) 1, fTerm r u =
      ((-1 : ℝ) ^ r * x ^ (2 * r) / ((2 * r).factorial : ℝ)) *
        ∫ u in Ioo (0 : ℝ) 1, u ^ ((r : ℝ) - 1 / 2) * (1 - u) ^ ((ν : ℝ) - 1 / 2) := by
    rw [← integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have hu0 : 0 < u := hu.1
    have hsq_pow : Real.sqrt u ^ (2 * r) = u ^ r := by
      rw [pow_mul, Real.sq_sqrt hu0.le]
    have hrpow : u ^ (-(1 / 2 : ℝ)) * u ^ r = u ^ ((r : ℝ) - 1 / 2) := by
      rw [← Real.rpow_natCast u r, ← Real.rpow_add hu0]; congr 1; ring
    simp only [fTerm, mul_pow, hsq_pow]
    calc u ^ (-(1 / 2 : ℝ)) * (1 - u) ^ ((ν : ℝ) - 1 / 2) *
          ((-1 : ℝ) ^ r * (x ^ (2 * r) * u ^ r) / ((2 * r).factorial : ℝ))
        = ((-1 : ℝ) ^ r * x ^ (2 * r) / ((2 * r).factorial : ℝ)) *
          ((u ^ (-(1 / 2 : ℝ)) * u ^ r) * (1 - u) ^ ((ν : ℝ) - 1 / 2)) := by ring
      _ = _ := by rw [hrpow]
  rw [hterm_eq, integral_Ioo_beta_half, realGamma_add_half r]
  have hfac2r : ((2 * r).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfacr : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfacrn : ((r + ν).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h4r : (4 : ℝ) ^ r = (2 : ℝ) ^ (2 * r) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
  rw [pow_add, div_pow, div_pow, h4r]
  field_simp [hGν.ne', hGhalf.ne', hfac2r, hfacr, hfacrn]

/-- **Global Small-`x` Bound for `J_ν(x)`:**
`|J_ν(x)| ≤ (|x| / 2)^ν / ν!` for ALL `ν : ℕ` and ALL `x : ℝ`. -/
theorem abs_realBesselJ_le_pow (ν : ℕ) (x : ℝ) :
    |realBesselJ ν x| ≤ (|x| / 2) ^ ν / (ν.factorial : ℝ) := by
  rw [realBesselJ_poisson_integral, abs_mul]
  have hGν : 0 < Real.Gamma ((ν : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hGhalf : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hpref : |(x / 2) ^ ν / (Real.Gamma ((ν : ℝ) + 1 / 2) * Real.Gamma (1 / 2))| =
      (|x| / 2) ^ ν / (Real.Gamma ((ν : ℝ) + 1 / 2) * Real.Gamma (1 / 2)) := by
    rw [abs_div, abs_pow, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (mul_pos hGν hGhalf)]
  rw [hpref]
  have hker_int := integrableOn_beta_half ν
  have hint_le : |∫ u in Ioo (0 : ℝ) 1,
      u ^ (-(1 / 2 : ℝ)) * (1 - u) ^ ((ν : ℝ) - 1 / 2) * Real.cos (x * Real.sqrt u)| ≤
      ∫ u in Ioo (0 : ℝ) 1, u ^ (-(1 / 2 : ℝ)) * (1 - u) ^ ((ν : ℝ) - 1 / 2) := by
    have habs_int : IntegrableOn (fun u : ℝ =>
        |u ^ (-(1 / 2 : ℝ)) * (1 - u) ^ ((ν : ℝ) - 1 / 2) * Real.cos (x * Real.sqrt u)|)
        (Ioo (0 : ℝ) 1) volume := by
      have hmeas : Measurable (fun u : ℝ =>
          |u ^ (-(1 / 2 : ℝ)) * (1 - u) ^ ((ν : ℝ) - 1 / 2) * Real.cos (x * Real.sqrt u)|) :=
        continuous_abs.measurable.comp
          (((measurable_id.pow_const (-(1 / 2 : ℝ))).mul
            ((measurable_const.sub measurable_id).pow_const ((ν : ℝ) - 1 / 2))).mul
            (Real.continuous_cos.measurable.comp (measurable_const.mul Real.continuous_sqrt.measurable)))
      refine Integrable.mono' hker_int hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hk : 0 ≤ u ^ (-(1 / 2 : ℝ)) * (1 - u) ^ ((ν : ℝ) - 1 / 2) :=
        mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg (by linarith [hu.2]) _)
      rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg hk]
      exact mul_le_of_le_one_right hk (Real.abs_cos_le_one _)
    calc |∫ u in Ioo (0 : ℝ) 1,
            u ^ (-(1 / 2 : ℝ)) * (1 - u) ^ ((ν : ℝ) - 1 / 2) * Real.cos (x * Real.sqrt u)|
        ≤ ∫ u in Ioo (0 : ℝ) 1,
            |u ^ (-(1 / 2 : ℝ)) * (1 - u) ^ ((ν : ℝ) - 1 / 2) * Real.cos (x * Real.sqrt u)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ u in Ioo (0 : ℝ) 1, u ^ (-(1 / 2 : ℝ)) * (1 - u) ^ ((ν : ℝ) - 1 / 2) := by
          refine setIntegral_mono_on habs_int hker_int measurableSet_Ioo fun u hu => ?_
          have hk : 0 ≤ u ^ (-(1 / 2 : ℝ)) * (1 - u) ^ ((ν : ℝ) - 1 / 2) :=
            mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg (by linarith [hu.2]) _)
          rw [abs_mul, abs_of_nonneg hk]
          exact mul_le_of_le_one_right hk (Real.abs_cos_le_one _)
  have hbeta0 : ∫ u in Ioo (0 : ℝ) 1, u ^ (-(1 / 2 : ℝ)) * (1 - u) ^ ((ν : ℝ) - 1 / 2) =
      Real.Gamma (1 / 2) * Real.Gamma ((ν : ℝ) + 1 / 2) / (ν.factorial : ℝ) := by
    simpa using integral_Ioo_beta_half 0 ν
  calc ((|x| / 2) ^ ν / (Real.Gamma ((ν : ℝ) + 1 / 2) * Real.Gamma (1 / 2))) *
        |∫ u in Ioo (0 : ℝ) 1, u ^ (-(1 / 2 : ℝ)) * (1 - u) ^ ((ν : ℝ) - 1 / 2) *
          Real.cos (x * Real.sqrt u)|
      ≤ ((|x| / 2) ^ ν / (Real.Gamma ((ν : ℝ) + 1 / 2) * Real.Gamma (1 / 2))) *
          (Real.Gamma (1 / 2) * Real.Gamma ((ν : ℝ) + 1 / 2) / (ν.factorial : ℝ)) := by
        rw [← hbeta0]; gcongr
    _ = (|x| / 2) ^ ν / (ν.factorial : ℝ) := by
        field_simp [hGν.ne', hGhalf.ne']

theorem norm_besselJ_ofReal_le_pow (ν : ℕ) (x : ℝ) :
    ‖Complex.besselJ (ν : ℂ) (x : ℂ)‖ ≤ (|x| / 2) ^ ν / (ν.factorial : ℝ) := by
  rw [besselJ_ofReal, Complex.norm_real, Real.norm_eq_abs]
  exact abs_realBesselJ_le_pow ν x

/-! ## 3. Bessel ODE & Sonine Energy Decay `|J_ν(x)| ≤ C_ν min(x^ν, x^(-1/2))` -/

private lemma summable_besselJ_deriv_bound (ν : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    Summable fun r : ℕ =>
      (1 / ((r.factorial : ℝ) * ((r + ν).factorial : ℝ))) *
        (((2 * r + ν : ℕ) : ℝ) / 2 * (R / 2) ^ (2 * r + ν - 1)) := by
  have hR_nn : 0 ≤ R / 2 := by linarith
  have hlin : Summable fun r : ℕ => (2 : ℝ) * ((r : ℝ) * ((R / 2) ^ 2) ^ r / (r.factorial : ℝ)) := by
    rw [← summable_nat_add_iff 1]
    refine (((Real.summable_pow_div_factorial ((R / 2) ^ 2)).mul_right ((R / 2) ^ 2)).mul_left 2).congr fun m => ?_
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hm, hmf]; ring
  have hcon : Summable fun r : ℕ => (ν : ℝ) * (((R / 2) ^ 2) ^ r / (r.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial ((R / 2) ^ 2)).mul_left (ν : ℝ)
  have hmaj : Summable fun r : ℕ =>
      ((2 * r + ν : ℕ) : ℝ) * ((R / 2) ^ (2 * r + ν) / (r.factorial : ℝ)) := by
    have h1 : Summable fun r : ℕ => ((2 * r + ν : ℕ) : ℝ) * (((R / 2) ^ 2) ^ r / (r.factorial : ℝ)) := by
      refine (hlin.add hcon).congr fun r => ?_
      push_cast; ring
    refine (h1.mul_right ((R / 2) ^ ν)).congr fun r => ?_
    rw [pow_add, pow_mul]; ring
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun r => ?_) hmaj
  have hfac_ge : (1 : ℝ) ≤ ((r + ν).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (r + ν)
  have hpow_le : (R / 2) ^ (2 * r + ν - 1) ≤ 2 * (R / 2) ^ (2 * r + ν) := by
    cases h : 2 * r + ν with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel, pow_succ]
      nlinarith [pow_nonneg hR_nn m]
  calc (1 / ((r.factorial : ℝ) * ((r + ν).factorial : ℝ))) *
        (((2 * r + ν : ℕ) : ℝ) / 2 * (R / 2) ^ (2 * r + ν - 1))
      ≤ (1 / ((r.factorial : ℝ) * 1)) *
        (((2 * r + ν : ℕ) : ℝ) / 2 * (2 * (R / 2) ^ (2 * r + ν))) := by gcongr
    _ = ((2 * r + ν : ℕ) : ℝ) * ((R / 2) ^ (2 * r + ν) / (r.factorial : ℝ)) := by ring

/-- First derivative recurrence in denominator-free form:
`x * J_ν'(x) = ν * J_ν(x) - x * J_{ν+1}(x)`. -/
lemma mul_deriv_realBesselJ (ν : ℕ) (x : ℝ) :
    x * deriv (realBesselJ ν) x = (ν : ℝ) * realBesselJ ν x - x * realBesselJ (ν + 1) x := by
  let g : ℕ → ℝ → ℝ := fun r t =>
    (-1 : ℝ) ^ r / ((r.factorial : ℝ) * ((r + ν).factorial : ℝ)) * (t / 2) ^ (2 * r + ν)
  let g' : ℕ → ℝ → ℝ := fun r t =>
    (-1 : ℝ) ^ r / ((r.factorial : ℝ) * ((r + ν).factorial : ℝ)) *
      (((2 * r + ν : ℕ) : ℝ) / 2 * (t / 2) ^ (2 * r + ν - 1))
  have hderiv : ∀ r : ℕ, ∀ t : ℝ, HasDerivAt (g r) (g' r t) t := fun r t => by
    have h1 : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
    have h2 := (h1.pow (2 * r + ν)).const_mul
      ((-1 : ℝ) ^ r / ((r.factorial : ℝ) * ((r + ν).factorial : ℝ)))
    convert h2 using 1
    simp only [g', mul_assoc]; ring
  let R : ℝ := |x| + 1
  have hbound := summable_besselJ_deriv_bound ν (show (1 : ℝ) ≤ R by simp only [R]; linarith [abs_nonneg x])
  have hhasDeriv : HasDerivAt (fun t => ∑' r, g r t) (∑' r, g' r x) x := by
    refine hasDerivAt_tsum_of_isPreconnected (u := fun r => (1 / ((r.factorial : ℝ) * ((r + ν).factorial : ℝ))) *
        (((2 * r + ν : ℕ) : ℝ) / 2 * (R / 2) ^ (2 * r + ν - 1)))
      hbound Metric.isOpen_ball (convex_ball x 1).isPreconnected
      (fun r t _ => hderiv r t) (fun r t ht => ?_) (Metric.mem_ball_self zero_lt_one)
      (realBesselJ_hasSum ν x).summable (Metric.mem_ball_self zero_lt_one)
    have ht_le : |t| ≤ R := by
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have := abs_sub_abs_le_abs_sub t x
      simp only [R]; linarith
    simp only [g', norm_mul, norm_div, norm_pow, Real.norm_eq_abs, abs_neg, abs_one, one_pow,
      Nat.abs_cast, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    gcongr
  have hfun_eq : (fun t => ∑' r, g r t) = realBesselJ ν := by
    ext t; exact (realBesselJ_eq_tsum ν t).symm
  rw [hfun_eq] at hhasDeriv
  rw [hhasDeriv.deriv, ← tsum_mul_left, realBesselJ_eq_tsum ν x, realBesselJ_eq_tsum (ν + 1) x,
    ← tsum_mul_left, ← tsum_mul_left]
  have hsplit : ∀ r : ℕ, x * g' r x =
      (ν : ℝ) * g r x +
        (if r = 0 then 0 else -x * ((-1 : ℝ) ^ (r - 1) / (((r - 1).factorial : ℝ) * (((r - 1) + (ν + 1)).factorial : ℝ)) *
          (x / 2) ^ (2 * (r - 1) + (ν + 1)))) := by
    intro r
    cases r with
    | zero =>
      cases ν with
      | zero => simp [g, g']
      | succ m =>
        simp only [zero_add, ↓reduceIte, add_zero, g, g']
        rw [show 2 * 0 + (m + 1) = m + 1 by omega, Nat.add_sub_cancel, pow_succ]; ring
    | succ r =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, g, g']
      have hr1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hfac : ((r + 1).factorial : ℝ) = ((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hidx : r + (ν + 1) = r + 1 + ν := by omega
      have hexp1 : 2 * (r + 1) + ν - 1 = 2 * r + (ν + 1) := by omega
      have hexp2 : 2 * (r + 1) + ν = (2 * r + (ν + 1)) + 1 := by omega
      rw [hexp1, hexp2, hidx, pow_succ (x / 2), pow_succ (-1 : ℝ), hfac]
      have hrf : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      have hnv : ((r + 1 + ν).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      push_cast; field_simp [hr1, hrf, hnv]; ring
  have hsum1 : Summable fun r : ℕ => (ν : ℝ) * g r x := (realBesselJ_hasSum ν x).summable.mul_left _
  have hsum2_base : Summable fun r : ℕ => -x * ((-1 : ℝ) ^ r / ((r.factorial : ℝ) * ((r + (ν + 1)).factorial : ℝ)) *
      (x / 2) ^ (2 * r + (ν + 1))) := (realBesselJ_hasSum (ν + 1) x).summable.mul_left _
  have hsum2 : Summable fun r : ℕ => if r = 0 then (0 : ℝ) else
      -x * ((-1 : ℝ) ^ (r - 1) / (((r - 1).factorial : ℝ) * (((r - 1) + (ν + 1)).factorial : ℝ)) *
        (x / 2) ^ (2 * (r - 1) + (ν + 1))) := by
    rw [← summable_nat_add_iff 1]
    simpa using hsum2_base
  simp_rw [hsplit]
  rw [hsum1.tsum_add hsum2, hsum2.tsum_eq_zero_add]
  simp only [↓reduceIte, zero_add, Nat.add_sub_cancel, Nat.succ_ne_zero]
  simp_rw [neg_mul]
  rw [tsum_neg]; ring

/-- Bessel's ODE: `x² J_ν''(x) + x J_ν'(x) + (x² - ν²) J_ν(x) = 0`. -/
theorem realBesselJ_ode (ν : ℕ) (x : ℝ) :
    x ^ 2 * deriv (deriv (realBesselJ ν)) x + x * deriv (realBesselJ ν) x +
      (x ^ 2 - (ν : ℝ) ^ 2) * realBesselJ ν x = 0 := by
  have hsmooth : ContDiff ℝ ⊤ (realBesselJ ν) := contDiff_realBesselJ ν
  have hsmooth1 : ContDiff ℝ ⊤ (realBesselJ (ν + 1)) := contDiff_realBesselJ (ν + 1)
  have hd_eq : (fun t : ℝ => t * deriv (realBesselJ ν) t) =
      fun t : ℝ => (ν : ℝ) * realBesselJ ν t - t * realBesselJ (ν + 1) t := by
    ext t; exact mul_deriv_realBesselJ ν t
  have hdL : HasDerivAt (fun t : ℝ => t * deriv (realBesselJ ν) t)
      (1 * deriv (realBesselJ ν) x + x * deriv (deriv (realBesselJ ν)) x) x :=
    (hasDerivAt_id x).mul ((hsmooth.differentiable_iteratedDeriv 1 (by simp)).differentiableAt.hasDerivAt
      |> fun h => by simpa [iteratedDeriv_one] using h)
  have hdR : HasDerivAt (fun t : ℝ => (ν : ℝ) * realBesselJ ν t - t * realBesselJ (ν + 1) t)
      ((ν : ℝ) * deriv (realBesselJ ν) x - (1 * realBesselJ (ν + 1) x + x * deriv (realBesselJ (ν + 1)) x)) x :=
    ((hsmooth.differentiable (by simp)).differentiableAt.hasDerivAt.const_mul (ν : ℝ)).sub
      ((hasDerivAt_id x).mul (hsmooth1.differentiable (by simp)).differentiableAt.hasDerivAt)
  rw [hd_eq] at hdL
  have h1 := hdL.unique hdR
  have h2 := mul_deriv_realBesselJ (ν + 1) x
  have hrecC := Complex.two_mul_self_mul_besselJ ((ν + 1 : ℕ) : ℂ) (x : ℂ)
  have hrec : 2 * ((ν + 1 : ℕ) : ℝ) * realBesselJ (ν + 1) x =
      x * realBesselJ ν x + x * realBesselJ (ν + 2) x := by
    have hre := congrArg Complex.re hrecC
    have hsub : (((ν + 1 : ℕ) : ℂ) - 1) = (ν : ℂ) := by push_cast; ring
    have hadd : (((ν + 1 : ℕ) : ℂ) + 1) = ((ν + 2 : ℕ) : ℂ) := by push_cast; ring
    rw [hsub, hadd, besselJ_ofReal, besselJ_ofReal, besselJ_ofReal] at hre
    simpa [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_add] using hre
  have h3 := mul_deriv_realBesselJ ν x
  push_cast at h2 hrec
  linear_combination x * h1 - x * h2 - x * hrec + (ν : ℝ) * h3

/-- **Global Decay Bound `|J_ν(x)| ≤ C_ν min(x^ν, x^(-1/2))`** for every `ν : ℕ` and `x > 0`
(Sonine's energy functional proof). -/
theorem exists_realBesselJ_decay_bound (ν : ℕ) :
    ∃ C > 0, ∀ x : ℝ, 0 < x →
      |realBesselJ ν x| ≤ C * min (x ^ ν) (x ^ (-(1 / 2 : ℝ))) := by
  let u : ℝ → ℝ := fun x => Real.sqrt x * realBesselJ ν x
  have hsmooth : ContDiff ℝ ⊤ (realBesselJ ν) := contDiff_realBesselJ ν
  have hu_deriv : ∀ x > 0, HasDerivAt u
      ((2 * Real.sqrt x)⁻¹ * realBesselJ ν x + Real.sqrt x * deriv (realBesselJ ν) x) x := by
    intro x hx
    have h := (Real.hasDerivAt_sqrt hx.ne').mul
      (hsmooth.differentiable (by simp)).differentiableAt.hasDerivAt
    exact h.congr_deriv (by rw [one_div])
  have hu_ode : ∀ x > 0,
      HasDerivAt (deriv u) (-(1 - ((ν : ℝ) ^ 2 - 1 / 4) / x ^ 2) * u x) x := by
    intro x hx
    have hev : deriv u =ᶠ[𝓝 x] fun t =>
        (2 * Real.sqrt t)⁻¹ * realBesselJ ν t + Real.sqrt t * deriv (realBesselJ ν) t := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      exact (hu_deriv t ht).deriv
    have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
    have hd1 : HasDerivAt (fun t => (2 * Real.sqrt t)⁻¹) (-(4 * x * Real.sqrt x)⁻¹) x := by
      have h := ((Real.hasDerivAt_sqrt hx.ne').const_mul 2).inv (by positivity)
      refine h.congr_deriv ?_
      field_simp [hx.ne', hsq_pos.ne']
      nlinarith [hsq]
    have hdJ1 : HasDerivAt (realBesselJ ν) (deriv (realBesselJ ν) x) x :=
      (hsmooth.differentiable (by simp)).differentiableAt.hasDerivAt
    have hdJ2 : HasDerivAt (deriv (realBesselJ ν)) (deriv (deriv (realBesselJ ν)) x) x := by
      simpa [iteratedDeriv_one] using
        (hsmooth.differentiable_iteratedDeriv 1 (by simp)).differentiableAt.hasDerivAt
    have hdsum := (hd1.mul hdJ1).add ((Real.hasDerivAt_sqrt hx.ne').mul hdJ2)
    refine (hdsum.congr_of_eventuallyEq hev).congr_deriv ?_
    have hode := realBesselJ_ode ν x
    simp only [u]
    field_simp [hx.ne', hsq_pos.ne']
    rw [hsq]
    linear_combination 8 * x * hode
  have hdu_cont_on : ∀ {a : ℝ}, 0 < a → ContinuousOn (deriv u) (Ici a) := fun {a} ha => by
    have heq : EqOn (deriv u) (fun t =>
        (2 * Real.sqrt t)⁻¹ * realBesselJ ν t + Real.sqrt t * deriv (realBesselJ ν) t) (Ici a) :=
      fun t ht => (hu_deriv t (lt_of_lt_of_le ha (Set.mem_Ici.mp ht))).deriv
    refine ContinuousOn.congr ?_ heq
    exact (((continuousOn_const.mul Real.continuous_sqrt.continuousOn).inv₀ fun t ht => by
      have ht0 : 0 < t := lt_of_lt_of_le ha (Set.mem_Ici.mp ht)
      exact (mul_pos two_pos (Real.sqrt_pos.mpr ht0)).ne').mul hsmooth.continuous.continuousOn).add
      (Real.continuous_sqrt.continuousOn.mul
        (by simpa [iteratedDeriv_one] using (hsmooth.continuous_iteratedDeriv 1 (by simp)).continuousOn))
  have hsqrt_bound : ∃ M > 0, ∀ x > 0, Real.sqrt x * |realBesselJ ν x| ≤ M := by
    cases ν with
    | zero =>
      let q : ℝ → ℝ := fun x => 1 + (1 / 4 : ℝ) / x ^ 2
      let F : ℝ → ℝ := fun x => q x * u x ^ 2 + deriv u x ^ 2
      have hq_d : ∀ {x : ℝ}, 0 < x → HasDerivAt q (-(1 / 2 : ℝ) / x ^ 3) x := fun {x} hx0 => by
        have h1 := ((hasDerivAt_id x).pow 2).inv (pow_ne_zero 2 hx0.ne')
        have h2 := (h1.const_mul (1 / 4 : ℝ)).const_add 1
        convert h2 using 1
        · ext t; simp [q, div_eq_mul_inv]
        · dsimp only [id_eq, Pi.pow_apply]; field_simp [hx0.ne']; ring
      have hF_anti : AntitoneOn F (Ici 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici 1) ?_ ?_ ?_
        · have hq_cont : ContinuousOn q (Ici 1) :=
            continuousOn_const.add (continuousOn_const.div (continuousOn_id.pow 2) fun x hx =>
              pow_ne_zero 2 (lt_of_lt_of_le zero_lt_one (Set.mem_Ici.mp hx)).ne')
          have hu_cont : ContinuousOn u (Ici 1) :=
            Real.continuous_sqrt.continuousOn.mul hsmooth.continuous.continuousOn
          exact (hq_cont.mul (hu_cont.pow 2)).add ((hdu_cont_on zero_lt_one).pow 2)
        · intro x hx
          have hx0 : 0 < x := lt_trans zero_lt_one (by simpa [interior_Ici] using hx)
          have hu_d : HasDerivAt u (deriv u x) x := (hu_deriv x hx0).deriv ▸ hu_deriv x hx0
          exact (((hq_d hx0).mul (hu_d.pow 2)).add ((hu_ode x hx0).pow 2)).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx0 : 0 < x := lt_trans zero_lt_one (by simpa [interior_Ici] using hx)
          have hu_d : HasDerivAt u (deriv u x) x := (hu_deriv x hx0).deriv ▸ hu_deriv x hx0
          have hFd := ((hq_d hx0).mul (hu_d.pow 2)).add ((hu_ode x hx0).pow 2)
          rw [show F = q * u ^ 2 + deriv u ^ 2 from rfl, hFd.deriv]
          dsimp only [Pi.pow_apply]
          have hq_eq : 1 - (((0 : ℕ) : ℝ) ^ 2 - 1 / 4) / x ^ 2 = q x := by simp [q]; ring
          rw [hq_eq]
          have hsimp : (-(1 / 2 : ℝ) / x ^ 3) * u x ^ 2 + q x * (2 * u x ^ (2 - 1) * deriv u x) +
              2 * deriv u x ^ (2 - 1) * (-(q x) * u x) = -(1 / 2 : ℝ) / x ^ 3 * u x ^ 2 := by ring
          norm_num only [Nat.cast_ofNat]
          rw [hsimp]
          have hpos : 0 ≤ (1 / 2 : ℝ) / x ^ 3 * u x ^ 2 := by positivity
          rw [neg_div, neg_mul]
          linarith
      refine ⟨max (Real.sqrt (F 1)) 1, by positivity, fun x hx => ?_⟩
      by_cases hx1 : 1 ≤ x
      · have hle := hF_anti (Set.mem_Ici.mpr le_rfl) hx1 hx1
        have hq_ge : 1 ≤ q x := by simp only [q]; linarith [show (0 : ℝ) ≤ (1 / 4 : ℝ) / x ^ 2 by positivity]
        have hu_sq : u x ^ 2 ≤ F 1 := by
          have : u x ^ 2 ≤ q x * u x ^ 2 := by nlinarith [sq_nonneg (u x)]
          have : q x * u x ^ 2 ≤ F x := by simp only [F]; linarith [sq_nonneg (deriv u x)]
          linarith
        have hux : Real.sqrt x * |realBesselJ 0 x| = |u x| := by
          simp only [u, abs_mul, abs_of_nonneg (Real.sqrt_nonneg x)]
        rw [hux, ← Real.sqrt_sq_eq_abs]
        exact (Real.sqrt_le_sqrt hu_sq).trans (le_max_left _ _)
      · have h1 : |realBesselJ 0 x| ≤ 1 := by simpa using abs_realBesselJ_le_pow 0 x
        have hsq1 : Real.sqrt x ≤ 1 := Real.sqrt_le_one.mpr (le_of_not_ge hx1)
        calc Real.sqrt x * |realBesselJ 0 x| ≤ 1 * 1 := by gcongr
          _ = 1 := one_mul 1
          _ ≤ max (Real.sqrt (F 1)) 1 := le_max_right _ _
    | succ m =>
      let x₀ : ℝ := (m : ℝ) + 2
      have hx₀_pos : 0 < x₀ := by positivity
      let c : ℝ := ((m + 1 : ℕ) : ℝ) ^ 2 - 1 / 4
      have hc_pos : 0 < c := by
        simp only [c]; push_cast
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith
      let q : ℝ → ℝ := fun x => 1 - c / x ^ 2
      have hq_pos : ∀ x ≥ x₀, 0 < q x := by
        intro x hx
        have hx0 : 0 < x := lt_of_lt_of_le hx₀_pos hx
        have hlt : c < x ^ 2 := by
          have hx_ge : ((m + 1 : ℕ) : ℝ) < x := by simp only [x₀] at hx; push_cast; linarith
          have hsq : ((m + 1 : ℕ) : ℝ) ^ 2 < x ^ 2 := by
            nlinarith [show (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by positivity]
          simp only [c]; linarith
        simp only [q, sub_pos, div_lt_one (pow_pos hx0 2)]
        exact hlt
      let E : ℝ → ℝ := fun x => u x ^ 2 + deriv u x ^ 2 / q x
      have hq_d : ∀ {x : ℝ}, 0 < x → HasDerivAt q (2 * c / x ^ 3) x := fun {x} hx0 => by
        have h1 := ((hasDerivAt_id x).pow 2).inv (pow_ne_zero 2 hx0.ne')
        have h2 := (hasDerivAt_const x (1 : ℝ)).sub (h1.const_mul c)
        convert h2 using 1
        · ext t; simp [q, div_eq_mul_inv]
        · dsimp only [id_eq, Pi.pow_apply]; field_simp [hx0.ne']; ring
      have hE_anti : AntitoneOn E (Ici x₀) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici x₀) ?_ ?_ ?_
        · have hq_cont : ContinuousOn q (Ici x₀) :=
            continuousOn_const.sub (continuousOn_const.div (continuousOn_id.pow 2) fun x hx =>
              pow_ne_zero 2 (lt_of_lt_of_le hx₀_pos (Set.mem_Ici.mp hx)).ne')
          have hu_cont : ContinuousOn u (Ici x₀) :=
            Real.continuous_sqrt.continuousOn.mul hsmooth.continuous.continuousOn
          exact (hu_cont.pow 2).add (((hdu_cont_on hx₀_pos).pow 2).div hq_cont fun x hx => (hq_pos x (Set.mem_Ici.mp hx)).ne')
        · intro x hx
          have hx_ge : x₀ ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
          have hx0 : 0 < x := lt_of_lt_of_le hx₀_pos hx_ge
          have hu_d : HasDerivAt u (deriv u x) x := (hu_deriv x hx0).deriv ▸ hu_deriv x hx0
          exact ((hu_d.pow 2).add (((hu_ode x hx0).pow 2).div (hq_d hx0) (hq_pos x hx_ge).ne')).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx_ge : x₀ ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
          have hx0 : 0 < x := lt_of_lt_of_le hx₀_pos hx_ge
          have hqx := hq_pos x hx_ge
          have hu_d : HasDerivAt u (deriv u x) x := (hu_deriv x hx0).deriv ▸ hu_deriv x hx0
          have hEd := (hu_d.pow 2).add (((hu_ode x hx0).pow 2).div (hq_d hx0) hqx.ne')
          rw [show E = u ^ 2 + deriv u ^ 2 / q from rfl, hEd.deriv]
          dsimp only [Pi.pow_apply]
          have hsimp : 2 * u x ^ (2 - 1) * deriv u x +
              (2 * deriv u x ^ (2 - 1) * (-(1 - (((m + 1 : ℕ) : ℝ) ^ 2 - 1 / 4) / x ^ 2) * u x) * q x -
                deriv u x ^ 2 * (2 * c / x ^ 3)) / q x ^ 2 =
              -(deriv u x ^ 2 * (2 * c / x ^ 3) / q x ^ 2) := by
            have : 1 - (((m + 1 : ℕ) : ℝ) ^ 2 - 1 / 4) / x ^ 2 = q x := rfl
            rw [this]; field_simp [hqx.ne']; ring
          norm_num only [Nat.cast_ofNat]
          rw [hsimp]
          have hnn : 0 ≤ deriv u x ^ 2 * (2 * c / x ^ 3) / q x ^ 2 := by positivity
          linarith
      let M₀ : ℝ := Real.sqrt x₀ * ((x₀ / 2) ^ (m + 1) / ((m + 1).factorial : ℝ))
      refine ⟨max (Real.sqrt (E x₀)) (max M₀ 1), by positivity, fun x hx => ?_⟩
      by_cases hxx₀ : x₀ ≤ x
      · have hle := hE_anti (Set.mem_Ici.mpr le_rfl) hxx₀ hxx₀
        have hu_sq : u x ^ 2 ≤ E x₀ := by
          have : u x ^ 2 ≤ E x := by
            simp only [E]
            linarith [div_nonneg (sq_nonneg (deriv u x)) (hq_pos x hxx₀).le]
          linarith
        have hux : Real.sqrt x * |realBesselJ (m + 1) x| = |u x| := by
          simp only [u, abs_mul, abs_of_nonneg (Real.sqrt_nonneg x)]
        rw [hux, ← Real.sqrt_sq_eq_abs]
        exact (Real.sqrt_le_sqrt hu_sq).trans (le_max_left _ _)
      · have hxlt : x ≤ x₀ := le_of_not_ge hxx₀
        have hbd := abs_realBesselJ_le_pow (m + 1) x
        rw [abs_of_pos hx] at hbd
        calc Real.sqrt x * |realBesselJ (m + 1) x|
            ≤ Real.sqrt x₀ * ((x₀ / 2) ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
              refine mul_le_mul (Real.sqrt_le_sqrt hxlt) ?_ (abs_nonneg _) (Real.sqrt_nonneg _)
              exact hbd.trans (by gcongr)
          _ = M₀ := rfl
          _ ≤ max (Real.sqrt (E x₀)) (max M₀ 1) := (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨M, hMpos, hM⟩ := hsqrt_bound
  refine ⟨max M ((1 / 2) ^ ν / (ν.factorial : ℝ)), by positivity, fun x hx => ?_⟩
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ ?_
  · have hpow := abs_realBesselJ_le_pow ν x
    rw [abs_of_pos hx, div_pow, div_div, mul_comm ((2 : ℝ) ^ ν)] at hpow
    calc |realBesselJ ν x|
        ≤ ((1 / 2) ^ ν / (ν.factorial : ℝ)) * x ^ ν := by
          simpa [one_div, inv_pow, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hpow
      _ ≤ max M ((1 / 2) ^ ν / (ν.factorial : ℝ)) * x ^ ν := by gcongr; exact le_max_right _ _
  · have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    have hinv : x ^ (-(1 / 2 : ℝ)) = (Real.sqrt x)⁻¹ := by
      rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
    rw [hinv]
    have h1 : |realBesselJ ν x| ≤ M * (Real.sqrt x)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hsq_pos, mul_comm]
      exact hM x hx
    exact h1.trans (by gcongr; exact le_max_left _ _)

/-! ## 4. Concrete Non-Vacuity Witness (`non-vacuity witness check`) -/

/-- Witness: explicit `J_1` and `J_11` small-`x` bounds and decay existence at `ν = 3`. -/
example :
    |realBesselJ 1 1| ≤ (1 / 2 : ℝ) ∧
      |realBesselJ 11 2| ≤ 1 / ((11).factorial : ℝ) ∧
      ∃ C > 0, ∀ x > 0, |realBesselJ 3 x| ≤ C * min (x ^ 3) (x ^ (-(1 / 2 : ℝ))) :=
  ⟨by simpa using abs_realBesselJ_le_pow 1 1,
   by simpa using abs_realBesselJ_le_pow 11 2,
   exists_realBesselJ_decay_bound 3⟩

end Foundations.LibGL2
