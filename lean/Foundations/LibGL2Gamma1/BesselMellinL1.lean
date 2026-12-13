/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-GL2 Gamma1` :
Pure-Mathlib Uniform `O_k(1)` Fourier/Mellin `L¹` Separation of `J_{k-1}(4π √p / q')` for ALL
weights `k ≥ 2` and ALL scales `X = √P / Q' ≥ 1` (Region I of this paper), with ZERO stationary-phase
or Stirling external-hypothesis hypotheses!
-/
import Foundations.LibGL2.BesselJ
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

set_option autoImplicit false

namespace Foundations.LibGL2Gamma1

open Complex Real MeasureTheory Set Filter Topology AddCircle
open Foundations.LibGL2
open scoped Real BigOperators Classical

/-! ## 1. Explicit `C¹` Even Cubic Hermite Bump on `[-2, 2] ⊂ (-π, π)` -/

/-- Cubic Hermite transition polynomial `p(t) = 1 - 3 t² + 2 t³` on `[0, 1]`. -/
def hermitePoly (t : ℝ) : ℝ := 1 - 3 * t ^ 2 + 2 * t ^ 3

/-- Derivative `p'(t) = -6 t + 6 t²` of `hermitePoly`. -/
def hermitePolyDeriv (t : ℝ) : ℝ := -6 * t + 6 * t ^ 2

lemma hasDerivAt_hermitePoly (t : ℝ) : HasDerivAt hermitePoly (hermitePolyDeriv t) t :=
  (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).const_mul 3)).add
    ((hasDerivAt_pow 3 t).const_mul 2)).congr_deriv (by unfold hermitePolyDeriv; ring)

lemma hermitePoly_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ hermitePoly t ∧ hermitePoly t ≤ 1 ∧ |hermitePolyDeriv t| ≤ 2 := by
  unfold hermitePoly hermitePolyDeriv
  refine ⟨?_, ?_, abs_le.mpr ⟨?_, ?_⟩⟩
  · rw [show 1 - 3 * t ^ 2 + 2 * t ^ 3 = (1 - t) ^ 2 * (1 + 2 * t) by ring]; positivity
  · have : 1 - (1 - 3 * t ^ 2 + 2 * t ^ 3) = t ^ 2 * (3 - 2 * t) := by ring
    nlinarith [sq_nonneg t]
  · nlinarith [sq_nonneg (t - 1 / 2)]
  · nlinarith

/-- One-sided `C¹` ramp: `1` on `t ≤ 1`, `hermitePoly (t - 1)` on `1 < t ≤ 2`, `0` on `t > 2`. -/
noncomputable def bumpPos (t : ℝ) : ℝ :=
  if t ≤ 1 then 1 else if t ≤ 2 then hermitePoly (t - 1) else 0

/-- Continuous derivative of `bumpPos`. -/
noncomputable def bumpPosDeriv (t : ℝ) : ℝ :=
  if t ≤ 1 then 0 else if t ≤ 2 then hermitePolyDeriv (t - 1) else 0

private lemma hasDerivAt_of_Iic_Ici {f : ℝ → ℝ} {f' s : ℝ}
    (hL : HasDerivWithinAt f f' (Iic s) s) (hR : HasDerivWithinAt f f' (Ici s) s) :
    HasDerivAt f f' s := by
  have h := hL.union hR
  rw [Iic_union_Ici] at h
  exact hasDerivWithinAt_univ.mp h

lemma hasDerivAt_bumpPos (t : ℝ) : HasDerivAt bumpPos (bumpPosDeriv t) t := by
  have hR : ∀ x : ℝ, HasDerivAt (fun u => hermitePoly (u - 1)) (hermitePolyDeriv (x - 1)) x := fun x => by
    have h0 := (hasDerivAt_hermitePoly (x - 1)).comp x ((hasDerivAt_id x).sub_const 1)
    change HasDerivAt (fun u => hermitePoly (u - 1)) (hermitePolyDeriv (x - 1) * 1) x at h0
    exact h0.congr_deriv (mul_one _)
  by_cases h1 : t < 1
  · rw [show bumpPosDeriv t = 0 by unfold bumpPosDeriv; rw [ite_eq_left h1.le]]
    exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards [Iio_mem_nhds h1] with x hx; unfold bumpPos; rw [ite_eq_left (le_of_lt hx)])
  · by_cases h1e : t = 1
    · subst h1e; rw [show bumpPosDeriv 1 = 0 by unfold bumpPosDeriv; norm_num]
      refine hasDerivAt_of_Iic_Ici ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).hasDerivWithinAt.congr
        (fun x hx => by unfold bumpPos; rw [ite_eq_left (Set.mem_Iic.mp hx)]) (by unfold bumpPos; norm_num)) ?_
      have hev : bumpPos =ᶠ[𝓝[Ici (1 : ℝ)] (1 : ℝ)] fun x => hermitePoly (x - 1) := by
        filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)))] with x hx
        unfold bumpPos; by_cases hx1 : x = 1
        · subst hx1; norm_num [hermitePoly]
        · rw [ite_eq_right (not_le.mpr (lt_of_le_of_ne (Set.mem_Ici.mp hx.1) (Ne.symm hx1))),
            ite_eq_left (le_of_lt (Set.mem_Iio.mp hx.2))]
      rw [show (0 : ℝ) = hermitePolyDeriv (1 - 1) by unfold hermitePolyDeriv; norm_num]
      exact (hR 1).hasDerivWithinAt.congr_of_eventuallyEq hev (by unfold bumpPos; norm_num [hermitePoly])
    · by_cases h2 : t < 2
      · have hgt1 : 1 < t := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h1e)
        rw [show bumpPosDeriv t = hermitePolyDeriv (t - 1) by
          unfold bumpPosDeriv; rw [ite_eq_right (not_le.mpr hgt1), ite_eq_left h2.le]]
        exact (hR t).congr_of_eventuallyEq (by
          filter_upwards [Ioo_mem_nhds hgt1 h2] with x hx
          unfold bumpPos; rw [ite_eq_right (not_le.mpr hx.1), ite_eq_left hx.2.le])
      · by_cases h2e : t = 2
        · subst h2e; rw [show bumpPosDeriv 2 = 0 by unfold bumpPosDeriv; norm_num [hermitePolyDeriv]]
          refine hasDerivAt_of_Iic_Ici ?_ ((hasDerivAt_const (2 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr (fun x hx => by
            unfold bumpPos; by_cases hx2 : x = 2
            · subst hx2; norm_num [hermitePoly]
            · have hgt2 : 2 < x := lt_of_le_of_ne (Set.mem_Ici.mp hx) (Ne.symm hx2)
              rw [ite_eq_right (by linarith), ite_eq_right (not_le.mpr hgt2)]) (by unfold bumpPos; norm_num [hermitePoly]))
          have hev : bumpPos =ᶠ[𝓝[Iic (2 : ℝ)] (2 : ℝ)] fun x => hermitePoly (x - 1) := by
            filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2)))] with x hx
            unfold bumpPos; rw [ite_eq_right (not_le.mpr (Set.mem_Ioi.mp hx.2)), ite_eq_left (Set.mem_Iic.mp hx.1)]
          rw [show (0 : ℝ) = hermitePolyDeriv (2 - 1) by unfold hermitePolyDeriv; norm_num]
          exact (hR 2).hasDerivWithinAt.congr_of_eventuallyEq hev (by unfold bumpPos; norm_num [hermitePoly])
        · have hgt : 2 < t := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h2e)
          rw [show bumpPosDeriv t = 0 by unfold bumpPosDeriv; rw [ite_eq_right (by linarith), ite_eq_right (not_le.mpr hgt)]]
          exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (by
            filter_upwards [Ioi_mem_nhds hgt] with x hx
            unfold bumpPos; rw [ite_eq_right (by linarith [Set.mem_Ioi.mp hx]), ite_eq_right (not_le.mpr hx)])

/-- Explicit even `C¹` bump `logBump s = bumpPos |s|` (`≡ 1` on `[-1, 1]`, supported on `[-2, 2]`). -/
noncomputable def logBump (s : ℝ) : ℝ := bumpPos |s|

/-- Continuous derivative of `logBump`. -/
noncomputable def logBumpDeriv (s : ℝ) : ℝ :=
  if 0 ≤ s then bumpPosDeriv s else -bumpPosDeriv (-s)

lemma logBump_eq_one_of_abs_le_one {s : ℝ} (hs : |s| ≤ 1) : logBump s = 1 := by
  unfold logBump bumpPos; rw [ite_eq_left hs]

lemma logBump_eq_zero_of_two_le_abs {s : ℝ} (hs : 2 ≤ |s|) : logBump s = 0 := by
  unfold logBump bumpPos
  by_cases h2 : |s| = 2
  · rw [h2]; norm_num [hermitePoly]
  · have hgt : 2 < |s| := lt_of_le_of_ne hs (Ne.symm h2)
    rw [ite_eq_right (by linarith), ite_eq_right (not_le.mpr hgt)]

lemma logBumpDeriv_eq_zero_of_two_le_abs {s : ℝ} (hs : 2 ≤ |s|) : logBumpDeriv s = 0 := by
  unfold logBumpDeriv bumpPosDeriv
  by_cases h0 : 0 ≤ s
  · rw [abs_of_nonneg h0] at hs; rw [ite_eq_left h0]
    by_cases h2 : s = 2
    · rw [h2]; norm_num [hermitePolyDeriv]
    · have hgt : 2 < s := lt_of_le_of_ne hs (Ne.symm h2)
      rw [ite_eq_right (by linarith), ite_eq_right (not_le.mpr hgt)]
  · rw [abs_of_neg (lt_of_not_ge h0)] at hs; rw [ite_eq_right h0]
    by_cases h2 : -s = 2
    · rw [h2]; norm_num [hermitePolyDeriv]
    · have hgt : 2 < -s := lt_of_le_of_ne hs (Ne.symm h2)
      rw [ite_eq_right (by linarith), ite_eq_right (not_le.mpr hgt), neg_zero]

lemma abs_logBump_le_one (s : ℝ) : |logBump s| ≤ 1 := by
  unfold logBump bumpPos; split_ifs with h1 h2
  · norm_num
  · have hb := hermitePoly_bounds (t := |s| - 1) (by linarith) (by linarith)
    rw [abs_of_nonneg hb.1]; exact hb.2.1
  · norm_num

lemma abs_logBumpDeriv_le_two (s : ℝ) : |logBumpDeriv s| ≤ 2 := by
  have hb : ∀ t : ℝ, |bumpPosDeriv t| ≤ 2 := fun t => by
    unfold bumpPosDeriv; split_ifs with h1 h2
    · norm_num
    · exact (hermitePoly_bounds (t := t - 1) (by linarith) (by linarith)).2.2
    · norm_num
  unfold logBumpDeriv; split_ifs; · exact hb s
  · rw [abs_neg]; exact hb (-s)

theorem hasDerivAt_logBump (s : ℝ) : HasDerivAt logBump (logBumpDeriv s) s := by
  by_cases hs : |s| < 1
  · have hev : logBump =ᶠ[𝓝 s] fun _ => 1 := by
      filter_upwards [Ioo_mem_nhds (by linarith [(abs_lt.mp hs).1] : -1 < s) (by linarith [(abs_lt.mp hs).2] : s < 1)] with x hx
      exact logBump_eq_one_of_abs_le_one (abs_le.mpr ⟨hx.1.le, hx.2.le⟩)
    have hd0 : logBumpDeriv s = 0 := by
      unfold logBumpDeriv bumpPosDeriv
      have ⟨hlo, hhi⟩ := abs_lt.mp hs
      by_cases h0 : 0 ≤ s
      · rw [ite_eq_left h0, ite_eq_left hhi.le]
      · rw [ite_eq_right h0, ite_eq_left (by linarith), neg_zero]
    rw [hd0]; exact (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hev
  · rcases lt_or_gt_of_ne (show s ≠ 0 by intro h0; subst h0; simp at hs) with hneg | hpos
    · have hev : logBump =ᶠ[𝓝 s] fun x => bumpPos (-x) := by
        filter_upwards [Iio_mem_nhds hneg] with x hx
        unfold logBump; rw [abs_of_neg hx]
      rw [show logBumpDeriv s = -bumpPosDeriv (-s) by unfold logBumpDeriv; rw [ite_eq_right (not_le.mpr hneg)]]
      have hcomp := (hasDerivAt_bumpPos (-s)).comp s (hasDerivAt_id s).neg
      rw [mul_neg_one] at hcomp
      exact hcomp.congr_of_eventuallyEq hev
    · have hev : logBump =ᶠ[𝓝 s] bumpPos := by
        filter_upwards [Ioi_mem_nhds hpos] with x hx
        unfold logBump; rw [abs_of_pos hx]
      rw [show logBumpDeriv s = bumpPosDeriv s by unfold logBumpDeriv; rw [ite_eq_left hpos.le]]
      exact (hasDerivAt_bumpPos s).congr_of_eventuallyEq hev

lemma continuous_logBump : Continuous logBump :=
  continuous_iff_continuousAt.mpr fun s => (hasDerivAt_logBump s).continuousAt

lemma continuous_logBumpDeriv : Continuous logBumpDeriv := by
  have hbp : Continuous bumpPosDeriv := by
    unfold bumpPosDeriv
    have hR : Continuous (fun s : ℝ => hermitePolyDeriv (s - 1)) := by unfold hermitePolyDeriv; fun_prop
    refine Continuous.if_le continuous_const ?_ continuous_id continuous_const (fun x hx => ?_)
    · refine Continuous.if_le hR continuous_const continuous_id continuous_const (fun x hx => ?_)
      rw [hx]; norm_num [hermitePolyDeriv]
    · rw [hx, ite_eq_left (by norm_num)]; norm_num [hermitePolyDeriv]
  unfold logBumpDeriv
  refine Continuous.if_le hbp (hbp.comp continuous_neg).neg continuous_const continuous_id (fun x hx => ?_)
  rw [← hx, neg_zero]; unfold bumpPosDeriv; norm_num

/-! ## 2. Localized Log-Variable Bessel Kernel & Uniform `O_k(1)` `ℓ¹` Fourier Bound -/

/-- Positive Bessel decay constant `C_ν > 0` extracted from `LibGL2.exists_realBesselJ_decay_bound`. -/
noncomputable def besselDecayConst (ν : ℕ) : ℝ :=
  Classical.choose (exists_realBesselJ_decay_bound ν)

lemma besselDecayConst_pos (ν : ℕ) : 0 < besselDecayConst ν :=
  (Classical.choose_spec (exists_realBesselJ_decay_bound ν)).1

lemma abs_realBesselJ_le_decay (ν : ℕ) {x : ℝ} (hx : 0 < x) :
    |realBesselJ ν x| ≤ besselDecayConst ν * x ^ (-(1 / 2 : ℝ)) :=
  ((Classical.choose_spec (exists_realBesselJ_decay_bound ν)).2 x hx).trans
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (besselDecayConst_pos ν).le)

/-- Localized log-variable Bessel function `g_{k,X}(s) = logBump(s) · J_{k-1}(4π X e^s)`. -/
noncomputable def besselLogLocalized (k : ℕ) (X s : ℝ) : ℂ :=
  ((logBump s * realBesselJ (k - 1) (4 * π * X * Real.exp s) : ℝ) : ℂ)

/-- Exact `s`-derivative of `besselLogLocalized k X` via `x J_ν'(x) = ν J_ν(x) - x J_{ν+1}(x)`. -/
noncomputable def besselLogLocalizedDeriv (k : ℕ) (X s : ℝ) : ℂ :=
  ((logBumpDeriv s * realBesselJ (k - 1) (4 * π * X * Real.exp s) +
    logBump s * (((k - 1 : ℕ) : ℝ) * realBesselJ (k - 1) (4 * π * X * Real.exp s) -
      4 * π * X * Real.exp s * realBesselJ k (4 * π * X * Real.exp s)) : ℝ) : ℂ)

lemma hasDerivAt_besselLogLocalized {k : ℕ} (hk : 2 ≤ k) (X s : ℝ) :
    HasDerivAt (besselLogLocalized k X) (besselLogLocalizedDeriv k X s) s := by
  have harg_d : HasDerivAt (fun t : ℝ => 4 * π * X * Real.exp t) (4 * π * X * Real.exp s) s := by
    simpa using (Real.hasDerivAt_exp s).const_mul (4 * π * X)
  have hJ_d : HasDerivAt (realBesselJ (k - 1)) (deriv (realBesselJ (k - 1)) (4 * π * X * Real.exp s))
      (4 * π * X * Real.exp s) :=
    ((contDiff_realBesselJ (k - 1)).differentiable (by simp)).differentiableAt.hasDerivAt
  have hrec := mul_deriv_realBesselJ (k - 1) (4 * π * X * Real.exp s)
  rw [show k - 1 + 1 = k by omega] at hrec
  have hcomp' : HasDerivAt (fun t : ℝ => realBesselJ (k - 1) (4 * π * X * Real.exp t))
      (((k - 1 : ℕ) : ℝ) * realBesselJ (k - 1) (4 * π * X * Real.exp s) -
        4 * π * X * Real.exp s * realBesselJ k (4 * π * X * Real.exp s)) s := by
    have h0 := hJ_d.comp s harg_d
    change HasDerivAt (fun t : ℝ => realBesselJ (k - 1) (4 * π * X * Real.exp t))
      (deriv (realBesselJ (k - 1)) (4 * π * X * Real.exp s) * (4 * π * X * Real.exp s)) s at h0
    exact h0.congr_deriv (by rw [mul_comm]; exact hrec)
  exact ((hasDerivAt_logBump s).mul hcomp').ofReal_comp

lemma continuous_besselLogLocalizedDeriv (k : ℕ) (X : ℝ) : Continuous (besselLogLocalizedDeriv k X) := by
  unfold besselLogLocalizedDeriv
  have hc1 : Continuous (realBesselJ (k - 1)) := (contDiff_realBesselJ (k - 1)).continuous
  have hc2 : Continuous (realBesselJ k) := (contDiff_realBesselJ k).continuous
  have harg : Continuous (fun s : ℝ => 4 * π * X * Real.exp s) := continuous_const.mul Real.continuous_exp
  exact Complex.continuous_ofReal.comp
    ((continuous_logBumpDeriv.mul (hc1.comp harg)).add
      (continuous_logBump.mul ((continuous_const.mul (hc1.comp harg)).sub (harg.mul (hc2.comp harg)))))

/-- Explicit uniform `O_k(1)` constants `C₀(k)`, `C₁(k)`, and `besselMellinL1Const k`. -/
noncomputable def besselLogL2Const (k : ℕ) : ℝ := besselDecayConst (k - 1) * Real.exp 1

noncomputable def besselLogDerivL2Const (k : ℕ) : ℝ :=
  (2 + ((k - 1 : ℕ) : ℝ)) * besselDecayConst (k - 1) * Real.exp 1 + 4 * Real.exp 1 * besselDecayConst k

/-- **Proved Uniform `O_k(1)` Mellin/Fourier `L¹` Separation Constant (`> 0` for all `k ≥ 2`):** -/
noncomputable def besselMellinL1Const (k : ℕ) : ℝ :=
  Real.sqrt 6 * besselLogL2Const k + Real.sqrt 2 * besselLogDerivL2Const k

lemma besselLogL2Const_pos (k : ℕ) : 0 < besselLogL2Const k :=
  mul_pos (besselDecayConst_pos _) (Real.exp_pos 1)

lemma besselLogDerivL2Const_pos (k : ℕ) : 0 < besselLogDerivL2Const k := by
  unfold besselLogDerivL2Const
  have := besselDecayConst_pos (k - 1); have := besselDecayConst_pos k; have := Real.exp_pos 1; positivity

lemma besselMellinL1Const_pos (k : ℕ) : 0 < besselMellinL1Const k :=
  add_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (besselLogL2Const_pos k))
    (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (besselLogDerivL2Const_pos k))

private lemma rpow_neg_half_bessel_arg {X s : ℝ} (hX : 1 ≤ X) (hs : |s| ≤ 2) :
    (4 * π * X * Real.exp s) ^ (-(1 / 2 : ℝ)) ≤ Real.exp 1 * (Real.sqrt X)⁻¹ := by
  have hXpos : 0 < X := by linarith
  have harg_pos : 0 < 4 * π * X * Real.exp s := by positivity
  have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
  have hexp_lo : Real.exp (-2) ≤ Real.exp s := Real.exp_le_exp.mpr (abs_le.mp hs).1
  have harg_ge : X * Real.exp (-2) ≤ 4 * π * X * Real.exp s := by
    have h1 : 1 * (X * Real.exp (-2)) ≤ (4 * π) * (X * Real.exp s) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hexp_lo hXpos.le) (by positivity) (by positivity)
    linarith
  rw [Real.rpow_neg harg_pos.le, ← Real.sqrt_eq_rpow]
  have hsq_ge : Real.sqrt X * Real.exp (-1) ≤ Real.sqrt (4 * π * X * Real.exp s) := by
    have h1 : Real.sqrt (X * Real.exp (-2)) = Real.sqrt X * Real.exp (-1) := by
      rw [Real.sqrt_mul hXpos.le, show Real.exp (-2) = Real.exp (-1) ^ 2 by
        rw [sq, ← Real.exp_add]; norm_num, Real.sqrt_sq (Real.exp_pos _).le]
    rw [← h1]; exact Real.sqrt_le_sqrt harg_ge
  have hinv := inv_anti₀ (mul_pos (Real.sqrt_pos.mpr hXpos) (Real.exp_pos (-1))) hsq_ge
  rw [mul_inv, ← Real.exp_neg, neg_neg, mul_comm (Real.sqrt X)⁻¹ (Real.exp 1)] at hinv
  exact hinv

/-- Pointwise bound `‖g_{k,X}(s)‖ ≤ C₀(k) · X^(-1/2)` for all `X ≥ 1` and all `s : ℝ`. -/
lemma norm_besselLogLocalized_le (k : ℕ) {X : ℝ} (hX : 1 ≤ X) (s : ℝ) :
    ‖besselLogLocalized k X s‖ ≤ besselLogL2Const k * (Real.sqrt X)⁻¹ := by
  by_cases hs : 2 ≤ |s|
  · simp only [besselLogLocalized, logBump_eq_zero_of_two_le_abs hs, zero_mul, Complex.ofReal_zero, norm_zero]
    have := besselLogL2Const_pos k; positivity
  · have hXpos : 0 < X := by linarith
    have harg_pos : 0 < 4 * π * X * Real.exp s := by positivity
    rw [besselLogLocalized, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    calc |logBump s| * |realBesselJ (k - 1) (4 * π * X * Real.exp s)|
        ≤ 1 * (besselDecayConst (k - 1) * (4 * π * X * Real.exp s) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul (abs_logBump_le_one s) (abs_realBesselJ_le_decay (k - 1) harg_pos) (abs_nonneg _) zero_le_one
      _ ≤ besselDecayConst (k - 1) * (Real.exp 1 * (Real.sqrt X)⁻¹) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left (rpow_neg_half_bessel_arg hX (le_of_not_ge hs)) (besselDecayConst_pos _).le
      _ = besselLogL2Const k * (Real.sqrt X)⁻¹ := by unfold besselLogL2Const; ring

/-- Pointwise bound `‖g'_{k,X}(s)‖ ≤ C₁(k) · √X` for all `X ≥ 1` and all `s : ℝ`. -/
lemma norm_besselLogLocalizedDeriv_le (k : ℕ) {X : ℝ} (hX : 1 ≤ X) (s : ℝ) :
    ‖besselLogLocalizedDeriv k X s‖ ≤ besselLogDerivL2Const k * Real.sqrt X := by
  by_cases hs : 2 ≤ |s|
  · simp only [besselLogLocalizedDeriv, logBump_eq_zero_of_two_le_abs hs,
      logBumpDeriv_eq_zero_of_two_le_abs hs, zero_mul, add_zero, Complex.ofReal_zero, norm_zero]
    have := besselLogDerivL2Const_pos k; positivity
  · have hs2 : |s| ≤ 2 := le_of_not_ge hs
    have hXpos : 0 < X := by linarith
    have harg_pos : 0 < 4 * π * X * Real.exp s := by positivity
    have hinv_le_sq : (Real.sqrt X)⁻¹ ≤ Real.sqrt X := by
      have hsq1 : (1 : ℝ) ≤ Real.sqrt X := by rw [Real.le_sqrt zero_le_one hXpos.le]; linarith
      exact (inv_le_one_of_one_le₀ hsq1).trans hsq1
    have hJ1 : |realBesselJ (k - 1) (4 * π * X * Real.exp s)| ≤ besselDecayConst (k - 1) * Real.exp 1 * Real.sqrt X := by
      calc |realBesselJ (k - 1) (4 * π * X * Real.exp s)|
          ≤ besselDecayConst (k - 1) * (Real.exp 1 * (Real.sqrt X)⁻¹) :=
            (abs_realBesselJ_le_decay (k - 1) harg_pos).trans
              (mul_le_mul_of_nonneg_left (rpow_neg_half_bessel_arg hX hs2) (besselDecayConst_pos _).le)
        _ ≤ besselDecayConst (k - 1) * (Real.exp 1 * Real.sqrt X) := by
            gcongr; exact (besselDecayConst_pos _).le
        _ = besselDecayConst (k - 1) * Real.exp 1 * Real.sqrt X := by ring
    have hJ2 : 4 * π * X * Real.exp s * |realBesselJ k (4 * π * X * Real.exp s)| ≤
        4 * Real.exp 1 * besselDecayConst k * Real.sqrt X := by
      have hmul_sq : (4 * π * X * Real.exp s) * (4 * π * X * Real.exp s) ^ (-(1 / 2 : ℝ)) =
          Real.sqrt (4 * π * X * Real.exp s) := by
        rw [Real.rpow_neg harg_pos.le, ← Real.sqrt_eq_rpow]
        have hsq_pos : 0 < Real.sqrt (4 * π * X * Real.exp s) := Real.sqrt_pos.mpr harg_pos
        rw [← div_eq_mul_inv, div_eq_iff hsq_pos.ne', Real.mul_self_sqrt harg_pos.le]
      have hsq_le : Real.sqrt (4 * π * X * Real.exp s) ≤ 4 * Real.exp 1 * Real.sqrt X := by
        have hpi4 : 4 * π ≤ 16 := by linarith [Real.pi_lt_four]
        have hexp2 : Real.exp s ≤ Real.exp 2 := Real.exp_le_exp.mpr (abs_le.mp hs2).2
        have hprod : 4 * π * X * Real.exp s ≤ (4 * Real.exp 1) ^ 2 * X := by
          rw [show (4 * Real.exp 1) ^ 2 = 16 * Real.exp 2 by rw [mul_pow, sq (Real.exp 1), ← Real.exp_add]; norm_num]
          have h1 : (4 * π) * Real.exp s ≤ 16 * Real.exp 2 :=
            mul_le_mul hpi4 hexp2 (Real.exp_pos s).le (by norm_num)
          nlinarith
        calc Real.sqrt (4 * π * X * Real.exp s) ≤ Real.sqrt ((4 * Real.exp 1) ^ 2 * X) := Real.sqrt_le_sqrt hprod
          _ = 4 * Real.exp 1 * Real.sqrt X := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      calc 4 * π * X * Real.exp s * |realBesselJ k (4 * π * X * Real.exp s)|
          ≤ 4 * π * X * Real.exp s * (besselDecayConst k * (4 * π * X * Real.exp s) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left (abs_realBesselJ_le_decay k harg_pos) harg_pos.le
        _ = besselDecayConst k * Real.sqrt (4 * π * X * Real.exp s) := by rw [← hmul_sq]; ring
        _ ≤ besselDecayConst k * (4 * Real.exp 1 * Real.sqrt X) :=
            mul_le_mul_of_nonneg_left hsq_le (besselDecayConst_pos _).le
        _ = 4 * Real.exp 1 * besselDecayConst k * Real.sqrt X := by ring
    rw [besselLogLocalizedDeriv, Complex.norm_real, Real.norm_eq_abs]
    have htri1 := abs_add_le (logBumpDeriv s * realBesselJ (k - 1) (4 * π * X * Real.exp s))
      (logBump s * (((k - 1 : ℕ) : ℝ) * realBesselJ (k - 1) (4 * π * X * Real.exp s) -
        4 * π * X * Real.exp s * realBesselJ k (4 * π * X * Real.exp s)))
    have htri2 := abs_sub (((k - 1 : ℕ) : ℝ) * realBesselJ (k - 1) (4 * π * X * Real.exp s))
      (4 * π * X * Real.exp s * realBesselJ k (4 * π * X * Real.exp s))
    have ha : |logBumpDeriv s * realBesselJ (k - 1) (4 * π * X * Real.exp s)| ≤
        2 * (besselDecayConst (k - 1) * Real.exp 1 * Real.sqrt X) := by
      rw [abs_mul]; exact mul_le_mul (abs_logBumpDeriv_le_two s) hJ1 (abs_nonneg _) (by norm_num)
    have hb : |logBump s * (((k - 1 : ℕ) : ℝ) * realBesselJ (k - 1) (4 * π * X * Real.exp s) -
        4 * π * X * Real.exp s * realBesselJ k (4 * π * X * Real.exp s))| ≤
        ((k - 1 : ℕ) : ℝ) * (besselDecayConst (k - 1) * Real.exp 1 * Real.sqrt X) +
          4 * Real.exp 1 * besselDecayConst k * Real.sqrt X := by
      rw [abs_mul]
      calc |logBump s| * |_| ≤ 1 * |_| := mul_le_mul_of_nonneg_right (abs_logBump_le_one s) (abs_nonneg _)
        _ ≤ |((k - 1 : ℕ) : ℝ) * realBesselJ (k - 1) (4 * π * X * Real.exp s)| +
            |4 * π * X * Real.exp s * realBesselJ k (4 * π * X * Real.exp s)| := by rw [one_mul]; exact htri2
        _ = ((k - 1 : ℕ) : ℝ) * |realBesselJ (k - 1) (4 * π * X * Real.exp s)| +
            4 * π * X * Real.exp s * |realBesselJ k (4 * π * X * Real.exp s)| := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_mul, abs_of_pos harg_pos]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hJ1 (Nat.cast_nonneg _)) hJ2
    unfold besselLogDerivL2Const
    have hcomb : 2 * (besselDecayConst (k - 1) * Real.exp 1 * Real.sqrt X) +
        (((k - 1 : ℕ) : ℝ) * (besselDecayConst (k - 1) * Real.exp 1 * Real.sqrt X) +
          4 * Real.exp 1 * besselDecayConst k * Real.sqrt X) =
        ((2 + ((k - 1 : ℕ) : ℝ)) * besselDecayConst (k - 1) * Real.exp 1 +
          4 * Real.exp 1 * besselDecayConst k) * Real.sqrt X := by ring
    linarith only [htri1, ha, hb, hcomb]

/-! ## 3. Integration by Parts, Parseval & Uniform `ℓ¹(ℤ)` Fourier Convergence -/

lemma two_pi_pos_fact : Fact (0 < 2 * π) := ⟨by positivity⟩

lemma neg_pi_lt_pi : (-π : ℝ) < π := by linarith [Real.pi_pos]

/-- Continuous `2π`-periodic lift of `besselLogLocalized k X` onto `AddCircle (2 * π)`. -/
noncomputable def besselLogCircle (k : ℕ) (X : ℝ) : C(AddCircle (2 * π), ℂ) :=
  haveI : Fact (0 < 2 * π) := two_pi_pos_fact
  ⟨AddCircle.liftIoc (2 * π) (-π) (besselLogLocalized k X), by
    refine AddCircle.liftIoc_continuous ?_ ?_
    · have h2 : (2 : ℝ) ≤ |-π| := by rw [abs_neg, abs_of_pos Real.pi_pos]; linarith [Real.pi_gt_three]
      have h2' : (2 : ℝ) ≤ |-π + 2 * π| := by
        rw [show -π + 2 * π = π by ring, abs_of_pos Real.pi_pos]; linarith [Real.pi_gt_three]
      simp [besselLogLocalized, logBump_eq_zero_of_two_le_abs h2, logBump_eq_zero_of_two_le_abs h2']
    · have hcJ : Continuous (realBesselJ (k - 1)) := (contDiff_realBesselJ (k - 1)).continuous
      exact (Complex.continuous_ofReal.comp
        (continuous_logBump.mul (hcJ.comp (continuous_const.mul Real.continuous_exp)))).continuousOn⟩

lemma fourierCoeff_besselLogCircle_eq (k : ℕ) (X : ℝ) (n : ℤ) :
    haveI : Fact (0 < 2 * π) := two_pi_pos_fact
    fourierCoeff (besselLogCircle k X) n = fourierCoeffOn neg_pi_lt_pi (besselLogLocalized k X) n := by
  have _ : Fact (0 < 2 * π) := two_pi_pos_fact
  have hba : (-π : ℝ) + 2 * π = π := by ring
  rw [fourierCoeff_eq_intervalIntegral _ n (-π), fourierCoeffOn_eq_integral, hba,
    show π - -π = 2 * π by ring, one_div]
  simp only [Complex.real_smul, smul_eq_mul]
  refine congrArg (fun z : ℂ => (((2 * π : ℝ)⁻¹ : ℝ) : ℂ) * z) ?_
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs => ?_)
  rw [Set.uIoc_of_le neg_pi_lt_pi.le] at hs
  have hs' : s ∈ Set.Ioc (-π) (-π + 2 * π) := by rwa [hba]
  have hval : besselLogCircle k X s = besselLogLocalized k X s := by
    change AddCircle.liftIoc (2 * π) (-π) (besselLogLocalized k X) s = besselLogLocalized k X s
    exact AddCircle.liftIoc_coe_apply hs'
  rw [hval]

/-- Integration by parts: `(i n) · fourierCoeffOn g_X n = fourierCoeffOn g_X' n`. -/
lemma fourierCoeffOn_besselLogLocalized_deriv {k : ℕ} (hk : 2 ≤ k) (X : ℝ) (n : ℤ) :
    (Complex.I * (n : ℂ)) * fourierCoeffOn neg_pi_lt_pi (besselLogLocalized k X) n =
      fourierCoeffOn neg_pi_lt_pi (besselLogLocalizedDeriv k X) n := by
  have hpi2 : (π : ℝ) - -π = 2 * π := by ring
  rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral, hpi2]
  simp only [Complex.real_smul, smul_eq_mul]
  rw [← mul_assoc, mul_comm (Complex.I * (n : ℂ)), mul_assoc]
  congr 1
  have hf_eq : ∀ s : ℝ, @fourier (2 * π) (-n) (s : AddCircle (2 * π)) =
      Complex.exp (-(Complex.I * (n : ℂ)) * (s : ℂ)) := fun s => by
    rw [fourier_coe_apply]; congr 1
    have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp [hpi_ne]
  simp_rw [hf_eq]
  have hu : ∀ s ∈ Set.uIcc (-π) π,
      HasDerivAt (fun t : ℝ => Complex.exp (-(Complex.I * (n : ℂ)) * (t : ℂ)))
        ((-(Complex.I * (n : ℂ))) * Complex.exp (-(Complex.I * (n : ℂ)) * (s : ℂ))) s := fun s _ => by
    have hlin : HasDerivAt (fun t : ℝ => -(Complex.I * (n : ℂ)) * (t : ℂ)) (-(Complex.I * (n : ℂ))) s := by
      simpa using ((hasDerivAt_id s).ofReal_comp).const_mul (-(Complex.I * (n : ℂ)))
    simpa [mul_comm] using hlin.cexp
  have hv : ∀ s ∈ Set.uIcc (-π) π,
      HasDerivAt (besselLogLocalized k X) (besselLogLocalizedDeriv k X s) s := fun s _ =>
    hasDerivAt_besselLogLocalized hk X s
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    ((by fun_prop : Continuous fun s : ℝ => (-(Complex.I * (n : ℂ))) *
      Complex.exp (-(Complex.I * (n : ℂ)) * (s : ℂ))).intervalIntegrable _ _)
    ((continuous_besselLogLocalizedDeriv k X).intervalIntegrable _ _)
  have hbdy_hi : besselLogLocalized k X π = 0 := by
    simp [besselLogLocalized, logBump_eq_zero_of_two_le_abs (by rw [abs_of_pos Real.pi_pos]; linarith [Real.pi_gt_three])]
  have hbdy_lo : besselLogLocalized k X (-π) = 0 := by
    simp [besselLogLocalized, logBump_eq_zero_of_two_le_abs (by rw [abs_neg, abs_of_pos Real.pi_pos]; linarith [Real.pi_gt_three])]
  rw [hbdy_hi, hbdy_lo, mul_zero, mul_zero, sub_self, zero_sub] at hibp
  rw [hibp]
  have hpull : (∫ s in (-π)..π, (-(Complex.I * (n : ℂ))) * Complex.exp (-(Complex.I * (n : ℂ)) * (s : ℂ)) *
      besselLogLocalized k X s) =
      (-(Complex.I * (n : ℂ))) * ∫ s in (-π)..π, Complex.exp (-(Complex.I * (n : ℂ)) * (s : ℂ)) *
        besselLogLocalized k X s := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ => by ring
  rw [hpull]; ring

/-- Elementary telescoping tail bound: `∀ M ≥ 1, ∑'_{m : ℕ} ((M + 1 + m : ℝ)^2)⁻¹ ≤ (M : ℝ)⁻¹`. -/
lemma tsum_inv_sq_tail_le {M : ℕ} (hM : 1 ≤ M) :
    Summable (fun m : ℕ => (((M + 1 + m : ℕ) : ℝ) ^ 2)⁻¹) ∧
      ∑' m : ℕ, (((M + 1 + m : ℕ) : ℝ) ^ 2)⁻¹ ≤ (M : ℝ)⁻¹ := by
  have hsum : Summable (fun m : ℕ => (((M + 1 + m : ℕ) : ℝ) ^ 2)⁻¹) :=
    ((Real.summable_nat_pow_inv (p := 2)).mpr (by omega)).comp_injective (fun _ _ h => by omega)
  refine ⟨hsum, hsum.tsum_le_of_sum_le fun s => ?_⟩
  obtain ⟨N, hN⟩ := s.exists_nat_subset_range
  refine (Finset.sum_le_sum_of_subset_of_nonneg hN fun _ _ _ => by positivity).trans ?_
  have htele : ∑ m ∈ Finset.range N, (((M + 1 + m : ℕ) : ℝ) ^ 2)⁻¹ ≤
      ∑ m ∈ Finset.range N, (((M + m : ℕ) : ℝ)⁻¹ - ((M + m + 1 : ℕ) : ℝ)⁻¹) := by
    refine Finset.sum_le_sum fun m _ => ?_
    have h1 : (0 : ℝ) < ((M + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M + m)
    have h2 : (0 : ℝ) < ((M + 1 + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M + 1 + m)
    rw [show ((M + m + 1 : ℕ) : ℝ) = ((M + 1 + m : ℕ) : ℝ) by push_cast; ring, inv_sub_inv h1.ne' h2.ne',
      show ((M + 1 + m : ℕ) : ℝ) - ((M + m : ℕ) : ℝ) = 1 by push_cast; ring,
      one_div, inv_le_inv₀ (pow_pos h2 2) (mul_pos h1 h2)]
    have hle : ((M + m : ℕ) : ℝ) ≤ ((M + 1 + m : ℕ) : ℝ) := by exact_mod_cast (by omega : M + m ≤ M + 1 + m)
    nlinarith
  have hsum_tele : ∑ m ∈ Finset.range N, (((M + m : ℕ) : ℝ)⁻¹ - ((M + m + 1 : ℕ) : ℝ)⁻¹) =
      (M : ℝ)⁻¹ - ((M + N : ℕ) : ℝ)⁻¹ := by
    simpa [Nat.add_assoc] using Finset.sum_range_sub' (fun j : ℕ => ((M + j : ℕ) : ℝ)⁻¹) N
  refine htele.trans ?_; rw [hsum_tele]
  linarith [show (0 : ℝ) ≤ ((M + N : ℕ) : ℝ)⁻¹ by positivity]

/-- **Main Uniform `O_k(1)` Fourier/Mellin `L¹` Separation Theorem (`ALL k ≥ 2`, `ALL X ≥ 1`):** -/
theorem besselJ_uniform_mellin_l1_separation {k : ℕ} (hk : 2 ≤ k) {X : ℝ} (hX : 1 ≤ X) :
    haveI : Fact (0 < 2 * π) := two_pi_pos_fact
    Summable (fun n : ℤ => ‖fourierCoeff (besselLogCircle k X) n‖) ∧
    (∑' n : ℤ, ‖fourierCoeff (besselLogCircle k X) n‖ ≤ besselMellinL1Const k) ∧
    (∀ (p q' : ℕ), 1 ≤ p → 1 ≤ q' → |Real.log (Real.sqrt (p : ℝ) / (X * (q' : ℝ)))| ≤ 1 →
      HasSum (fun n : ℤ =>
        (fourierCoeff (besselLogCircle k X) n * Complex.exp (-(Complex.I * (n : ℂ) * (Real.log X : ℂ)))) *
          Complex.exp (Complex.I * (n : ℂ) * (Real.log (Real.sqrt (p : ℝ)) : ℂ)) *
          Complex.exp (-(Complex.I * (n : ℂ) * (Real.log (q' : ℝ) : ℂ))))
        (Complex.besselJ ((k - 1 : ℕ) : ℂ) ((4 * π * Real.sqrt (p : ℝ) / (q' : ℝ) : ℝ) : ℂ))) := by
  have _ : Fact (0 < 2 * π) := two_pi_pos_fact
  let c : ℤ → ℂ := fun n => fourierCoeff (besselLogCircle k X) n
  have hc_eq : ∀ n : ℤ, c n = fourierCoeffOn neg_pi_lt_pi (besselLogLocalized k X) n :=
    fourierCoeff_besselLogCircle_eq k X
  have hc_cont : Continuous (besselLogLocalized k X) :=
    Complex.continuous_ofReal.comp (continuous_logBump.mul
      ((contDiff_realBesselJ (k - 1)).continuous.comp (continuous_const.mul Real.continuous_exp)))
  have hL2_g : MemLp (besselLogLocalized k X) 2 (volume.restrict (Ioc (-π) π)) :=
    MemLp.of_bound hc_cont.aestronglyMeasurable (besselLogL2Const k * (Real.sqrt X)⁻¹)
      (Filter.Eventually.of_forall fun s => norm_besselLogLocalized_le k hX s)
  have hL2_g' : MemLp (besselLogLocalizedDeriv k X) 2 (volume.restrict (Ioc (-π) π)) :=
    MemLp.of_bound (continuous_besselLogLocalizedDeriv k X).aestronglyMeasurable
      (besselLogDerivL2Const k * Real.sqrt X)
      (Filter.Eventually.of_forall fun s => norm_besselLogLocalizedDeriv_le k hX s)
  have hP0 := hasSum_sq_fourierCoeffOn neg_pi_lt_pi hL2_g
  have hP1 := hasSum_sq_fourierCoeffOn neg_pi_lt_pi hL2_g'
  have hpi2 : (π : ℝ) - -π = 2 * π := by ring
  have hS0_le : ∑' n : ℤ, ‖c n‖ ^ 2 ≤ besselLogL2Const k ^ 2 * X⁻¹ := by
    rw [show (∑' n : ℤ, ‖c n‖ ^ 2) = (2 * π)⁻¹ * ∫ s in (-π)..π, ‖besselLogLocalized k X s‖ ^ 2 by
      simp_rw [hc_eq]; rw [hP0.tsum_eq, hpi2, smul_eq_mul]]
    have hint_le : ∫ s in (-π)..π, ‖besselLogLocalized k X s‖ ^ 2 ≤
        2 * π * (besselLogL2Const k * (Real.sqrt X)⁻¹) ^ 2 := by
      have h : ∫ s in (-π)..π, ‖besselLogLocalized k X s‖ ^ 2 ≤
          ∫ _s in (-π)..π, (besselLogL2Const k * (Real.sqrt X)⁻¹) ^ 2 :=
        intervalIntegral.integral_mono_on neg_pi_lt_pi.le ((hc_cont.norm.pow 2).intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) fun s _ =>
            pow_le_pow_left₀ (norm_nonneg _) (norm_besselLogLocalized_le k hX s) 2
      rwa [intervalIntegral.integral_const, smul_eq_mul, hpi2] at h
    calc (2 * π)⁻¹ * ∫ s in (-π)..π, ‖besselLogLocalized k X s‖ ^ 2
        ≤ (2 * π)⁻¹ * (2 * π * (besselLogL2Const k * (Real.sqrt X)⁻¹) ^ 2) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = besselLogL2Const k ^ 2 * X⁻¹ := by
          rw [← mul_assoc, inv_mul_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0), one_mul, mul_pow, inv_pow,
            Real.sq_sqrt (by linarith : 0 ≤ X)]
  have hS1_le : ∑' n : ℤ, (n : ℝ) ^ 2 * ‖c n‖ ^ 2 ≤ besselLogDerivL2Const k ^ 2 * X := by
    have hterm : ∀ n : ℤ, (n : ℝ) ^ 2 * ‖c n‖ ^ 2 = ‖fourierCoeffOn neg_pi_lt_pi (besselLogLocalizedDeriv k X) n‖ ^ 2 := fun n => by
      rw [← fourierCoeffOn_besselLogLocalized_deriv hk X n, ← hc_eq n, norm_mul, norm_mul,
        Complex.norm_I, one_mul, Complex.norm_intCast, mul_pow, sq_abs]
    simp_rw [hterm]; rw [hP1.tsum_eq, hpi2, smul_eq_mul]
    have hint_le : ∫ s in (-π)..π, ‖besselLogLocalizedDeriv k X s‖ ^ 2 ≤
        ∫ _s in (-π)..π, (besselLogDerivL2Const k * Real.sqrt X) ^ 2 :=
      intervalIntegral.integral_mono_on neg_pi_lt_pi.le
        (((continuous_besselLogLocalizedDeriv k X).norm.pow 2).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) fun s _ =>
          pow_le_pow_left₀ (norm_nonneg _) (norm_besselLogLocalizedDeriv_le k hX s) 2
    rw [intervalIntegral.integral_const, smul_eq_mul, hpi2] at hint_le
    calc (2 * π)⁻¹ * ∫ s in (-π)..π, ‖besselLogLocalizedDeriv k X s‖ ^ 2
        ≤ (2 * π)⁻¹ * (2 * π * (besselLogDerivL2Const k * Real.sqrt X) ^ 2) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = besselLogDerivL2Const k ^ 2 * X := by
          rw [← mul_assoc, inv_mul_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0), one_mul, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ X)]
  have hsum0 : Summable (fun n : ℤ => ‖c n‖ ^ 2) := by simpa only [hc_eq] using hP0.summable
  have hsum1 : Summable (fun n : ℤ => (n : ℝ) ^ 2 * ‖c n‖ ^ 2) := by
    have hterm : (fun n : ℤ => (n : ℝ) ^ 2 * ‖c n‖ ^ 2) =
        fun n : ℤ => ‖fourierCoeffOn neg_pi_lt_pi (besselLogLocalizedDeriv k X) n‖ ^ 2 := funext fun n => by
      rw [← fourierCoeffOn_besselLogLocalized_deriv hk X n, ← hc_eq n, norm_mul, norm_mul,
        Complex.norm_I, one_mul, Complex.norm_intCast, mul_pow, sq_abs]
    rw [hterm]; exact hP1.summable
  let M : ℕ := ⌈X⌉₊
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hM_ge : X ≤ (M : ℝ) := Nat.le_ceil X
  have hM_le : (M : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
  have h2M1 : (2 * (M : ℝ) + 1) ≤ 6 * X := by linarith
  have hXpos : 0 < X := by linarith
  obtain ⟨ht_sum, ht_le⟩ := tsum_inv_sq_tail_le hM1
  have hM_inv : (M : ℝ)⁻¹ ≤ X⁻¹ := inv_anti₀ hXpos hM_ge
  have hfin_bound : ∀ s : Finset ℤ, ∑ n ∈ s, ‖c n‖ ≤ besselMellinL1Const k := by
    intro s
    let sLo := s.filter (fun n : ℤ => |n| ≤ (M : ℤ))
    let sHi := s.filter (fun n : ℤ => ¬ |n| ≤ (M : ℤ))
    have hsplit : ∑ n ∈ s, ‖c n‖ = (∑ n ∈ sLo, ‖c n‖) + ∑ n ∈ sHi, ‖c n‖ :=
      (Finset.sum_filter_add_sum_filter_not s (fun n : ℤ => |n| ≤ (M : ℤ)) (fun n => ‖c n‖)).symm
    have hLo_le : ∑ n ∈ sLo, ‖c n‖ ≤ Real.sqrt 6 * besselLogL2Const k := by
      have hsub : sLo ⊆ Finset.Icc (-(M : ℤ)) (M : ℤ) := fun n hn => Finset.mem_Icc.mpr (abs_le.mp (Finset.mem_filter.mp hn).2)
      have hcard : (sLo.card : ℝ) ≤ 6 * X := by
        have hc : sLo.card ≤ (Finset.Icc (-(M : ℤ)) (M : ℤ)).card := Finset.card_le_card hsub
        rw [show (Finset.Icc (-(M : ℤ)) (M : ℤ)).card = 2 * M + 1 by rw [Int.card_Icc]; omega] at hc
        calc (sLo.card : ℝ) ≤ ((2 * M + 1 : ℕ) : ℝ) := by exact_mod_cast hc
          _ = 2 * (M : ℝ) + 1 := by push_cast; ring
          _ ≤ 6 * X := h2M1
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq sLo (fun _ => (1 : ℝ)) (fun n => ‖c n‖)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      have hsum_le : ∑ n ∈ sLo, ‖c n‖ ^ 2 ≤ besselLogL2Const k ^ 2 * X⁻¹ :=
        (hsum0.sum_le_tsum sLo (fun _ _ => sq_nonneg _)).trans hS0_le
      have hsq : (∑ n ∈ sLo, ‖c n‖) ^ 2 ≤ (Real.sqrt 6 * besselLogL2Const k) ^ 2 := by
        calc (∑ n ∈ sLo, ‖c n‖) ^ 2 ≤ (sLo.card : ℝ) * ∑ n ∈ sLo, ‖c n‖ ^ 2 := hcs
          _ ≤ (6 * X) * (besselLogL2Const k ^ 2 * X⁻¹) :=
              mul_le_mul hcard hsum_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
          _ = (Real.sqrt 6 * besselLogL2Const k) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]; field_simp [hXpos.ne']
      nlinarith [sq_nonneg ((∑ n ∈ sLo, ‖c n‖) - Real.sqrt 6 * besselLogL2Const k),
        Finset.sum_nonneg (s := sLo) (f := fun n => ‖c n‖) (fun _ _ => norm_nonneg _),
        mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)) (besselLogL2Const_pos k)]
    have hHi_le : ∑ n ∈ sHi, ‖c n‖ ≤ Real.sqrt 2 * besselLogDerivL2Const k := by
      have hpos_tail : ∀ t : Finset ℤ, (∀ n ∈ t, (M : ℤ) < n) →
          ∑ n ∈ t, ((n : ℝ) ^ 2)⁻¹ ≤ (M : ℝ)⁻¹ := by
        intro t ht
        let f : ℤ → ℕ := fun n => n.toNat - (M + 1)
        have hinj : Set.InjOn f t := fun a ha b hb heq => by
          have ha' := ht a ha; have hb' := ht b hb; dsimp only [f] at heq; omega
        have hterm : ∀ n ∈ t, ((n : ℝ) ^ 2)⁻¹ = (((M + 1 + f n : ℕ) : ℝ) ^ 2)⁻¹ := fun n hn => by
          have hgt := ht n hn
          have hn_eq : (n : ℝ) = ((M + 1 + f n : ℕ) : ℝ) := by
            exact_mod_cast (show n = ((M + 1 + f n : ℕ) : ℤ) by dsimp only [f]; omega)
          rw [hn_eq]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_image (f := fun m : ℕ => (((M + 1 + m : ℕ) : ℝ) ^ 2)⁻¹)
          (fun a ha b hb h => hinj ha hb h)]
        exact (ht_sum.sum_le_tsum (t.image f) (fun _ _ => by positivity)).trans ht_le
      have hinv_sHi : ∑ n ∈ sHi, ((n : ℝ) ^ 2)⁻¹ ≤ 2 * X⁻¹ := by
        let tPos := sHi.filter (fun n : ℤ => (M : ℤ) < n)
        let tNeg := sHi.filter (fun n : ℤ => ¬ (M : ℤ) < n)
        have hsp := (Finset.sum_filter_add_sum_filter_not sHi (fun n : ℤ => (M : ℤ) < n)
          (fun n => ((n : ℝ) ^ 2)⁻¹)).symm
        have h1 : ∑ n ∈ tPos, ((n : ℝ) ^ 2)⁻¹ ≤ (M : ℝ)⁻¹ :=
          hpos_tail tPos (fun n hn => (Finset.mem_filter.mp hn).2)
        have h2 : ∑ n ∈ tNeg, ((n : ℝ) ^ 2)⁻¹ ≤ (M : ℝ)⁻¹ := by
          have hneg_pos : ∀ n ∈ tNeg.image (fun m : ℤ => -m), (M : ℤ) < n := by
            intro n hn
            obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
            have hm1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
            have hm2 := (Finset.mem_filter.mp hm).2
            have : (M : ℤ) < |m| := lt_of_not_ge hm1
            rcases abs_cases m with ⟨habs, _⟩ | ⟨habs, _⟩ <;> omega
          have heq : ∑ n ∈ tNeg, ((n : ℝ) ^ 2)⁻¹ = ∑ n ∈ tNeg.image (fun m : ℤ => -m), ((n : ℝ) ^ 2)⁻¹ := by
            rw [Finset.sum_image (fun _ _ _ _ h => neg_inj.mp h)]
            exact Finset.sum_congr rfl fun n _ => by simp
          rw [heq]; exact hpos_tail _ hneg_pos
        linarith
      have hrew : ∑ n ∈ sHi, ‖c n‖ = ∑ n ∈ sHi, |(n : ℝ)|⁻¹ * (|(n : ℝ)| * ‖c n‖) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hgt : (M : ℤ) < |n| := lt_of_not_ge (Finset.mem_filter.mp hn).2
        have hne : |(n : ℝ)| ≠ 0 := by exact_mod_cast (show (0 : ℤ) < |n| by omega).ne'
        rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq sHi (fun n : ℤ => |(n : ℝ)|⁻¹) (fun n : ℤ => |(n : ℝ)| * ‖c n‖)
      rw [← hrew] at hcs
      have hL1 : ∑ n ∈ sHi, (|(n : ℝ)|⁻¹) ^ 2 = ∑ n ∈ sHi, ((n : ℝ) ^ 2)⁻¹ :=
        Finset.sum_congr rfl fun n _ => by rw [inv_pow, sq_abs]
      have hL2 : ∑ n ∈ sHi, (|(n : ℝ)| * ‖c n‖) ^ 2 = ∑ n ∈ sHi, (n : ℝ) ^ 2 * ‖c n‖ ^ 2 :=
        Finset.sum_congr rfl fun n _ => by rw [mul_pow, sq_abs]
      rw [hL1, hL2] at hcs
      have hsum1_le : ∑ n ∈ sHi, (n : ℝ) ^ 2 * ‖c n‖ ^ 2 ≤ besselLogDerivL2Const k ^ 2 * X :=
        (hsum1.sum_le_tsum sHi (fun _ _ => by positivity)).trans hS1_le
      have hsq : (∑ n ∈ sHi, ‖c n‖) ^ 2 ≤ (Real.sqrt 2 * besselLogDerivL2Const k) ^ 2 := by
        calc (∑ n ∈ sHi, ‖c n‖) ^ 2
            ≤ (∑ n ∈ sHi, ((n : ℝ) ^ 2)⁻¹) * ∑ n ∈ sHi, (n : ℝ) ^ 2 * ‖c n‖ ^ 2 := hcs
          _ ≤ (2 * X⁻¹) * (besselLogDerivL2Const k ^ 2 * X) :=
              mul_le_mul hinv_sHi hsum1_le (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
          _ = (Real.sqrt 2 * besselLogDerivL2Const k) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; field_simp [hXpos.ne']
      nlinarith [sq_nonneg ((∑ n ∈ sHi, ‖c n‖) - Real.sqrt 2 * besselLogDerivL2Const k),
        Finset.sum_nonneg (s := sHi) (f := fun n => ‖c n‖) (fun _ _ => norm_nonneg _),
        mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)) (besselLogDerivL2Const_pos k)]
    unfold besselMellinL1Const; linarith
  have hsummable_norm : Summable (fun n : ℤ => ‖c n‖) := summable_of_sum_le (fun _ => norm_nonneg _) hfin_bound
  have htsum_le : ∑' n : ℤ, ‖c n‖ ≤ besselMellinL1Const k := hsummable_norm.tsum_le_of_sum_le hfin_bound
  refine ⟨hsummable_norm, htsum_le, ?_⟩
  intro p q' hp hq' hlog
  have hpt := has_pointwise_sum_fourier_series_of_summable (f := besselLogCircle k X)
    (Summable.of_norm hsummable_norm)
    ((Real.log (Real.sqrt (p : ℝ) / (X * (q' : ℝ))) : ℝ) : AddCircle (2 * π))
  set s : ℝ := Real.log (Real.sqrt (p : ℝ) / (X * (q' : ℝ)))
  have hs_mem : s ∈ Set.Ioc (-π) (-π + 2 * π) := by
    have ⟨hlo, hhi⟩ := abs_le.mp hlog
    have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
    exact ⟨by linarith, by linarith⟩
  have hval : besselLogCircle k X (s : AddCircle (2 * π)) =
      Complex.besselJ ((k - 1 : ℕ) : ℂ) ((4 * π * Real.sqrt (p : ℝ) / (q' : ℝ) : ℝ) : ℂ) := by
    simp only [besselLogCircle, ContinuousMap.coe_mk, AddCircle.liftIoc_coe_apply hs_mem,
      besselLogLocalized, logBump_eq_one_of_abs_le_one hlog, one_mul]
    have hp_pos : (0 : ℝ) < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hq'_pos : (0 : ℝ) < (q' : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Real.exp_log (div_pos hp_pos (mul_pos hXpos hq'_pos)),
      show 4 * π * X * (Real.sqrt (p : ℝ) / (X * (q' : ℝ))) =
        4 * π * Real.sqrt (p : ℝ) / (q' : ℝ) by field_simp [hXpos.ne', hq'_pos.ne'], ← besselJ_ofReal]
  rw [hval] at hpt
  refine hpt.congr_fun fun n => ?_
  simp only [smul_eq_mul, fourier_coe_apply]
  have hp_pos : (0 : ℝ) < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hq'_pos : (0 : ℝ) < (q' : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_eq : s = Real.log (Real.sqrt (p : ℝ)) - Real.log X - Real.log (q' : ℝ) := by
    simp only [s, Real.log_div hp_pos.ne' (mul_pos hXpos hq'_pos).ne', Real.log_mul hXpos.ne' hq'_pos.ne']; ring
  have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; congr 1; rw [hs_eq]; push_cast; field_simp [hpi_ne]; ring

/-! ## 4. Concrete Non-Vacuity Witnesses -/

/-- **Witness 1 (Uniform Mellin/Fourier `L¹` Constant Positivity & Uniform `X ≥ 1` Bound at `k = 2`):** -/
example :
    0 < besselMellinL1Const 2 ∧
      ∀ (X : ℝ), 1 ≤ X →
        haveI : Fact (0 < 2 * π) := two_pi_pos_fact
        ∑' n : ℤ, ‖fourierCoeff (besselLogCircle 2 X) n‖ ≤ besselMellinL1Const 2 :=
  ⟨besselMellinL1Const_pos 2, fun _ hX => (besselJ_uniform_mellin_l1_separation le_rfl hX).2.1⟩

/-- **Witness 2 (Exact Pointwise Multiplicative Separation of `J_1(4π √2 / 1)` at `k = 2, X = 1`):** -/
example :
    haveI : Fact (0 < 2 * π) := two_pi_pos_fact
    HasSum (fun n : ℤ =>
      (fourierCoeff (besselLogCircle 2 1) n * Complex.exp (-(Complex.I * (n : ℂ) * (Real.log 1 : ℂ)))) *
        Complex.exp (Complex.I * (n : ℂ) * (Real.log (Real.sqrt (2 : ℝ)) : ℂ)) *
        Complex.exp (-(Complex.I * (n : ℂ) * (Real.log (1 : ℝ) : ℂ))))
      (Complex.besselJ ((1 : ℕ) : ℂ) ((4 * π * Real.sqrt (2 : ℝ) / (1 : ℝ) : ℝ) : ℂ)) := by
  have hsq : Real.sqrt 2 ≤ Real.exp 1 :=
    (by rw [Real.sqrt_le_iff]; norm_num : Real.sqrt 2 ≤ 2).trans (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hlog : |Real.log (Real.sqrt (2 : ℝ) / (1 * (1 : ℝ)))| ≤ 1 := by
    rw [one_mul, div_one, abs_of_nonneg (Real.log_nonneg (by rw [Real.le_sqrt zero_le_one (by norm_num)]; norm_num))]
    exact (Real.log_le_log (by positivity) hsq).trans (by rw [Real.log_exp])
  simpa using (besselJ_uniform_mellin_l1_separation (k := 2) le_rfl (X := 1) le_rfl).2.2 2 1 (by omega) (by omega) hlog

end Foundations.LibGL2Gamma1
