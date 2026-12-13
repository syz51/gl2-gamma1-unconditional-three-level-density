/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Foundations.LibGL2Gamma1.ExplicitFormula.Contour

set_option autoImplicit false

namespace Foundations.LibGL2Gamma1.ExplicitFormula

open Complex MeasureTheory Filter Set Finset CongruenceSubgroup Topology
open FormalMath.ModularForms Foundations.LibGL2
open scoped Real BigOperators ComplexConjugate

noncomputable section

/-! ## 1. Explicit `C²` Quintic Hermite Half-Split Cutoff (`[-1/2, 1/2]`) -/

/-- Quintic Hermite polynomial `p(u)` on `[-1/2, 1/2]` transitioning smoothly (`C²`) from `0` to `1`. -/
def halfSplitPoly (u : ℝ) : ℝ :=
  1 / 2 + (15 / 16 : ℝ) * (2 * u) - (5 / 8 : ℝ) * (2 * u) ^ 3 + (3 / 16 : ℝ) * (2 * u) ^ 5

/-- Explicit `C²` cutoff `ψ : ℝ → ℝ`: `0` on `(-∞, -1/2]`, `halfSplitPoly` on `(-1/2, 1/2)`, `1` on `[1/2, ∞)`. -/
def halfSplitCutoff (u : ℝ) : ℝ :=
  if u ≤ -(1 / 2 : ℝ) then 0
  else if u < (1 / 2 : ℝ) then halfSplitPoly u
  else 1

/-- First derivative of `halfSplitCutoff`, globally continuous via `max 0 (1 - (2u)²)`. -/
def halfSplitDeriv (u : ℝ) : ℝ :=
  (15 / 8 : ℝ) * (max 0 (1 - (2 * u) ^ 2)) ^ 2

/-- Second derivative of `halfSplitCutoff`, globally continuous via `max 0 (1 - (2u)²)`. -/
def halfSplitDeriv2 (u : ℝ) : ℝ :=
  -(15 : ℝ) * (2 * u) * max 0 (1 - (2 * u) ^ 2)

lemma halfSplitCutoff_eq_zero_of_le {u : ℝ} (hu : u ≤ -(1 / 2 : ℝ)) : halfSplitCutoff u = 0 := by
  unfold halfSplitCutoff; simp only [hu, ↓reduceIte]

lemma halfSplitCutoff_eq_one_of_ge {u : ℝ} (hu : (1 / 2 : ℝ) ≤ u) : halfSplitCutoff u = 1 := by
  unfold halfSplitCutoff
  have h1 : ¬ u ≤ -(1 / 2 : ℝ) := by linarith
  have h2 : ¬ u < (1 / 2 : ℝ) := by linarith
  simp only [h1, h2, ↓reduceIte]

lemma halfSplitCutoff_zero : halfSplitCutoff 0 = 1 / 2 := by
  unfold halfSplitCutoff halfSplitPoly
  have h1 : ¬ (0 : ℝ) ≤ -(1 / 2 : ℝ) := by norm_num
  have h2 : (0 : ℝ) < (1 / 2 : ℝ) := by norm_num
  simp only [h1, h2, ↓reduceIte]; norm_num

lemma halfSplitCutoff_add_neg (u : ℝ) : halfSplitCutoff u + halfSplitCutoff (-u) = 1 := by
  unfold halfSplitCutoff halfSplitPoly
  split_ifs <;> linarith

private lemma hasDerivAt_halfSplitPoly (u : ℝ) :
    HasDerivAt halfSplitPoly ((15 / 8 : ℝ) * (1 - (2 * u) ^ 2) ^ 2) u := by
  unfold halfSplitPoly
  have h2u : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by
    simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
  have h1 : HasDerivAt (fun x : ℝ => (15 / 16 : ℝ) * (2 * x)) ((15 / 16 : ℝ) * 2) u :=
    h2u.const_mul (15 / 16 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ => (5 / 8 : ℝ) * (2 * x) ^ 3)
      ((5 / 8 : ℝ) * (3 * (2 * u) ^ 2 * 2)) u := by
    simpa [mul_assoc] using (h2u.fun_pow 3).const_mul (5 / 8 : ℝ)
  have h3 : HasDerivAt (fun x : ℝ => (3 / 16 : ℝ) * (2 * x) ^ 5)
      ((3 / 16 : ℝ) * (5 * (2 * u) ^ 4 * 2)) u := by
    simpa [mul_assoc] using (h2u.fun_pow 5).const_mul (3 / 16 : ℝ)
  exact ((((hasDerivAt_const u (1 / 2 : ℝ)).fun_add h1).fun_sub h2).fun_add h3).congr_deriv (by ring)

private lemma hasDerivAt_halfSplitPolyDeriv (u : ℝ) :
    HasDerivAt (fun x : ℝ => (15 / 8 : ℝ) * (1 - (2 * x) ^ 2) ^ 2)
      (-(15 : ℝ) * (2 * u) * (1 - (2 * u) ^ 2)) u := by
  have h2u : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by
    simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
  have hsq : HasDerivAt (fun x : ℝ => 1 - (2 * x) ^ 2) (-(2 * (2 * u) * 2)) u := by
    simpa [mul_assoc] using (hasDerivAt_const u (1 : ℝ)).fun_sub (h2u.fun_pow 2)
  exact ((hsq.fun_pow 2).const_mul (15 / 8 : ℝ)).congr_deriv (by ring)

lemma hasDerivAt_halfSplitCutoff (u : ℝ) : HasDerivAt halfSplitCutoff (halfSplitDeriv u) u := by
  rcases lt_trichotomy u (-(1 / 2 : ℝ)) with hlt | rfl | hgt
  · have hev : halfSplitCutoff =ᶠ[nhds u] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with x hx; exact halfSplitCutoff_eq_zero_of_le (le_of_lt hx)
    have hd0 : halfSplitDeriv u = 0 := by
      have : 1 - (2 * u) ^ 2 ≤ 0 := by nlinarith
      simp [halfSplitDeriv, max_eq_left this]
    rw [hd0]; exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
  · have hd0 : halfSplitDeriv (-(1 / 2 : ℝ)) = 0 := by norm_num [halfSplitDeriv]
    rw [hd0]
    have hL : HasDerivWithinAt halfSplitCutoff 0 (Set.Iic (-(1 / 2 : ℝ))) (-(1 / 2 : ℝ)) :=
      (hasDerivWithinAt_const _ _ (0 : ℝ)).congr (fun x hx => halfSplitCutoff_eq_zero_of_le hx)
        (halfSplitCutoff_eq_zero_of_le le_rfl)
    have hR : HasDerivWithinAt halfSplitCutoff 0 (Set.Ici (-(1 / 2 : ℝ))) (-(1 / 2 : ℝ)) := by
      have hp : HasDerivWithinAt halfSplitPoly 0 (Set.Ici (-(1 / 2 : ℝ))) (-(1 / 2 : ℝ)) := by
        simpa [show (15 / 8 : ℝ) * (1 - (2 * (-(1 / 2 : ℝ))) ^ 2) ^ 2 = 0 by norm_num] using
          (hasDerivAt_halfSplitPoly (-(1 / 2 : ℝ))).hasDerivWithinAt (s := Set.Ici (-(1 / 2 : ℝ)))
      refine hp.congr_of_eventuallyEq ?_ (by rw [halfSplitCutoff_eq_zero_of_le le_rfl]; unfold halfSplitPoly; norm_num)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 1 / 2)),
        self_mem_nhdsWithin] with x hx1 hx2
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hx2) with rfl | hlt'
      · rw [halfSplitCutoff_eq_zero_of_le le_rfl]; unfold halfSplitPoly; norm_num
      · unfold halfSplitCutoff; simp only [not_le.mpr hlt', Set.mem_Iio.mp hx1, ↓reduceIte]
    exact hasDerivWithinAt_univ.mp (by rw [← Set.Iic_union_Ici]; exact hL.union hR)
  · rcases lt_trichotomy u (1 / 2 : ℝ) with hlt2 | rfl | hgt2
    · have hev : halfSplitCutoff =ᶠ[nhds u] halfSplitPoly := by
        filter_upwards [Ioo_mem_nhds hgt hlt2] with x hx
        unfold halfSplitCutoff; simp only [not_le.mpr hx.1, hx.2, ↓reduceIte]
      have hd : halfSplitDeriv u = (15 / 8 : ℝ) * (1 - (2 * u) ^ 2) ^ 2 := by
        have : 0 ≤ 1 - (2 * u) ^ 2 := by nlinarith
        simp [halfSplitDeriv, max_eq_right this]
      rw [hd]; exact (hasDerivAt_halfSplitPoly u).congr_of_eventuallyEq hev
    · have hd0 : halfSplitDeriv (1 / 2 : ℝ) = 0 := by norm_num [halfSplitDeriv]
      rw [hd0]
      have hL : HasDerivWithinAt halfSplitCutoff 0 (Set.Iic (1 / 2 : ℝ)) (1 / 2 : ℝ) := by
        have hp : HasDerivWithinAt halfSplitPoly 0 (Set.Iic (1 / 2 : ℝ)) (1 / 2 : ℝ) := by
          simpa [show (15 / 8 : ℝ) * (1 - (2 * (1 / 2 : ℝ)) ^ 2) ^ 2 = 0 by norm_num] using
            (hasDerivAt_halfSplitPoly (1 / 2 : ℝ)).hasDerivWithinAt (s := Set.Iic (1 / 2 : ℝ))
        refine hp.congr_of_eventuallyEq ?_ (by rw [halfSplitCutoff_eq_one_of_ge le_rfl]; unfold halfSplitPoly; norm_num)
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 1 / 2)),
          self_mem_nhdsWithin] with x hx1 hx2
        rcases eq_or_lt_of_le (Set.mem_Iic.mp hx2) with rfl | hlt'
        · rw [halfSplitCutoff_eq_one_of_ge le_rfl]; unfold halfSplitPoly; norm_num
        · unfold halfSplitCutoff; simp only [not_le.mpr (Set.mem_Ioi.mp hx1), hlt', ↓reduceIte]
      have hR : HasDerivWithinAt halfSplitCutoff 0 (Set.Ici (1 / 2 : ℝ)) (1 / 2 : ℝ) :=
        (hasDerivWithinAt_const _ _ (1 : ℝ)).congr (fun x hx => halfSplitCutoff_eq_one_of_ge hx)
          (halfSplitCutoff_eq_one_of_ge le_rfl)
      exact hasDerivWithinAt_univ.mp (by rw [← Set.Iic_union_Ici]; exact hL.union hR)
    · have hev : halfSplitCutoff =ᶠ[nhds u] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hgt2] with x hx; exact halfSplitCutoff_eq_one_of_ge (le_of_lt hx)
      have hd0 : halfSplitDeriv u = 0 := by
        have : 1 - (2 * u) ^ 2 ≤ 0 := by nlinarith
        simp [halfSplitDeriv, max_eq_left this]
      rw [hd0]; exact (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq hev

lemma hasDerivAt_halfSplitDeriv (u : ℝ) : HasDerivAt halfSplitDeriv (halfSplitDeriv2 u) u := by
  rcases lt_trichotomy u (-(1 / 2 : ℝ)) with hlt | rfl | hgt
  · have hev : halfSplitDeriv =ᶠ[nhds u] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with x hx
      have : 1 - (2 * x) ^ 2 ≤ 0 := by nlinarith [Set.mem_Iio.mp hx]
      simp [halfSplitDeriv, max_eq_left this]
    have hd0 : halfSplitDeriv2 u = 0 := by
      have : 1 - (2 * u) ^ 2 ≤ 0 := by nlinarith
      simp [halfSplitDeriv2, max_eq_left this]
    rw [hd0]; exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
  · have hd0 : halfSplitDeriv2 (-(1 / 2 : ℝ)) = 0 := by norm_num [halfSplitDeriv2]
    rw [hd0]
    have hL : HasDerivWithinAt halfSplitDeriv 0 (Set.Iic (-(1 / 2 : ℝ))) (-(1 / 2 : ℝ)) :=
      (hasDerivWithinAt_const _ _ (0 : ℝ)).congr (fun x hx => by
        have : 1 - (2 * x) ^ 2 ≤ 0 := by nlinarith [Set.mem_Iic.mp hx]
        simp [halfSplitDeriv, max_eq_left this]) (by norm_num [halfSplitDeriv])
    have hR : HasDerivWithinAt halfSplitDeriv 0 (Set.Ici (-(1 / 2 : ℝ))) (-(1 / 2 : ℝ)) := by
      have hp := (hasDerivAt_halfSplitPolyDeriv (-(1 / 2 : ℝ))).hasDerivWithinAt (s := Set.Ici (-(1 / 2 : ℝ)))
      have hp0 : -(15 : ℝ) * (2 * (-(1 / 2 : ℝ))) * (1 - (2 * (-(1 / 2 : ℝ))) ^ 2) = 0 := by norm_num
      rw [hp0] at hp
      refine hp.congr_of_eventuallyEq ?_ (by norm_num [halfSplitDeriv])
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 1 / 2)),
        self_mem_nhdsWithin] with x hx1 hx2
      have : 0 ≤ 1 - (2 * x) ^ 2 := by nlinarith [Set.mem_Iio.mp hx1, Set.mem_Ici.mp hx2]
      simp [halfSplitDeriv, max_eq_right this]
    exact hasDerivWithinAt_univ.mp (by rw [← Set.Iic_union_Ici]; exact hL.union hR)
  · rcases lt_trichotomy u (1 / 2 : ℝ) with hlt2 | rfl | hgt2
    · have hev : halfSplitDeriv =ᶠ[nhds u] fun x => (15 / 8 : ℝ) * (1 - (2 * x) ^ 2) ^ 2 := by
        filter_upwards [Ioo_mem_nhds hgt hlt2] with x hx
        have : 0 ≤ 1 - (2 * x) ^ 2 := by nlinarith [hx.1, hx.2]
        simp [halfSplitDeriv, max_eq_right this]
      have hd : halfSplitDeriv2 u = -(15 : ℝ) * (2 * u) * (1 - (2 * u) ^ 2) := by
        have : 0 ≤ 1 - (2 * u) ^ 2 := by nlinarith
        simp [halfSplitDeriv2, max_eq_right this]
      rw [hd]; exact (hasDerivAt_halfSplitPolyDeriv u).congr_of_eventuallyEq hev
    · have hd0 : halfSplitDeriv2 (1 / 2 : ℝ) = 0 := by norm_num [halfSplitDeriv2]
      rw [hd0]
      have hL : HasDerivWithinAt halfSplitDeriv 0 (Set.Iic (1 / 2 : ℝ)) (1 / 2 : ℝ) := by
        have hp := (hasDerivAt_halfSplitPolyDeriv (1 / 2 : ℝ)).hasDerivWithinAt (s := Set.Iic (1 / 2 : ℝ))
        have hp0 : -(15 : ℝ) * (2 * (1 / 2 : ℝ)) * (1 - (2 * (1 / 2 : ℝ)) ^ 2) = 0 := by norm_num
        rw [hp0] at hp
        refine hp.congr_of_eventuallyEq ?_ (by norm_num [halfSplitDeriv])
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 1 / 2)),
          self_mem_nhdsWithin] with x hx1 hx2
        have : 0 ≤ 1 - (2 * x) ^ 2 := by nlinarith [Set.mem_Ioi.mp hx1, Set.mem_Iic.mp hx2]
        simp [halfSplitDeriv, max_eq_right this]
      have hR : HasDerivWithinAt halfSplitDeriv 0 (Set.Ici (1 / 2 : ℝ)) (1 / 2 : ℝ) :=
        (hasDerivWithinAt_const _ _ (0 : ℝ)).congr (fun x hx => by
          have : 1 - (2 * x) ^ 2 ≤ 0 := by nlinarith [Set.mem_Ici.mp hx]
          simp [halfSplitDeriv, max_eq_left this]) (by norm_num [halfSplitDeriv])
      exact hasDerivWithinAt_univ.mp (by rw [← Set.Iic_union_Ici]; exact hL.union hR)
    · have hev : halfSplitDeriv =ᶠ[nhds u] fun _ => (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hgt2] with x hx
        have : 1 - (2 * x) ^ 2 ≤ 0 := by nlinarith [Set.mem_Ioi.mp hx]
        simp [halfSplitDeriv, max_eq_left this]
      have hd0 : halfSplitDeriv2 u = 0 := by
        have : 1 - (2 * u) ^ 2 ≤ 0 := by nlinarith
        simp [halfSplitDeriv2, max_eq_left this]
      rw [hd0]; exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev

theorem contDiff_halfSplitCutoff : ContDiff ℝ 2 halfSplitCutoff := by
  have hd1 : deriv halfSplitCutoff = halfSplitDeriv := funext fun u => (hasDerivAt_halfSplitCutoff u).deriv
  have hd2 : deriv halfSplitDeriv = halfSplitDeriv2 := funext fun u => (hasDerivAt_halfSplitDeriv u).deriv
  have hc2 : Continuous halfSplitDeriv2 := by unfold halfSplitDeriv2; fun_prop
  have hcd1 : ContDiff ℝ 1 halfSplitDeriv :=
    contDiff_one_iff_deriv.mpr ⟨fun u => (hasDerivAt_halfSplitDeriv u).differentiableAt, hd2 ▸ hc2⟩
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl, contDiff_succ_iff_deriv]
  exact ⟨fun u => (hasDerivAt_halfSplitCutoff u).differentiableAt, by simp, hd1 ▸ hcd1⟩

/-! ## 2. Single-Sided Half-Split Test Function & Full Even Real-Valued Identity -/

/-- Half-split test function `k_+(u) = ψ(u) · k_test(u)` (`= k_test(u)` for `u ≥ 1/2`, `= 0` for `u ≤ -1/2`). -/
def halfSplitTest (k_test : ℝ → ℂ) (u : ℝ) : ℂ :=
  (halfSplitCutoff u : ℂ) * k_test u

lemma contDiff_halfSplitTest {k_test : ℝ → ℂ} (hk2 : ContDiff ℝ 2 k_test) :
    ContDiff ℝ 2 (halfSplitTest k_test) :=
  (Complex.ofRealCLM.contDiff.comp contDiff_halfSplitCutoff).mul hk2

lemma hasCompactSupport_halfSplitTest {k_test : ℝ → ℂ} (hkc : HasCompactSupport k_test) :
    HasCompactSupport (halfSplitTest k_test) :=
  hkc.mul_left

lemma halfSplitTest_zero (k_test : ℝ → ℂ) : halfSplitTest k_test 0 = (1 / 2 : ℂ) * k_test 0 := by
  simp [halfSplitTest, halfSplitCutoff_zero]

lemma halfSplitTest_log_nat (k_test : ℝ → ℂ) {n : ℕ} (hn : 2 ≤ n) :
    halfSplitTest k_test (Real.log n) = k_test (Real.log n) := by
  have hlog : (1 / 2 : ℝ) ≤ Real.log n :=
    le_trans (show (1 / 2 : ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
      (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  simp [halfSplitTest, halfSplitCutoff_eq_one_of_ge hlog]

lemma halfSplitTest_neg_log_nat (k_test : ℝ → ℂ) {n : ℕ} (hn : 2 ≤ n) :
    halfSplitTest k_test (-Real.log n) = 0 := by
  have hlog : -Real.log n ≤ -(1 / 2 : ℝ) := by
    have : (1 / 2 : ℝ) ≤ Real.log n :=
      le_trans (show (1 / 2 : ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
        (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
    linarith
  simp [halfSplitTest, halfSplitCutoff_eq_zero_of_le hlog]

/-- **Single-Sided Zero-Deligne Nebentypus Weil Explicit Formula (`nebentypus_weil_explicit_formula_halfSplit`):**
Evaluating `nebentypus_weil_explicit_formula` on `k_+ = halfSplitTest k_test` eliminates the dual
`f̄` prime-power sum identically (because `Λ_{f̄,χ⁻¹}(0) = Λ_{f̄,χ⁻¹}(1) = 0` and `k_+(-log n) = 0` for `n ≥ 2`)! -/
theorem nebentypus_weil_explicit_formula_halfSplit {q : ℕ} [NeZero q] {k : ℤ} (hk : 2 ≤ k)
    {χ : DirichletCharacter ℂ q} {f : nebentypusSubmodule q k χ}
    (hf : IsNebentypusHeckeNewform q k χ f)
    {k_test : ℝ → ℂ} (hk2 : ContDiff ℝ 2 k_test) (hkc : HasCompactSupport k_test) :
    ∑' ρ : Gamma1ZeroCarrier q (by omega) f.1,
        (analyticOrderNatAt (completedLStdGamma1 q (by omega) f.1) ρ.1 : ℂ) *
          Zeta23.WeilEF.Hfn (halfSplitTest k_test) ρ.1 =
      archTermGamma1 q k (halfSplitTest k_test) -
      ∑' n : ℕ, (gl2VonMangoldtChi q χ f.1 n / (Real.sqrt n : ℂ)) * k_test (Real.log n) := by
  have h := nebentypus_weil_explicit_formula hk hf (contDiff_halfSplitTest hk2) (hasCompactSupport_halfSplitTest hkc)
  have hS1 : (∑' n : ℕ, (gl2VonMangoldtChi q χ f.1 n / (Real.sqrt n : ℂ)) *
        halfSplitTest k_test (Real.log n)) =
      ∑' n : ℕ, (gl2VonMangoldtChi q χ f.1 n / (Real.sqrt n : ℂ)) * k_test (Real.log n) := by
    refine tsum_congr fun n => ?_
    by_cases hn : 2 ≤ n
    · rw [halfSplitTest_log_nat k_test hn]
    · have h0 : gl2VonMangoldtChi q χ f.1 n = 0 := by
        interval_cases n <;> simp [gl2VonMangoldtChi, not_isPrimePow_zero, not_isPrimePow_one]
      simp [h0]
  have hS2 : (∑' n : ℕ, (gl2VonMangoldtChi q χ⁻¹ (conjNebentypus f).1 n / (Real.sqrt n : ℂ)) *
        halfSplitTest k_test (-Real.log n)) = 0 := by
    have hfun : (fun n : ℕ => (gl2VonMangoldtChi q χ⁻¹ (conjNebentypus f).1 n / (Real.sqrt n : ℂ)) *
        halfSplitTest k_test (-Real.log n)) = fun _ => 0 := funext fun n => by
      by_cases hn : 2 ≤ n
      · simp [halfSplitTest_neg_log_nat k_test hn]
      · have h0 : gl2VonMangoldtChi q χ⁻¹ (conjNebentypus f).1 n = 0 := by
          interval_cases n <;> simp [gl2VonMangoldtChi, not_isPrimePow_zero, not_isPrimePow_one]
        simp [h0]
    rw [hfun, tsum_zero]
  rw [h, hS1, hS2, sub_zero]

/-- Reflection invariance of `archTermGamma1`: `archTermGamma1 q k (fun u => g (-u)) = archTermGamma1 q k g`. -/
lemma archTermGamma1_neg (q : ℕ) (k : ℤ) (g : ℝ → ℂ) :
    archTermGamma1 q k (fun u => g (-u)) = archTermGamma1 q k g := by
  unfold archTermGamma1
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have hm1 := Zeta23.WeilEF.Hfn_mirror g (5 / 2) t
  have hm2 := Zeta23.WeilEF.Hfn_mirror (fun u => g (-u)) (5 / 2) t
  have h1 : (1 : ℂ) - ((5 / 2 : ℝ) : ℂ) - (t : ℂ) * Complex.I = (-3 / 2 : ℂ) - (t : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : ((5 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I = (5 / 2 : ℂ) + (t : ℂ) * Complex.I := by push_cast; rfl
  rw [h1, h2] at hm1 hm2
  have hm2' : Zeta23.WeilEF.Hfn (fun u => g (-u)) ((-3 / 2 : ℂ) - (t : ℂ) * Complex.I) =
      Zeta23.WeilEF.Hfn g ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
    simpa only [neg_neg] using hm2
  dsimp only
  rw [← hm1, hm2', add_comm]

/-- For every even `k_test ∈ C_c²(ℝ)`, `archTermGamma1 q k k_test = 2 * archTermGamma1 q k (halfSplitTest k_test)`. -/
lemma archTermGamma1_even_eq_two_mul_halfSplit {q : ℕ} [NeZero q] {k : ℤ} (hk : 2 ≤ k)
    {k_test : ℝ → ℂ} (hk2 : ContDiff ℝ 2 k_test) (hkc : HasCompactSupport k_test)
    (heven : ∀ u : ℝ, k_test (-u) = k_test u) :
    archTermGamma1 q k k_test = 2 * archTermGamma1 q k (halfSplitTest k_test) := by
  set kp := halfSplitTest k_test
  set km : ℝ → ℂ := fun u => kp (-u)
  have hsplit : ∀ u, k_test u = kp u + km u := fun u => by
    simp only [kp, km, halfSplitTest, heven u, ← add_mul, ← Complex.ofReal_add,
      halfSplitCutoff_add_neg, Complex.ofReal_one, one_mul]
  have hHadd : ∀ s : ℂ, Zeta23.WeilEF.Hfn k_test s = Zeta23.WeilEF.Hfn kp s + Zeta23.WeilEF.Hfn km s := fun s => by
    have hkp2 := contDiff_halfSplitTest hk2
    have hkpc := hasCompactSupport_halfSplitTest hkc
    have hkm2 : ContDiff ℝ 2 km := hkp2.comp contDiff_neg
    have hkmc : HasCompactSupport km := hkpc.comp_homeomorph (Homeomorph.neg ℝ)
    have hi1 : Integrable (fun u : ℝ => kp u * Complex.exp (Complex.I * ((s - 1 / 2) / Complex.I) * u)) :=
      ((hkp2.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport hkpc.mul_right)
    have hi2 : Integrable (fun u : ℝ => km u * Complex.exp (Complex.I * ((s - 1 / 2) / Complex.I) * u)) :=
      ((hkm2.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport hkmc.mul_right)
    simp only [Zeta23.WeilEF.Hfn, Zeta23.paperFT]
    rw [← integral_add hi1 hi2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only; rw [hsplit u]; ring
  have hint1 : Integrable (fun t : ℝ =>
      (Zeta23.WeilEF.Hfn kp ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) +
        Zeta23.WeilEF.Hfn kp ((-3 / 2 : ℂ) - (t : ℂ) * Complex.I)) *
      logDeriv (gl2GammaFactor q k) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I)) :=
    integrable_Hfn_mul_logDeriv_gl2GammaFactor_wide (q := q) hk
      (contDiff_halfSplitTest hk2) (hasCompactSupport_halfSplitTest hkc)
  have hint2 : Integrable (fun t : ℝ =>
      (Zeta23.WeilEF.Hfn km ((5 / 2 : ℂ) + (t : ℂ) * Complex.I) +
        Zeta23.WeilEF.Hfn km ((-3 / 2 : ℂ) - (t : ℂ) * Complex.I)) *
      logDeriv (gl2GammaFactor q k) ((5 / 2 : ℂ) + (t : ℂ) * Complex.I)) :=
    integrable_Hfn_mul_logDeriv_gl2GammaFactor_wide (q := q) hk
      ((contDiff_halfSplitTest hk2).comp contDiff_neg)
      ((hasCompactSupport_halfSplitTest hkc).comp_homeomorph (Homeomorph.neg ℝ))
  have hsum : archTermGamma1 q k k_test = archTermGamma1 q k kp + archTermGamma1 q k km := by
    unfold archTermGamma1
    rw [← mul_add, ← integral_add hint1 hint2]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only; rw [hHadd, hHadd]; ring
  rw [hsum, archTermGamma1_neg q k kp]; ring

/-- **Full Even Real-Valued One-Level Split Identity (`nebentypus_weil_explicit_formula_even_real`):**
For any even real-valued `k_test ∈ C_c²(ℝ)`, the FULL centered one-level density is EXACTLY the sum
of the half-split density and its complex conjugate:
`Z(k_test, f) - arch(Q, k_test) = (Z_+(f) - arch(Q, k_+)) + conj (Z_+(f) - arch(Q, k_+))`! -/
theorem nebentypus_weil_explicit_formula_even_real {q Q : ℕ} [NeZero q] [NeZero Q] {k : ℤ} (hk : 2 ≤ k)
    {χ : DirichletCharacter ℂ q} {f : nebentypusSubmodule q k χ}
    (hf : IsNebentypusHeckeNewform q k χ f)
    {k_test : ℝ → ℂ} (hk2 : ContDiff ℝ 2 k_test) (hkc : HasCompactSupport k_test)
    (heven : ∀ u : ℝ, k_test (-u) = k_test u) (hreal : ∀ u : ℝ, conj (k_test u) = k_test u) :
    (∑' ρ : Gamma1ZeroCarrier q (by omega) f.1,
        (analyticOrderNatAt (completedLStdGamma1 q (by omega) f.1) ρ.1 : ℂ) * Zeta23.WeilEF.Hfn k_test ρ.1) -
        archTermGamma1 Q k k_test =
      ((∑' ρ : Gamma1ZeroCarrier q (by omega) f.1,
          (analyticOrderNatAt (completedLStdGamma1 q (by omega) f.1) ρ.1 : ℂ) *
            Zeta23.WeilEF.Hfn (halfSplitTest k_test) ρ.1) - archTermGamma1 Q k (halfSplitTest k_test)) +
      conj ((∑' ρ : Gamma1ZeroCarrier q (by omega) f.1,
          (analyticOrderNatAt (completedLStdGamma1 q (by omega) f.1) ρ.1 : ℂ) *
            Zeta23.WeilEF.Hfn (halfSplitTest k_test) ρ.1) - archTermGamma1 Q k (halfSplitTest k_test)) := by
  have hfull := nebentypus_weil_explicit_formula hk hf hk2 hkc
  have hhalf := nebentypus_weil_explicit_formula_halfSplit hk hf hk2 hkc
  have harch_full := archTermGamma1_sub_eq (q := q) (Q := Q) hk hk2 hkc
  have harch_half := archTermGamma1_sub_eq (q := q) (Q := Q) hk
    (contDiff_halfSplitTest hk2) (hasCompactSupport_halfSplitTest hkc)
  have hS_conj : (∑' n : ℕ, (gl2VonMangoldtChi q χ⁻¹ (conjNebentypus f).1 n / (Real.sqrt n : ℂ)) *
        k_test (-Real.log n)) =
      conj (∑' n : ℕ, (gl2VonMangoldtChi q χ f.1 n / (Real.sqrt n : ℂ)) * k_test (Real.log n)) := by
    rw [Complex.conj_tsum]
    refine tsum_congr fun n => ?_
    rw [heven (Real.log n), map_mul, map_div₀, Complex.conj_ofReal, hreal (Real.log n)]
    change (gl2VonMangoldtChi q χ⁻¹ (conjCuspFormGamma1 f.1) n / (Real.sqrt n : ℂ)) * k_test (Real.log n) = _
    rw [gl2VonMangoldtChi_conj]
  have hLHS : (∑' ρ : Gamma1ZeroCarrier q (by omega) f.1,
        (analyticOrderNatAt (completedLStdGamma1 q (by omega) f.1) ρ.1 : ℂ) * Zeta23.WeilEF.Hfn k_test ρ.1) -
        archTermGamma1 Q k k_test =
      ((Real.log ((q : ℝ) / (Q : ℝ)) : ℝ) : ℂ) * k_test 0 -
        (∑' n : ℕ, (gl2VonMangoldtChi q χ f.1 n / (Real.sqrt n : ℂ)) * k_test (Real.log n)) -
        conj (∑' n : ℕ, (gl2VonMangoldtChi q χ f.1 n / (Real.sqrt n : ℂ)) * k_test (Real.log n)) := by
    rw [hfull, hS_conj]; linear_combination harch_full
  have hHalf_sub : (∑' ρ : Gamma1ZeroCarrier q (by omega) f.1,
        (analyticOrderNatAt (completedLStdGamma1 q (by omega) f.1) ρ.1 : ℂ) *
          Zeta23.WeilEF.Hfn (halfSplitTest k_test) ρ.1) - archTermGamma1 Q k (halfSplitTest k_test) =
      ((Real.log ((q : ℝ) / (Q : ℝ)) : ℝ) : ℂ) * ((1 / 2 : ℂ) * k_test 0) -
        (∑' n : ℕ, (gl2VonMangoldtChi q χ f.1 n / (Real.sqrt n : ℂ)) * k_test (Real.log n)) := by
    rw [hhalf, ← halfSplitTest_zero]; linear_combination harch_half
  rw [hLHS, hHalf_sub, map_sub, map_mul, map_mul, Complex.conj_ofReal, hreal 0,
    show conj (1 / 2 : ℂ) = (1 / 2 : ℂ) by rw [map_div₀, map_one, map_ofNat]]
  ring

/-! ## 3. Explicit Nonzero Even `C_c²(ℝ)` Bump Function (`quinticBump`) & Concrete Witness -/

/-- Explicit nonzero even real-valued `C_c²(ℝ)` bump function: `ψ(u + 1) · ψ(-u + 1)`,
supported in `[-3/2, 3/2]` with `quinticBump 0 = 1 ≠ 0`. -/
def quinticBumpReal (u : ℝ) : ℝ := halfSplitCutoff (u + 1) * halfSplitCutoff (-u + 1)
def quinticBump (u : ℝ) : ℂ := (quinticBumpReal u : ℂ)

lemma quinticBump_zero : quinticBump 0 = 1 := by
  simp [quinticBump, quinticBumpReal, halfSplitCutoff_eq_one_of_ge (by norm_num : (1 / 2 : ℝ) ≤ 1)]

lemma quinticBump_even (u : ℝ) : quinticBump (-u) = quinticBump u := by
  simp [quinticBump, quinticBumpReal, mul_comm]

lemma quinticBump_real (u : ℝ) : conj (quinticBump u) = quinticBump u := Complex.conj_ofReal _

lemma hasCompactSupport_quinticBump : HasCompactSupport quinticBump :=
  HasCompactSupport.of_support_subset_isCompact (K := Set.Icc (-(3 / 2) : ℝ) (3 / 2)) isCompact_Icc fun u hu => by
    rw [Function.mem_support] at hu
    by_contra hnot
    simp only [Set.mem_Icc, not_and_or, not_le] at hnot
    rcases hnot with h | h
    · exact hu (by simp [quinticBump, quinticBumpReal,
        halfSplitCutoff_eq_zero_of_le (by linarith : u + 1 ≤ -(1 / 2 : ℝ))])
    · exact hu (by simp [quinticBump, quinticBumpReal,
        halfSplitCutoff_eq_zero_of_le (by linarith : -u + 1 ≤ -(1 / 2 : ℝ))])

lemma contDiff_quinticBump : ContDiff ℝ 2 quinticBump := by
  have h1 : ContDiff ℝ 2 (fun u : ℝ => halfSplitCutoff (u + 1)) :=
    contDiff_halfSplitCutoff.comp (contDiff_id.add contDiff_const)
  have h2 : ContDiff ℝ 2 (fun u : ℝ => halfSplitCutoff (-u + 1)) :=
    contDiff_halfSplitCutoff.comp (contDiff_neg.add contDiff_const)
  exact Complex.ofRealCLM.contDiff.comp (h1.mul h2)

/-- Witness: single-sided half-split explicit formula AND nonzero level shift `log 5` instantiate
on `Δ ∈ S₁₂(Γ₁(1), 1)` and `q = 5, Q = 1, k = 3` with the NONZERO even `C_c²(ℝ)` bump function
`quinticBump` (`quinticBump 0 = 1 ≠ 0`) and ZERO Deligne! -/
example :
    quinticBump 0 = 1 ∧
    (archTermGamma1 5 3 quinticBump - archTermGamma1 1 3 quinticBump = ((Real.log 5 : ℝ) : ℂ)) ∧
    ∑' ρ : Gamma1ZeroCarrier 1 (by decide : (0 : ℤ) < 12) discriminantNebentypus.1,
        (analyticOrderNatAt (completedLStdGamma1 1 (by decide) discriminantNebentypus.1) ρ.1 : ℂ) *
          Zeta23.WeilEF.Hfn (halfSplitTest quinticBump) ρ.1 =
      archTermGamma1 1 12 (halfSplitTest quinticBump) -
      ∑' n : ℕ, (gl2VonMangoldtChi 1 1 discriminantNebentypus.1 n / (Real.sqrt n : ℂ)) *
        quinticBump (Real.log n) := by
  have hshift := archTermGamma1_sub_eq (q := 5) (Q := 1) (k := 3) (by decide)
    contDiff_quinticBump hasCompactSupport_quinticBump
  exact ⟨quinticBump_zero, by simpa [quinticBump_zero] using hshift,
    nebentypus_weil_explicit_formula_halfSplit (q := 1) (k := 12) (f := discriminantNebentypus)
      (by decide) isNebentypusHeckeNewform_discriminantGamma1 contDiff_quinticBump hasCompactSupport_quinticBump⟩

end

end Foundations.LibGL2Gamma1.ExplicitFormula
