/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Foundations.LibGL2.Weight2Petersson.BruhatIntegralS

/-!
# Twice-Integrated-by-Parts Uniform Bounds for the Hecke `s`-Regularized Bruhat Integral

Proves uniform-in-`s` `O((1 + B²)^{-1})` bounds on `bruhatIntegralS y s A B` for `-1/4 ≤ s.re` and
`‖s‖ ≤ R`, decomposed into the `A = 0` main term `bruhatIntegralS y s 0 B` and the `O(A)` remainder
`bruhatIntegralS y s A B - bruhatIntegralS y s 0 B` (using the general twice-IBP oscillation lemma
`norm_integral_exp_osc_le_ibp2` from `BruhatIntegralS.lean`).

* `norm_bruhatIntegralS_zero_A_le` & `norm_bruhatIntegralS_zero_A_ibp_le`: uniform `L¹` and
  twice-IBP `O(B^{-2})` bounds at `A = 0`.
* `norm_bruhatIntegralS_rem_le` & `norm_bruhatIntegralS_rem_ibp_le`: uniform `O(A)` and
  twice-IBP `O(A B^{-2})` bounds on `bruhatIntegralS y s A B - bruhatIntegralS y s 0 B`.
-/

set_option autoImplicit false

namespace Foundations.LibGL2.Weight2Petersson

open Complex Real MeasureTheory Set Filter Topology
open Foundations.LibGL2
open scoped Real BigOperators

/-- Helper: `u ↦ (u² + y²)^(-p)` tends to `0` at `±∞` when `0 < p`. -/
private lemma tendsto_sq_add_rpow_neg_zero {y p : ℝ} (hp : 0 < p) :
    Tendsto (fun u : ℝ => (u ^ 2 + y ^ 2) ^ (-p)) atTop (𝓝 0) ∧
    Tendsto (fun u : ℝ => (u ^ 2 + y ^ 2) ^ (-p)) atBot (𝓝 0) := by
  have htop : Tendsto (fun u : ℝ => u ^ 2 + y ^ 2) atTop atTop :=
    Filter.Tendsto.atTop_add (tendsto_pow_atTop (by norm_num : 2 ≠ 0)) tendsto_const_nhds
  have hbot : Tendsto (fun u : ℝ => u ^ 2 + y ^ 2) atBot atTop := by
    have : (fun u : ℝ => u ^ 2 + y ^ 2) = (fun u : ℝ => (-u) ^ 2 + y ^ 2) := by ext u; simp
    rw [this]; exact htop.comp tendsto_neg_atBot_atTop
  exact ⟨(tendsto_rpow_neg_atTop hp).comp htop, (tendsto_rpow_neg_atTop hp).comp hbot⟩

private noncomputable def baseF0 (y : ℝ) (s : ℂ) (u : ℝ) : ℂ :=
  ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(2 : ℤ)) * (((u ^ 2 + y ^ 2 : ℝ) : ℂ) ^ (-s))

private noncomputable def baseF1 (y : ℝ) (s : ℂ) (u : ℝ) : ℂ :=
  -(2 : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(3 : ℤ)) * (((u ^ 2 + y ^ 2 : ℝ) : ℂ) ^ (-s)) +
    ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(2 : ℤ)) *
      (-(2 : ℂ) * s * (u : ℂ) * (((u ^ 2 + y ^ 2 : ℝ) : ℂ) ^ (-s - 1)))

private noncomputable def baseF2 (y : ℝ) (s : ℂ) (u : ℝ) : ℂ :=
  (6 : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(4 : ℤ)) * (((u ^ 2 + y ^ 2 : ℝ) : ℂ) ^ (-s)) +
    (2 : ℂ) * (-(2 : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(3 : ℤ))) *
      (-(2 : ℂ) * s * (u : ℂ) * (((u ^ 2 + y ^ 2 : ℝ) : ℂ) ^ (-s - 1))) +
    ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(2 : ℤ)) *
      (-(2 : ℂ) * s * (((u ^ 2 + y ^ 2 : ℝ) : ℂ) ^ (-s - 1)) +
        (4 : ℂ) * s * (s + 1) * ((u : ℂ) ^ 2) * (((u ^ 2 + y ^ 2 : ℝ) : ℂ) ^ (-s - 2)))

private lemma hasDerivAt_sq_add_cpow {y : ℝ} (hy : 0 < y) (w : ℂ) (u : ℝ) :
    HasDerivAt (fun x : ℝ => (((x ^ 2 + y ^ 2 : ℝ) : ℂ) ^ w))
      (2 * w * (u : ℂ) * (((u ^ 2 + y ^ 2 : ℝ) : ℂ) ^ (w - 1))) u := by
  have hpos : ∀ x : ℝ, 0 < x ^ 2 + y ^ 2 := fun x => by positivity
  have hlog : HasDerivAt (fun x : ℝ => Real.log (x ^ 2 + y ^ 2)) (2 * u / (u ^ 2 + y ^ 2)) u := by
    have hr : HasDerivAt (fun x : ℝ => x ^ 2 + y ^ 2) (2 * u) u := by
      simpa using ((hasDerivAt_pow 2 u).add_const (y ^ 2))
    exact hr.log (hpos u).ne'
  have hexp : HasDerivAt (fun x : ℝ => Complex.exp (w * ((Real.log (x ^ 2 + y ^ 2) : ℝ) : ℂ)))
      (Complex.exp (w * ((Real.log (u ^ 2 + y ^ 2) : ℝ) : ℂ)) *
        (w * (((2 * u / (u ^ 2 + y ^ 2) : ℝ) : ℂ)))) u :=
    (hlog.ofReal_comp.const_mul w).cexp
  have hfn : (fun x : ℝ => Complex.exp (w * ((Real.log (x ^ 2 + y ^ 2) : ℝ) : ℂ))) =
      (fun x : ℝ => (((x ^ 2 + y ^ 2 : ℝ) : ℂ) ^ w)) := by
    ext x
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (hpos x).ne'),
      ← Complex.ofReal_log (hpos x).le, mul_comm]
  have hd : Complex.exp (w * ((Real.log (u ^ 2 + y ^ 2) : ℝ) : ℂ)) *
      (w * (((2 * u / (u ^ 2 + y ^ 2) : ℝ) : ℂ))) =
      2 * w * (u : ℂ) * (((u ^ 2 + y ^ 2 : ℝ) : ℂ) ^ (w - 1)) := by
    have hne : ((u ^ 2 + y ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos u).ne'
    have hcp : Complex.exp (w * ((Real.log (u ^ 2 + y ^ 2) : ℝ) : ℂ)) = ((u ^ 2 + y ^ 2 : ℝ) : ℂ) ^ w := by
      rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log (hpos u).le, mul_comm]
    rw [hcp, Complex.cpow_sub _ _ hne, Complex.cpow_one]
    push_cast; field_simp [hne]
  rwa [hfn, hd] at hexp

private lemma hasDerivAt_add_mul_I_neg_pow {y : ℝ} (hy : 0 < y) (k : ℕ) (u : ℝ) :
    HasDerivAt (fun x : ℝ => ((x : ℂ) + (y : ℂ) * Complex.I) ^ (-(k : ℤ)))
      ((-(k : ℤ) : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(k : ℤ) - 1)) u := by
  have hne : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * Complex.I ≠ 0 := add_mul_I_ne_zero hy
  have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) + (y : ℂ) * Complex.I) 1 u := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).add_const ((y : ℂ) * Complex.I)
  have hinv := (h1.pow k).inv (pow_ne_zero k (hne u))
  have hfn : (fun x : ℝ => (((x : ℂ) + (y : ℂ) * Complex.I) ^ k)⁻¹) =
      (fun x : ℝ => ((x : ℂ) + (y : ℂ) * Complex.I) ^ (-(k : ℤ))) := by
    ext x; rw [zpow_neg, zpow_natCast]
  have hd : -((k : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I) ^ (k - 1) * 1) /
      (((u : ℂ) + (y : ℂ) * Complex.I) ^ k) ^ 2 =
      ((-(k : ℤ) : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(k : ℤ) - 1)) := by
    cases k with
    | zero => simp
    | succ m =>
      have hu := hne u
      rw [show -((m + 1 : ℕ) : ℤ) - 1 = -((m + 2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
      push_cast; field_simp [hu]; ring
  have hinv' : HasDerivAt (fun x : ℝ => (((x : ℂ) + (y : ℂ) * Complex.I) ^ k)⁻¹)
      (-((k : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I) ^ (k - 1) * 1) /
        (((u : ℂ) + (y : ℂ) * Complex.I) ^ k) ^ 2) u := hinv
  rwa [hfn, hd] at hinv'

private lemma hasDerivAt_baseF0 {y : ℝ} (hy : 0 < y) (s : ℂ) (u : ℝ) :
    HasDerivAt (baseF0 y s) (baseF1 y s u) u := by
  have h := (hasDerivAt_add_mul_I_neg_pow hy 2 u).mul (hasDerivAt_sq_add_cpow hy (-s) u)
  have heq : ((-(2 : ℤ) : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(2 : ℤ) - 1)) *
        (((u ^ 2 + y ^ 2 : ℝ) : ℂ) ^ (-s)) +
      ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(2 : ℤ)) *
        (2 * (-s) * (u : ℂ) * (((u ^ 2 + y ^ 2 : ℝ) : ℂ) ^ (-s - 1))) = baseF1 y s u := by
    unfold baseF1; norm_num
  rw [← heq]; exact h

private lemma hasDerivAt_baseF1 {y : ℝ} (hy : 0 < y) (s : ℂ) (u : ℝ) :
    HasDerivAt (baseF1 y s) (baseF2 y s u) u := by
  have hA := ((hasDerivAt_add_mul_I_neg_pow hy 3 u).const_mul (-(2 : ℂ))).mul
    (hasDerivAt_sq_add_cpow hy (-s) u)
  have hB2 := (((hasDerivAt_id u).ofReal_comp).const_mul (-(2 : ℂ) * s)).mul
    (hasDerivAt_sq_add_cpow hy (-s - 1) u)
  have hB := (hasDerivAt_add_mul_I_neg_pow hy 2 u).mul hB2
  have hsum := hA.add hB
  have h2 : (-s - 1 - 1 : ℂ) = -s - 2 := by ring
  have heq : (-(2 : ℂ) * ((-(3 : ℤ) : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(3 : ℤ) - 1)) *
          (((u ^ 2 + y ^ 2 : ℝ) : ℂ) ^ (-s)) +
        -(2 : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(3 : ℤ)) *
          (2 * (-s) * (u : ℂ) * (((u ^ 2 + y ^ 2 : ℝ) : ℂ) ^ (-s - 1)))) +
      ((-(2 : ℤ) : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(2 : ℤ) - 1) *
          (-(2 : ℂ) * s * (u : ℂ) * (((u ^ 2 + y ^ 2 : ℝ) : ℂ) ^ (-s - 1))) +
        ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(2 : ℤ)) *
          (-(2 : ℂ) * s * 1 * (((u ^ 2 + y ^ 2 : ℝ) : ℂ) ^ (-s - 1)) +
            -(2 : ℂ) * s * (u : ℂ) * (2 * (-s - 1) * (u : ℂ) * (((u ^ 2 + y ^ 2 : ℝ) : ℂ) ^ (-s - 1 - 1))))) =
      baseF2 y s u := by
    unfold baseF2; rw [h2]; norm_num; ring
  rw [← heq]; exact hsum

private lemma norm_baseF_bounds {y R : ℝ} (hy : 0 < y) {s : ℂ} (hsR : ‖s‖ ≤ R) (u : ℝ) :
    ‖baseF0 y s u‖ = (u ^ 2 + y ^ 2) ^ (-(1 + s.re)) ∧
    ‖baseF1 y s u‖ ≤ (2 + 2 * R) * (u ^ 2 + y ^ 2) ^ (-(3 / 2 + s.re)) ∧
    ‖baseF2 y s u‖ ≤ (6 + 10 * R + 4 * R * (R + 1)) * (u ^ 2 + y ^ 2) ^ (-(2 + s.re)) := by
  have hpos : 0 < u ^ 2 + y ^ 2 := by positivity
  have hu_le : |u| ≤ Real.sqrt (u ^ 2 + y ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg y])
  have hu2_le : u ^ 2 ≤ u ^ 2 + y ^ 2 := by linarith [sq_nonneg y]
  have hR0 : 0 ≤ R := le_trans (norm_nonneg s) hsR
  have hzpow : ∀ k : ℤ, ‖((u : ℂ) + (y : ℂ) * Complex.I) ^ k‖ = (u ^ 2 + y ^ 2) ^ ((k : ℝ) / 2) := fun k => by
    rw [norm_zpow, norm_add_mul_I, Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul hpos.le]
    congr 1; ring
  have hcpow : ∀ w : ℂ, ‖((u ^ 2 + y ^ 2 : ℝ) : ℂ) ^ w‖ = (u ^ 2 + y ^ 2) ^ w.re := fun w =>
    Complex.norm_cpow_eq_rpow_re_of_pos hpos w
  have hf0 : ‖baseF0 y s u‖ = (u ^ 2 + y ^ 2) ^ (-(1 + s.re)) := by
    unfold baseF0; rw [norm_mul, hzpow (-2), hcpow (-s), ← Real.rpow_add hpos]
    congr 1; simp; ring
  have hf1 : ‖baseF1 y s u‖ ≤ (2 + 2 * R) * (u ^ 2 + y ^ 2) ^ (-(3 / 2 + s.re)) := by
    unfold baseF1
    refine (norm_add_le _ _).trans ?_
    have ht1 : ‖-(2 : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(3 : ℤ)) * (((u ^ 2 + y ^ 2 : ℝ) : ℂ) ^ (-s))‖ =
        2 * (u ^ 2 + y ^ 2) ^ (-(3 / 2 + s.re)) := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, hzpow (-3), hcpow (-s), mul_assoc, ← Real.rpow_add hpos]
      congr 2; simp; ring
    have ht2 : ‖((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(2 : ℤ)) *
          (-(2 : ℂ) * s * (u : ℂ) * (((u ^ 2 + y ^ 2 : ℝ) : ℂ) ^ (-s - 1)))‖ ≤
        2 * R * (u ^ 2 + y ^ 2) ^ (-(3 / 2 + s.re)) := by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, hzpow (-2), hcpow (-s - 1)]
      calc (u ^ 2 + y ^ 2) ^ ((-(2 : ℤ) : ℝ) / 2) * (2 * ‖s‖ * |u| * (u ^ 2 + y ^ 2) ^ (-s - 1).re)
          ≤ (u ^ 2 + y ^ 2) ^ ((-(2 : ℤ) : ℝ) / 2) * (2 * R * Real.sqrt (u ^ 2 + y ^ 2) * (u ^ 2 + y ^ 2) ^ (-s - 1).re) := by
            gcongr
        _ = 2 * R * ((u ^ 2 + y ^ 2) ^ ((-(2 : ℤ) : ℝ) / 2) * (u ^ 2 + y ^ 2) ^ (1 / 2 : ℝ) * (u ^ 2 + y ^ 2) ^ (-s - 1).re) := by
            rw [Real.sqrt_eq_rpow]; ring
        _ = 2 * R * (u ^ 2 + y ^ 2) ^ (-(3 / 2 + s.re)) := by
            rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]; congr 2; simp; ring
    rw [ht1]; linarith
  have hf2 : ‖baseF2 y s u‖ ≤ (6 + 10 * R + 4 * R * (R + 1)) * (u ^ 2 + y ^ 2) ^ (-(2 + s.re)) := by
    unfold baseF2
    have hsum : (6 + 10 * R + 4 * R * (R + 1)) * (u ^ 2 + y ^ 2) ^ (-(2 + s.re)) =
        6 * (u ^ 2 + y ^ 2) ^ (-(2 + s.re)) + 8 * R * (u ^ 2 + y ^ 2) ^ (-(2 + s.re)) +
        (2 * R + 4 * R * (R + 1)) * (u ^ 2 + y ^ 2) ^ (-(2 + s.re)) := by ring
    rw [hsum]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_mul, norm_mul, Complex.norm_ofNat, hzpow (-4), hcpow (-s), mul_assoc, ← Real.rpow_add hpos]
      exact le_of_eq (by congr 2; simp; ring)
    · simp only [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        hzpow (-3), hcpow (-s - 1)]
      calc 2 * (2 * (u ^ 2 + y ^ 2) ^ ((-(3 : ℤ) : ℝ) / 2)) * (2 * ‖s‖ * |u| * (u ^ 2 + y ^ 2) ^ (-s - 1).re)
          ≤ 2 * (2 * (u ^ 2 + y ^ 2) ^ ((-(3 : ℤ) : ℝ) / 2)) * (2 * R * Real.sqrt (u ^ 2 + y ^ 2) * (u ^ 2 + y ^ 2) ^ (-s - 1).re) := by
            gcongr
        _ = 8 * R * ((u ^ 2 + y ^ 2) ^ ((-(3 : ℤ) : ℝ) / 2) * (u ^ 2 + y ^ 2) ^ (1 / 2 : ℝ) * (u ^ 2 + y ^ 2) ^ (-s - 1).re) := by
            rw [Real.sqrt_eq_rpow]; ring
        _ = 8 * R * (u ^ 2 + y ^ 2) ^ (-(2 + s.re)) := by
            rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]; congr 2; simp; ring
    · rw [norm_mul, hzpow (-2)]
      have hinner : ‖-(2 : ℂ) * s * (((u ^ 2 + y ^ 2 : ℝ) : ℂ) ^ (-s - 1)) +
            (4 : ℂ) * s * (s + 1) * ((u : ℂ) ^ 2) * (((u ^ 2 + y ^ 2 : ℝ) : ℂ) ^ (-s - 2))‖ ≤
          (2 * R + 4 * R * (R + 1)) * (u ^ 2 + y ^ 2) ^ (-(1 + s.re)) := by
        rw [add_mul]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, hcpow (-s - 1)]
          have h1 : (-s - 1).re = -(1 + s.re) := by simp; ring
          rw [h1]; gcongr
        · rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_real,
            Real.norm_eq_abs, sq_abs, hcpow (-s - 2)]
          have hs1 : ‖s + 1‖ ≤ R + 1 := (norm_add_le s 1).trans (by rw [norm_one]; linarith)
          calc 4 * ‖s‖ * ‖s + 1‖ * u ^ 2 * (u ^ 2 + y ^ 2) ^ (-s - 2).re
              ≤ 4 * R * (R + 1) * (u ^ 2 + y ^ 2) * (u ^ 2 + y ^ 2) ^ (-s - 2).re := by gcongr
            _ = 4 * R * (R + 1) * ((u ^ 2 + y ^ 2) ^ (1 : ℝ) * (u ^ 2 + y ^ 2) ^ (-s - 2).re) := by
                rw [Real.rpow_one]; ring
            _ = 4 * R * (R + 1) * (u ^ 2 + y ^ 2) ^ (-(1 + s.re)) := by
                rw [← Real.rpow_add hpos]; congr 2; simp; ring
      calc (u ^ 2 + y ^ 2) ^ ((-(2 : ℤ) : ℝ) / 2) * ‖_‖
          ≤ (u ^ 2 + y ^ 2) ^ ((-(2 : ℤ) : ℝ) / 2) * ((2 * R + 4 * R * (R + 1)) * (u ^ 2 + y ^ 2) ^ (-(1 + s.re))) := by
            gcongr
        _ = (2 * R + 4 * R * (R + 1)) * ((u ^ 2 + y ^ 2) ^ ((-(2 : ℤ) : ℝ) / 2) * (u ^ 2 + y ^ 2) ^ (-(1 + s.re))) := by ring
        _ = (2 * R + 4 * R * (R + 1)) * (u ^ 2 + y ^ 2) ^ (-(2 + s.re)) := by
            rw [← Real.rpow_add hpos]; congr 2; norm_num; ring
  exact ⟨hf0, hf1, hf2⟩

private lemma continuous_baseF2 {y : ℝ} (hy : 0 < y) (s : ℂ) : Continuous (baseF2 y s) := by
  unfold baseF2
  have hpow : ∀ n : ℤ, Continuous fun u : ℝ => ((u : ℂ) + (y : ℂ) * Complex.I) ^ n := fun n =>
    (Complex.continuous_ofReal.add continuous_const).zpow₀ _ fun u => Or.inl (add_mul_I_ne_zero hy u)
  have hcp : ∀ w : ℂ, Continuous fun u : ℝ => ((u ^ 2 + y ^ 2 : ℝ) : ℂ) ^ w := fun w =>
    Continuous.cpow (Complex.continuous_ofReal.comp ((continuous_id.pow 2).add continuous_const))
      continuous_const fun u => Complex.mem_slitPlane_iff.mpr (Or.inl (by simp only [Complex.ofReal_re]; positivity))
  exact (((continuous_const.mul (hpow (-4))).mul (hcp (-s))).add
    ((continuous_const.mul (continuous_const.mul (hpow (-3)))).mul
      ((continuous_const.mul Complex.continuous_ofReal).mul (hcp (-s - 1))))).add
    ((hpow (-2)).mul ((continuous_const.mul (hcp (-s - 1))).add
      ((continuous_const.mul (Complex.continuous_ofReal.pow 2)).mul (hcp (-s - 2)))))

/-- Explicit uniform `L¹` bound for `bruhatIntegralS y s 0 B` (valid for ALL `B : ℝ` and `-1/4 ≤ s.re`). -/
theorem norm_bruhatIntegralS_zero_A_le {y : ℝ} (hy : 0 < y) {s : ℂ} (hs : -(1 / 4 : ℝ) ≤ s.re) (B : ℝ) :
    ‖bruhatIntegralS y s 0 B‖ ≤ 6 * y ^ (-(1 + 2 * s.re)) := by
  have ⟨hint_r, hbound_r⟩ := integrable_sq_add_rpow_neg hy (p := 1 + s.re) (by linarith)
  have hcoeff : 2 * (1 + (2 * (1 + s.re) - 1)⁻¹) ≤ 6 := by
    have hinv : (2 * (1 + s.re) - 1)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hpt : ∀ u : ℝ, ‖bruhatIntegrandS y s 0 B u‖ ≤ (u ^ 2 + y ^ 2) ^ (-(1 + s.re)) := fun u => by
    have hpos : 0 < u ^ 2 + y ^ 2 := by positivity
    unfold bruhatIntegrandS
    simp only [Complex.ofReal_zero, zero_div, zero_add]
    rw [norm_mul, norm_mul, norm_zpow, norm_add_mul_I, zpow_neg, zpow_two, Real.mul_self_sqrt hpos.le,
      ← Real.rpow_neg_one, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re,
      show -2 * π * Complex.I * ((B : ℂ) * (u : ℂ)) = (((-2 * π * B * u : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, ← Real.rpow_add hpos, show (-1 : ℝ) + -s.re = -(1 + s.re) by ring]
  calc ‖bruhatIntegralS y s 0 B‖
      ≤ ∫ u : ℝ, ‖bruhatIntegrandS y s 0 B u‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ, (u ^ 2 + y ^ 2) ^ (-(1 + s.re)) :=
        integral_mono (integrable_bruhatIntegrandS hy le_rfl B (by linarith)).norm hint_r hpt
    _ ≤ 2 * (1 + (2 * (1 + s.re) - 1)⁻¹) * y ^ (1 - 2 * (1 + s.re)) := hbound_r
    _ ≤ 6 * y ^ (-(1 + 2 * s.re)) := by
        rw [show 1 - 2 * (1 + s.re) = -(1 + 2 * s.re) by ring]
        exact mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hy.le _)

/-- Explicit twice-IBP `O(B^{-2})` bound for `bruhatIntegralS y s 0 B` (`B ≠ 0`, `-1/4 ≤ s.re`, `‖s‖ ≤ R`). -/
theorem norm_bruhatIntegralS_zero_A_ibp_le {y R : ℝ} (hy : 0 < y) {s : ℂ}
    (hs : -(1 / 4 : ℝ) ≤ s.re) (hsR : ‖s‖ ≤ R) {B : ℝ} (hB : B ≠ 0) :
    ‖bruhatIntegralS y s 0 B‖ ≤
      (4 * π ^ 2 * B ^ 2)⁻¹ * (4 * (6 + 10 * R + 4 * R * (R + 1)) * y ^ (-(3 + 2 * s.re))) := by
  have hR0 : 0 ≤ R := le_trans (norm_nonneg s) hsR
  have heq : bruhatIntegralS y s 0 B =
      ∫ u : ℝ, baseF0 y s u * Complex.exp (-2 * π * Complex.I * (B : ℂ) * (u : ℂ)) := by
    unfold bruhatIntegralS bruhatIntegrandS baseF0
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [Complex.ofReal_zero, zero_div, zero_add]; congr 2; ring
  rw [heq]
  have ⟨hi0, _⟩ := integrable_sq_add_rpow_neg hy (p := 1 + s.re) (by linarith)
  have ⟨hi1, _⟩ := integrable_sq_add_rpow_neg hy (p := 3 / 2 + s.re) (by linarith)
  have ⟨hi2, hb2⟩ := integrable_sq_add_rpow_neg hy (p := 2 + s.re) (by linarith)
  have hc0 : Continuous (baseF0 y s) :=
    continuous_iff_continuousAt.mpr fun u => (hasDerivAt_baseF0 hy s u).continuousAt
  have hc1 : Continuous (baseF1 y s) :=
    continuous_iff_continuousAt.mpr fun u => (hasDerivAt_baseF1 hy s u).continuousAt
  have hc2 : Continuous (baseF2 y s) := continuous_baseF2 hy s
  have hf0_int : Integrable (baseF0 y s) volume :=
    hi0.mono' hc0.aestronglyMeasurable (Filter.Eventually.of_forall fun u => le_of_eq (norm_baseF_bounds hy hsR u).1)
  have hf1_int : Integrable (baseF1 y s) volume :=
    (hi1.const_mul (2 + 2 * R)).mono' hc1.aestronglyMeasurable (Filter.Eventually.of_forall fun u => (norm_baseF_bounds hy hsR u).2.1)
  have hf2_int : Integrable (baseF2 y s) volume :=
    (hi2.const_mul (6 + 10 * R + 4 * R * (R + 1))).mono' hc2.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => (norm_baseF_bounds hy hsR u).2.2)
  have ⟨ht0, hb0⟩ := tendsto_sq_add_rpow_neg_zero (y := y) (p := 1 + s.re) (by linarith)
  have ⟨ht1, hb1⟩ := tendsto_sq_add_rpow_neg_zero (y := y) (p := 3 / 2 + s.re) (by linarith)
  have hibp := norm_integral_exp_osc_le_ibp2 hB (hasDerivAt_baseF0 hy s) (hasDerivAt_baseF1 hy s)
    hf0_int hf1_int hf2_int
    (tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun u => le_of_eq (norm_baseF_bounds hy hsR u).1) ht0))
    (tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun u => le_of_eq (norm_baseF_bounds hy hsR u).1) hb0))
    (tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun u => (norm_baseF_bounds hy hsR u).2.1) (by simpa using ht1.const_mul (2 + 2 * R))))
    (tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun u => (norm_baseF_bounds hy hsR u).2.1) (by simpa using hb1.const_mul (2 + 2 * R))))
  refine hibp.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h2_le : 2 * (1 + (2 * (2 + s.re) - 1)⁻¹) ≤ 4 := by
    have hinv : (2 * (2 + s.re) - 1)⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]; right; linarith
    linarith
  calc ∫ u : ℝ, ‖baseF2 y s u‖
      ≤ ∫ u : ℝ, (6 + 10 * R + 4 * R * (R + 1)) * (u ^ 2 + y ^ 2) ^ (-(2 + s.re)) :=
        integral_mono hf2_int.norm (hi2.const_mul _) fun u => (norm_baseF_bounds hy hsR u).2.2
    _ = (6 + 10 * R + 4 * R * (R + 1)) * ∫ u : ℝ, (u ^ 2 + y ^ 2) ^ (-(2 + s.re)) := integral_const_mul _ _
    _ ≤ (6 + 10 * R + 4 * R * (R + 1)) * (2 * (1 + (2 * (2 + s.re) - 1)⁻¹) * y ^ (1 - 2 * (2 + s.re))) :=
        mul_le_mul_of_nonneg_left hb2 (by positivity)
    _ ≤ 4 * (6 + 10 * R + 4 * R * (R + 1)) * y ^ (-(3 + 2 * s.re)) := by
        rw [show 1 - 2 * (2 + s.re) = -(3 + 2 * s.re) by ring]
        have hnn : 0 ≤ (6 + 10 * R + 4 * R * (R + 1)) * y ^ (-(3 + 2 * s.re)) := by positivity
        nlinarith

/-- Explicit `O(A)` remainder `L¹` bound for `bruhatIntegralS y s A B - bruhatIntegralS y s 0 B`
(valid for ALL `B : ℝ`, `0 ≤ A`, `-1/4 ≤ s.re`). -/
theorem norm_bruhatIntegralS_rem_le {y A : ℝ} (hy : 0 < y) (hA : 0 ≤ A)
    {s : ℂ} (hs : -(1 / 4 : ℝ) ≤ s.re) (B : ℝ) :
    ‖bruhatIntegralS y s A B - bruhatIntegralS y s 0 B‖ ≤
      (8 * π * A) * y ^ (-(2 + 2 * s.re)) := by
  have ⟨hi, hb⟩ := integrable_sq_add_rpow_neg hy (p := 3 / 2 + s.re) (by linarith)
  have hsub : bruhatIntegralS y s A B - bruhatIntegralS y s 0 B =
      ∫ u : ℝ, (bruhatIntegrandS y s A B u - bruhatIntegrandS y s 0 B u) :=
    (integral_sub (integrable_bruhatIntegrandS hy hA B (by linarith))
      (integrable_bruhatIntegrandS hy le_rfl B (by linarith))).symm
  rw [hsub]
  have hpt : ∀ u : ℝ, ‖bruhatIntegrandS y s A B u - bruhatIntegrandS y s 0 B u‖ ≤
      (2 * π * A) * (u ^ 2 + y ^ 2) ^ (-(3 / 2 + s.re)) := fun u => by
    have hpos : 0 < u ^ 2 + y ^ 2 := by positivity
    have hfac : bruhatIntegrandS y s A B u - bruhatIntegrandS y s 0 B u =
        baseF0 y s u * Complex.exp (-2 * π * Complex.I * (B : ℂ) * (u : ℂ)) *
          (Complex.exp (-2 * π * Complex.I * ((A : ℂ) / ((u : ℂ) + (y : ℂ) * Complex.I))) - 1) := by
      unfold bruhatIntegrandS baseF0
      simp only [Complex.ofReal_zero, zero_div, zero_add]
      rw [mul_add, Complex.exp_add,
        show -2 * π * Complex.I * ((B : ℂ) * (u : ℂ)) = -2 * π * Complex.I * (B : ℂ) * (u : ℂ) by ring]; ring
    rw [hfac, norm_mul, norm_mul, (norm_baseF_bounds hy le_rfl u).1,
      show -2 * π * Complex.I * (B : ℂ) * (u : ℂ) = (((-2 * π * B * u : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    have hre : (-2 * π * Complex.I * ((A : ℂ) / ((u : ℂ) + (y : ℂ) * Complex.I))).re ≤ 0 := by
      have h1 := norm_exp_neg_two_pi_I_div_le_one hy hA u
      rwa [Complex.norm_exp, Real.exp_le_one_iff] at h1
    have hexp_le := norm_exp_sub_one_le_of_re_nonpos hre
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hA, norm_add_mul_I] at hexp_le
    calc (u ^ 2 + y ^ 2) ^ (-(1 + s.re)) * ‖_‖
        ≤ (u ^ 2 + y ^ 2) ^ (-(1 + s.re)) * (2 * π * (A / Real.sqrt (u ^ 2 + y ^ 2))) := by gcongr
      _ = (2 * π * A) * ((u ^ 2 + y ^ 2) ^ (-(1 + s.re)) * (u ^ 2 + y ^ 2) ^ (-(1 / 2 : ℝ))) := by
          rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hpos.le]; ring
      _ = (2 * π * A) * (u ^ 2 + y ^ 2) ^ (-(3 / 2 + s.re)) := by
          rw [← Real.rpow_add hpos]; congr 2; ring
  have h2_le : 2 * (1 + (2 * (3 / 2 + s.re) - 1)⁻¹) ≤ 4 := by
    have hinv : (2 * (3 / 2 + s.re) - 1)⁻¹ ≤ 1 := by rw [inv_le_one_iff₀]; right; linarith
    linarith
  calc ‖∫ u : ℝ, (bruhatIntegrandS y s A B u - bruhatIntegrandS y s 0 B u)‖
      ≤ ∫ u : ℝ, ‖bruhatIntegrandS y s A B u - bruhatIntegrandS y s 0 B u‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ, (2 * π * A) * (u ^ 2 + y ^ 2) ^ (-(3 / 2 + s.re)) :=
        integral_mono ((integrable_bruhatIntegrandS hy hA B (by linarith)).sub
          (integrable_bruhatIntegrandS hy le_rfl B (by linarith))).norm (hi.const_mul _) hpt
    _ = (2 * π * A) * ∫ u : ℝ, (u ^ 2 + y ^ 2) ^ (-(3 / 2 + s.re)) := integral_const_mul _ _
    _ ≤ (2 * π * A) * (2 * (1 + (2 * (3 / 2 + s.re) - 1)⁻¹) * y ^ (1 - 2 * (3 / 2 + s.re))) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ (8 * π * A) * y ^ (-(2 + 2 * s.re)) := by
        rw [show 1 - 2 * (3 / 2 + s.re) = -(2 + 2 * s.re) by ring]
        have hnn : 0 ≤ (2 * π * A) * y ^ (-(2 + 2 * s.re)) := by positivity
        nlinarith

private noncomputable def remPhi (y A : ℝ) (u : ℝ) : ℂ :=
  Complex.exp (-2 * π * Complex.I * ((A : ℂ) / ((u : ℂ) + (y : ℂ) * Complex.I))) - 1

private noncomputable def remPhi1 (y A : ℝ) (u : ℝ) : ℂ :=
  (2 * π * Complex.I * (A : ℂ)) * ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(2 : ℤ)) *
    Complex.exp (-2 * π * Complex.I * ((A : ℂ) / ((u : ℂ) + (y : ℂ) * Complex.I)))

private noncomputable def remPhi2 (y A : ℝ) (u : ℝ) : ℂ :=
  (-(4 : ℂ) * π * Complex.I * (A : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(3 : ℤ)) +
    (2 * π * Complex.I * (A : ℂ)) ^ 2 * ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(4 : ℤ))) *
    Complex.exp (-2 * π * Complex.I * ((A : ℂ) / ((u : ℂ) + (y : ℂ) * Complex.I)))

private lemma hasDerivAt_remPhi {y : ℝ} (hy : 0 < y) (A u : ℝ) :
    HasDerivAt (remPhi y A) (remPhi1 y A u) u := by
  have hinv : HasDerivAt (fun x : ℝ => ((x : ℂ) + (y : ℂ) * Complex.I) ^ (-(1 : ℤ)))
      (-(((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(2 : ℤ)))) u := by
    simpa using hasDerivAt_add_mul_I_neg_pow hy 1 u
  have harg : HasDerivAt (fun x : ℝ => -2 * π * Complex.I * ((A : ℂ) / ((x : ℂ) + (y : ℂ) * Complex.I)))
      ((2 * π * Complex.I * (A : ℂ)) * ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(2 : ℤ))) u := by
    have h1 := hinv.const_mul (-2 * π * Complex.I * (A : ℂ))
    have hfn : (fun x : ℝ => -2 * π * Complex.I * (A : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) ^ (-(1 : ℤ))) =
        (fun x : ℝ => -2 * π * Complex.I * ((A : ℂ) / ((x : ℂ) + (y : ℂ) * Complex.I))) := by
      ext x; rw [div_eq_mul_inv, zpow_neg_one]; ring
    have hd : -2 * π * Complex.I * (A : ℂ) * -(((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(2 : ℤ))) =
        (2 * π * Complex.I * (A : ℂ)) * ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(2 : ℤ)) := by ring
    rwa [hfn, hd] at h1
  have he := (harg.cexp).sub_const 1
  have hd : Complex.exp (-2 * π * Complex.I * ((A : ℂ) / ((u : ℂ) + (y : ℂ) * Complex.I))) *
      ((2 * π * Complex.I * (A : ℂ)) * ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(2 : ℤ))) = remPhi1 y A u := by
    unfold remPhi1; ring
  rw [← hd]; exact he

private lemma hasDerivAt_remPhi1 {y : ℝ} (hy : 0 < y) (A u : ℝ) :
    HasDerivAt (remPhi1 y A) (remPhi2 y A u) u := by
  have h1 := (hasDerivAt_add_mul_I_neg_pow hy 2 u).const_mul (2 * π * Complex.I * (A : ℂ))
  have h2 : HasDerivAt (fun x : ℝ => Complex.exp (-2 * π * Complex.I * ((A : ℂ) / ((x : ℂ) + (y : ℂ) * Complex.I))))
      (remPhi1 y A u) u := by simpa [remPhi] using (hasDerivAt_remPhi hy A u).add_const 1
  have hprod := h1.mul h2
  have hsq : ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(2 : ℤ)) * ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(2 : ℤ)) =
      ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(4 : ℤ)) := by
    rw [← zpow_add₀ (add_mul_I_ne_zero hy u)]; norm_num
  have h21 : (-(2 : ℤ) - 1 : ℤ) = -(3 : ℤ) := by norm_num
  have heq : 2 * π * Complex.I * (A : ℂ) * ((-(2 : ℤ) : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(2 : ℤ) - 1)) *
        Complex.exp (-2 * π * Complex.I * ((A : ℂ) / ((u : ℂ) + (y : ℂ) * Complex.I))) +
      2 * π * Complex.I * (A : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(2 : ℤ)) * remPhi1 y A u =
      remPhi2 y A u := by
    unfold remPhi1 remPhi2
    rw [h21, show (-(2 : ℤ) : ℂ) = -(2 : ℂ) by norm_num]
    calc _ = (-(4 : ℂ) * π * Complex.I * (A : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(3 : ℤ)) +
            (2 * π * Complex.I * (A : ℂ)) ^ 2 *
              (((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(2 : ℤ)) * ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(2 : ℤ)))) *
          Complex.exp (-2 * π * Complex.I * ((A : ℂ) / ((u : ℂ) + (y : ℂ) * Complex.I))) := by ring
      _ = _ := by rw [hsq]
  rw [← heq]; exact hprod

private lemma norm_remPhi_bounds {y A Amax : ℝ} (hy : 0 < y) (hA0 : 0 ≤ A) (hA : A ≤ Amax) (u : ℝ) :
    ‖remPhi y A u‖ ≤ 2 * π * A * (u ^ 2 + y ^ 2) ^ (-(1 / 2 : ℝ)) ∧
    ‖remPhi1 y A u‖ ≤ 2 * π * A * (u ^ 2 + y ^ 2) ^ (-(1 : ℝ)) ∧
    ‖remPhi2 y A u‖ ≤ (4 * π + 4 * π ^ 2 * Amax / y) * A * (u ^ 2 + y ^ 2) ^ (-(3 / 2 : ℝ)) := by
  have hpos : 0 < u ^ 2 + y ^ 2 := by positivity
  have he1 := norm_exp_neg_two_pi_I_div_le_one hy hA0 u
  have hre : (-2 * π * Complex.I * ((A : ℂ) / ((u : ℂ) + (y : ℂ) * Complex.I))).re ≤ 0 := by
    rwa [Complex.norm_exp, Real.exp_le_one_iff] at he1
  have hzpow : ∀ k : ℤ, ‖((u : ℂ) + (y : ℂ) * Complex.I) ^ k‖ = (u ^ 2 + y ^ 2) ^ ((k : ℝ) / 2) := fun k => by
    rw [norm_zpow, norm_add_mul_I, Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul hpos.le]
    congr 1; ring
  have h0 : ‖remPhi y A u‖ ≤ 2 * π * A * (u ^ 2 + y ^ 2) ^ (-(1 / 2 : ℝ)) := by
    have h := norm_exp_sub_one_le_of_re_nonpos hre
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hA0, norm_add_mul_I, Real.sqrt_eq_rpow] at h
    conv_rhs at h => rw [div_eq_mul_inv, ← Real.rpow_neg hpos.le]
    simpa [remPhi, mul_assoc] using h
  have h1 : ‖remPhi1 y A u‖ ≤ 2 * π * A * (u ^ 2 + y ^ 2) ^ (-(1 : ℝ)) := by
    simp only [remPhi1, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_I, mul_one, Real.norm_of_nonneg hA0, hzpow (-2)]
    calc 2 * π * A * (u ^ 2 + y ^ 2) ^ ((-(2 : ℤ) : ℝ) / 2) * ‖Complex.exp _‖
        ≤ 2 * π * A * (u ^ 2 + y ^ 2) ^ ((-(2 : ℤ) : ℝ) / 2) * 1 := by gcongr
      _ = 2 * π * A * (u ^ 2 + y ^ 2) ^ (-(1 : ℝ)) := by norm_num
  have h2 : ‖remPhi2 y A u‖ ≤ (4 * π + 4 * π ^ 2 * Amax / y) * A * (u ^ 2 + y ^ 2) ^ (-(3 / 2 : ℝ)) := by
    simp only [remPhi2, norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) he1).trans ((norm_add_le _ _).trans ?_)
    have ht1 : ‖-(4 : ℂ) * π * Complex.I * (A : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(3 : ℤ))‖ =
        4 * π * A * (u ^ 2 + y ^ 2) ^ (-(3 / 2 : ℝ)) := by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hA0, hzpow (-3)]; norm_num
    have ht2 : ‖(2 * π * Complex.I * (A : ℂ)) ^ 2 * ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(4 : ℤ))‖ ≤
        (4 * π ^ 2 * Amax / y) * A * (u ^ 2 + y ^ 2) ^ (-(3 / 2 : ℝ)) := by
      rw [norm_mul, norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hA0, hzpow (-4)]
      have hr_inv : (u ^ 2 + y ^ 2) ^ (-(1 / 2 : ℝ)) ≤ y⁻¹ := by
        rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
        exact inv_anti₀ hy (by rw [Real.le_sqrt hy.le hpos.le]; linarith [sq_nonneg u])
      have hsplit : (u ^ 2 + y ^ 2) ^ (((-4 : ℤ) : ℝ) / 2) =
          (u ^ 2 + y ^ 2) ^ (-(1 / 2 : ℝ)) * (u ^ 2 + y ^ 2) ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_add hpos]; congr 1; norm_num
      rw [hsplit]
      calc (2 * π * A) ^ 2 * ((u ^ 2 + y ^ 2) ^ (-(1 / 2 : ℝ)) * (u ^ 2 + y ^ 2) ^ (-(3 / 2 : ℝ)))
          ≤ (4 * π ^ 2 * Amax * A) * (y⁻¹ * (u ^ 2 + y ^ 2) ^ (-(3 / 2 : ℝ))) := by
            have hA2 : (2 * π * A) ^ 2 ≤ 4 * π ^ 2 * Amax * A := by
              have hsqA : A ^ 2 ≤ Amax * A := by nlinarith
              calc (2 * π * A) ^ 2 = (4 * π ^ 2) * A ^ 2 := by ring
                _ ≤ (4 * π ^ 2) * (Amax * A) := mul_le_mul_of_nonneg_left hsqA (by positivity)
                _ = 4 * π ^ 2 * Amax * A := by ring
            exact mul_le_mul hA2 (mul_le_mul_of_nonneg_right hr_inv (Real.rpow_nonneg hpos.le _))
              (by positivity) (mul_nonneg (mul_nonneg (by positivity) (le_trans hA0 hA)) hA0)
        _ = (4 * π ^ 2 * Amax / y) * A * (u ^ 2 + y ^ 2) ^ (-(3 / 2 : ℝ)) := by rw [div_eq_mul_inv]; ring
    rw [ht1]; linarith
  exact ⟨h0, h1, h2⟩

private lemma continuous_remPhi2 {y : ℝ} (hy : 0 < y) (A : ℝ) : Continuous (remPhi2 y A) := by
  unfold remPhi2
  have hbase : Continuous fun u : ℝ => (u : ℂ) + (y : ℂ) * Complex.I :=
    Complex.continuous_ofReal.add continuous_const
  have hpow : ∀ n : ℤ, Continuous fun u : ℝ => ((u : ℂ) + (y : ℂ) * Complex.I) ^ n := fun n =>
    hbase.zpow₀ n fun u => Or.inl (add_mul_I_ne_zero hy u)
  have hinv : Continuous fun u : ℝ => ((u : ℂ) + (y : ℂ) * Complex.I)⁻¹ :=
    hbase.inv₀ (add_mul_I_ne_zero hy)
  have hexp : Continuous fun u : ℝ => Complex.exp (-2 * π * Complex.I * ((A : ℂ) / ((u : ℂ) + (y : ℂ) * Complex.I))) := by
    have hfun : (fun u : ℝ => Complex.exp (-2 * π * Complex.I * ((A : ℂ) / ((u : ℂ) + (y : ℂ) * Complex.I)))) =
        (fun u : ℝ => Complex.exp ((-2 * π * Complex.I * (A : ℂ)) * ((u : ℂ) + (y : ℂ) * Complex.I)⁻¹)) := by
      ext u; congr 1; rw [div_eq_mul_inv]; ring
    rw [hfun]; exact Complex.continuous_exp.comp (continuous_const.mul hinv)
  have hc1 : Continuous fun u : ℝ => (-(4 : ℂ) * π * Complex.I * (A : ℂ)) * ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(3 : ℤ)) :=
    continuous_const.mul (hpow (-3))
  have hc2 : Continuous fun u : ℝ => ((2 * π * Complex.I * (A : ℂ)) ^ 2) * ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(4 : ℤ)) :=
    continuous_const.mul (hpow (-4))
  exact (hc1.add hc2).mul hexp

/-- Explicit twice-IBP `O(A B^{-2})` remainder bound for `bruhatIntegralS y s A B - bruhatIntegralS y s 0 B`
(`0 ≤ A ≤ Amax`, `B ≠ 0`, `-1/4 ≤ s.re`, `‖s‖ ≤ R`). -/
theorem norm_bruhatIntegralS_rem_ibp_le {y R A Amax : ℝ} (hy : 0 < y) (hA0 : 0 ≤ A) (hA : A ≤ Amax)
    {s : ℂ} (hs : -(1 / 4 : ℝ) ≤ s.re) (hsR : ‖s‖ ≤ R) {B : ℝ} (hB : B ≠ 0) :
    ‖bruhatIntegralS y s A B - bruhatIntegralS y s 0 B‖ ≤
      (4 * π ^ 2 * B ^ 2)⁻¹ *
        (4 * A * (2 * π * (6 + 10 * R + 4 * R * (R + 1)) + 4 * π * (2 + 2 * R) +
          (4 * π + 4 * π ^ 2 * Amax / y)) * y ^ (-(4 + 2 * s.re))) := by
  have hR0 : 0 ≤ R := le_trans (norm_nonneg s) hsR
  have hAmax0 : 0 ≤ Amax := le_trans hA0 hA
  let g0 : ℝ → ℂ := fun u => baseF0 y s u * remPhi y A u
  let g1 : ℝ → ℂ := fun u => baseF1 y s u * remPhi y A u + baseF0 y s u * remPhi1 y A u
  let g2 : ℝ → ℂ := fun u => baseF2 y s u * remPhi y A u + 2 * (baseF1 y s u * remPhi1 y A u) + baseF0 y s u * remPhi2 y A u
  have hg_d1 : ∀ u, HasDerivAt g0 (g1 u) u := fun u => (hasDerivAt_baseF0 hy s u).mul (hasDerivAt_remPhi hy A u)
  have hg_d2 : ∀ u, HasDerivAt g1 (g2 u) u := fun u => by
    have h := ((hasDerivAt_baseF1 hy s u).mul (hasDerivAt_remPhi hy A u)).add
      ((hasDerivAt_baseF0 hy s u).mul (hasDerivAt_remPhi1 hy A u))
    have heq : (baseF2 y s u * remPhi y A u + baseF1 y s u * remPhi1 y A u) +
        (baseF1 y s u * remPhi1 y A u + baseF0 y s u * remPhi2 y A u) = g2 u := by simp only [g2]; ring
    rw [← heq]; exact h
  let C2 : ℝ := 2 * π * (6 + 10 * R + 4 * R * (R + 1)) + 4 * π * (2 + 2 * R) + (4 * π + 4 * π ^ 2 * Amax / y)
  have hg_bd : ∀ u : ℝ,
      ‖g0 u‖ ≤ (2 * π * A) * (u ^ 2 + y ^ 2) ^ (-(3 / 2 + s.re)) ∧
      ‖g1 u‖ ≤ (2 * π * A * (2 + 2 * R) + 2 * π * A) * (u ^ 2 + y ^ 2) ^ (-(2 + s.re)) ∧
      ‖g2 u‖ ≤ (A * C2) * (u ^ 2 + y ^ 2) ^ (-(5 / 2 + s.re)) := fun u => by
    have hpos : 0 < u ^ 2 + y ^ 2 := by positivity
    have ⟨hf0, hf1, hf2⟩ := norm_baseF_bounds hy hsR u
    have ⟨hφ0, hφ1, hφ2⟩ := norm_remPhi_bounds hy hA0 hA u
    refine ⟨?_, ?_, ?_⟩
    · simp only [g0, norm_mul, hf0]
      calc (u ^ 2 + y ^ 2) ^ (-(1 + s.re)) * ‖remPhi y A u‖
          ≤ (u ^ 2 + y ^ 2) ^ (-(1 + s.re)) * (2 * π * A * (u ^ 2 + y ^ 2) ^ (-(1 / 2 : ℝ))) := by gcongr
        _ = (2 * π * A) * ((u ^ 2 + y ^ 2) ^ (-(1 + s.re)) * (u ^ 2 + y ^ 2) ^ (-(1 / 2 : ℝ))) := by ring
        _ = (2 * π * A) * (u ^ 2 + y ^ 2) ^ (-(3 / 2 + s.re)) := by rw [← Real.rpow_add hpos]; congr 2; ring
    · simp only [g1]; rw [add_mul]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        calc ‖baseF1 y s u‖ * ‖remPhi y A u‖
            ≤ ((2 + 2 * R) * (u ^ 2 + y ^ 2) ^ (-(3 / 2 + s.re))) * (2 * π * A * (u ^ 2 + y ^ 2) ^ (-(1 / 2 : ℝ))) :=
              mul_le_mul hf1 hφ0 (norm_nonneg _) (by positivity)
          _ = (2 * π * A * (2 + 2 * R)) * ((u ^ 2 + y ^ 2) ^ (-(3 / 2 + s.re)) * (u ^ 2 + y ^ 2) ^ (-(1 / 2 : ℝ))) := by ring
          _ = (2 * π * A * (2 + 2 * R)) * (u ^ 2 + y ^ 2) ^ (-(2 + s.re)) := by rw [← Real.rpow_add hpos]; congr 2; ring
      · rw [norm_mul, hf0]
        calc (u ^ 2 + y ^ 2) ^ (-(1 + s.re)) * ‖remPhi1 y A u‖
            ≤ (u ^ 2 + y ^ 2) ^ (-(1 + s.re)) * (2 * π * A * (u ^ 2 + y ^ 2) ^ (-(1 : ℝ))) := by gcongr
          _ = (2 * π * A) * ((u ^ 2 + y ^ 2) ^ (-(1 + s.re)) * (u ^ 2 + y ^ 2) ^ (-(1 : ℝ))) := by ring
          _ = (2 * π * A) * (u ^ 2 + y ^ 2) ^ (-(2 + s.re)) := by rw [← Real.rpow_add hpos]; congr 2; ring
    · simp only [g2]
      have ht1 : ‖baseF2 y s u * remPhi y A u‖ ≤ (A * (2 * π * (6 + 10 * R + 4 * R * (R + 1)))) * (u ^ 2 + y ^ 2) ^ (-(5 / 2 + s.re)) := by
        rw [norm_mul]
        calc ‖baseF2 y s u‖ * ‖remPhi y A u‖
            ≤ ((6 + 10 * R + 4 * R * (R + 1)) * (u ^ 2 + y ^ 2) ^ (-(2 + s.re))) * (2 * π * A * (u ^ 2 + y ^ 2) ^ (-(1 / 2 : ℝ))) :=
              mul_le_mul hf2 hφ0 (norm_nonneg _) (by positivity)
          _ = (A * (2 * π * (6 + 10 * R + 4 * R * (R + 1)))) * ((u ^ 2 + y ^ 2) ^ (-(2 + s.re)) * (u ^ 2 + y ^ 2) ^ (-(1 / 2 : ℝ))) := by ring
          _ = _ := by rw [← Real.rpow_add hpos]; congr 2; ring
      have ht2 : ‖(2 : ℂ) * (baseF1 y s u * remPhi1 y A u)‖ ≤ (A * (4 * π * (2 + 2 * R))) * (u ^ 2 + y ^ 2) ^ (-(5 / 2 + s.re)) := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat]
        calc 2 * (‖baseF1 y s u‖ * ‖remPhi1 y A u‖)
            ≤ 2 * (((2 + 2 * R) * (u ^ 2 + y ^ 2) ^ (-(3 / 2 + s.re))) * (2 * π * A * (u ^ 2 + y ^ 2) ^ (-(1 : ℝ)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hf1 hφ1 (norm_nonneg _) (by positivity)) zero_le_two
          _ = (A * (4 * π * (2 + 2 * R))) * ((u ^ 2 + y ^ 2) ^ (-(3 / 2 + s.re)) * (u ^ 2 + y ^ 2) ^ (-(1 : ℝ))) := by ring
          _ = _ := by rw [← Real.rpow_add hpos]; congr 2; ring
      have ht3 : ‖baseF0 y s u * remPhi2 y A u‖ ≤ (A * (4 * π + 4 * π ^ 2 * Amax / y)) * (u ^ 2 + y ^ 2) ^ (-(5 / 2 + s.re)) := by
        rw [norm_mul, hf0]
        calc (u ^ 2 + y ^ 2) ^ (-(1 + s.re)) * ‖remPhi2 y A u‖
            ≤ (u ^ 2 + y ^ 2) ^ (-(1 + s.re)) * ((4 * π + 4 * π ^ 2 * Amax / y) * A * (u ^ 2 + y ^ 2) ^ (-(3 / 2 : ℝ))) := by gcongr
          _ = (A * (4 * π + 4 * π ^ 2 * Amax / y)) * ((u ^ 2 + y ^ 2) ^ (-(1 + s.re)) * (u ^ 2 + y ^ 2) ^ (-(3 / 2 : ℝ))) := by ring
          _ = _ := by rw [← Real.rpow_add hpos]; congr 2; ring
      have htot := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ht1 ht2)) ht3)
      simpa only [C2, mul_add, add_mul] using htot
  have hsub : bruhatIntegralS y s A B - bruhatIntegralS y s 0 B =
      ∫ u : ℝ, g0 u * Complex.exp (-2 * π * Complex.I * (B : ℂ) * (u : ℂ)) := by
    rw [bruhatIntegralS, bruhatIntegralS, ← integral_sub (integrable_bruhatIntegrandS hy hA0 B (by linarith))
      (integrable_bruhatIntegrandS hy le_rfl B (by linarith))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    unfold bruhatIntegrandS g0 baseF0 remPhi
    simp only [Complex.ofReal_zero, zero_div, zero_add]
    rw [mul_add, Complex.exp_add,
      show -2 * π * Complex.I * ((B : ℂ) * (u : ℂ)) = -2 * π * Complex.I * (B : ℂ) * (u : ℂ) by ring]; ring
  rw [hsub]
  have ⟨hi1, _⟩ := integrable_sq_add_rpow_neg hy (p := 3 / 2 + s.re) (by linarith)
  have ⟨hi2, _⟩ := integrable_sq_add_rpow_neg hy (p := 2 + s.re) (by linarith)
  have ⟨hi3, hb3⟩ := integrable_sq_add_rpow_neg hy (p := 5 / 2 + s.re) (by linarith)
  have hcg0 : Continuous g0 := continuous_iff_continuousAt.mpr fun u => (hg_d1 u).continuousAt
  have hcg1 : Continuous g1 := continuous_iff_continuousAt.mpr fun u => (hg_d2 u).continuousAt
  have hcg2 : Continuous g2 := by
    have hf0c : Continuous (baseF0 y s) := continuous_iff_continuousAt.mpr fun u => (hasDerivAt_baseF0 hy s u).continuousAt
    have hf1c : Continuous (baseF1 y s) := continuous_iff_continuousAt.mpr fun u => (hasDerivAt_baseF1 hy s u).continuousAt
    have hφc : Continuous (remPhi y A) := continuous_iff_continuousAt.mpr fun u => (hasDerivAt_remPhi hy A u).continuousAt
    have hφ'c : Continuous (remPhi1 y A) := continuous_iff_continuousAt.mpr fun u => (hasDerivAt_remPhi1 hy A u).continuousAt
    exact (((continuous_baseF2 hy s).mul hφc).add (continuous_const.mul (hf1c.mul hφ'c))).add
      (hf0c.mul (continuous_remPhi2 hy A))
  have hg0_int : Integrable g0 volume :=
    (hi1.const_mul _).mono' hcg0.aestronglyMeasurable (Filter.Eventually.of_forall fun u => (hg_bd u).1)
  have hg1_int : Integrable g1 volume :=
    (hi2.const_mul _).mono' hcg1.aestronglyMeasurable (Filter.Eventually.of_forall fun u => (hg_bd u).2.1)
  have hg2_int : Integrable g2 volume :=
    (hi3.const_mul _).mono' hcg2.aestronglyMeasurable (Filter.Eventually.of_forall fun u => (hg_bd u).2.2)
  have ⟨ht1, hb1⟩ := tendsto_sq_add_rpow_neg_zero (y := y) (p := 3 / 2 + s.re) (by linarith)
  have ⟨ht2, hb2⟩ := tendsto_sq_add_rpow_neg_zero (y := y) (p := 2 + s.re) (by linarith)
  have hibp := norm_integral_exp_osc_le_ibp2 hB hg_d1 hg_d2 hg0_int hg1_int hg2_int
    (tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun u => (hg_bd u).1) (by simpa using ht1.const_mul (2 * π * A))))
    (tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun u => (hg_bd u).1) (by simpa using hb1.const_mul (2 * π * A))))
    (tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun u => (hg_bd u).2.1) (by simpa using ht2.const_mul (2 * π * A * (2 + 2 * R) + 2 * π * A))))
    (tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun u => (hg_bd u).2.1) (by simpa using hb2.const_mul (2 * π * A * (2 + 2 * R) + 2 * π * A))))
  refine hibp.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h2_le : 2 * (1 + (2 * (5 / 2 + s.re) - 1)⁻¹) ≤ 4 := by
    have hinv : (2 * (5 / 2 + s.re) - 1)⁻¹ ≤ 1 := by rw [inv_le_one_iff₀]; right; linarith
    linarith
  calc ∫ u : ℝ, ‖g2 u‖
      ≤ ∫ u : ℝ, (A * C2) * (u ^ 2 + y ^ 2) ^ (-(5 / 2 + s.re)) :=
        integral_mono hg2_int.norm (hi3.const_mul _) fun u => (hg_bd u).2.2
    _ = (A * C2) * ∫ u : ℝ, (u ^ 2 + y ^ 2) ^ (-(5 / 2 + s.re)) := integral_const_mul _ _
    _ ≤ (A * C2) * (2 * (1 + (2 * (5 / 2 + s.re) - 1)⁻¹) * y ^ (1 - 2 * (5 / 2 + s.re))) :=
        mul_le_mul_of_nonneg_left hb3 (by positivity)
    _ ≤ 4 * A * C2 * y ^ (-(4 + 2 * s.re)) := by
        rw [show 1 - 2 * (5 / 2 + s.re) = -(4 + 2 * s.re) by ring]
        have hnn : 0 ≤ (A * C2) * y ^ (-(4 + 2 * s.re)) := by positivity
        nlinarith

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: explicit `L¹` AND twice-IBP uniform bounds at `y = 1, s = 0, A = 1, B = 2`. -/
example :
    ‖bruhatIntegralS 1 0 0 2‖ ≤ 6 * (1 : ℝ) ^ (-(1 + 2 * (0 : ℂ).re)) ∧
    ‖bruhatIntegralS 1 0 1 2 - bruhatIntegralS 1 0 0 2‖ ≤ (8 * π * 1) * (1 : ℝ) ^ (-(2 + 2 * (0 : ℂ).re)) ∧
    ‖bruhatIntegralS 1 0 0 2‖ ≤
      (4 * π ^ 2 * (2 : ℝ) ^ 2)⁻¹ * (4 * (6 + 10 * (1 : ℝ) + 4 * 1 * (1 + 1)) * (1 : ℝ) ^ (-(3 + 2 * (0 : ℂ).re))) ∧
    ‖bruhatIntegralS 1 0 1 2 - bruhatIntegralS 1 0 0 2‖ ≤
      (4 * π ^ 2 * (2 : ℝ) ^ 2)⁻¹ *
        (4 * 1 * (2 * π * (6 + 10 * (1 : ℝ) + 4 * 1 * (1 + 1)) + 4 * π * (2 + 2 * 1) +
          (4 * π + 4 * π ^ 2 * 1 / 1)) * (1 : ℝ) ^ (-(4 + 2 * (0 : ℂ).re))) :=
  ⟨norm_bruhatIntegralS_zero_A_le zero_lt_one (by norm_num) 2,
   norm_bruhatIntegralS_rem_le zero_lt_one zero_le_one (by norm_num) 2,
   norm_bruhatIntegralS_zero_A_ibp_le (R := 1) zero_lt_one (by norm_num) (by simp) (by norm_num),
   norm_bruhatIntegralS_rem_ibp_le (R := 1) (Amax := 1) zero_lt_one zero_le_one le_rfl (by norm_num) (by simp) (by norm_num)⟩

end Foundations.LibGL2.Weight2Petersson
