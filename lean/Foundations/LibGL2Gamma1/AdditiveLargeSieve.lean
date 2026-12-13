/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-GL2 Gamma1` :
Unconditional Pure-Mathlib Log-Free Montgomery–Vaughan Additive Large Sieve on arbitrary
`δ`-separated frequencies in `[0, 1)` and reduced Farey fractions `y / q'`, proved directly from
`FormalMath.MV.Final` (`Zeta23.MV.mvDiag_thirteen`), `LibGL2.DualLargeSieve.matrix_l2_duality`,
and `OpenAI.PrimeGaps.AdditiveSieve.rational_frequency_separation` with explicit constant
`C_ALS = 29` (zero `log Q'` loss, exact length coefficient `1 * L`).
-/
import FormalMath.MV.Final
import Foundations.LibGL2.DualLargeSieve
import OpenAI.PrimeGaps.MultiplicativeSieve
import Mathlib.Analysis.Real.Pi.Bounds

set_option autoImplicit false

namespace Foundations.LibGL2Gamma1

open Complex Real Finset
open OpenAI.PrimeGaps
open Foundations.LibGL2
open scoped BigOperators Classical ComplexConjugate

/-! ## 1. Elementary Trigonometric Kernel Decomposition on `(-1, 1) \ {0}` -/

/-- Elementary Taylor lower bound `t - t^3 / 6 ≤ sin t` for `0 ≤ t`. -/
lemma sub_cube_div_six_le_sin {t : ℝ} (ht : 0 ≤ t) : t - t ^ 3 / 6 ≤ Real.sin t := by
  let g : ℝ → ℝ := fun x => Real.sin x - (x - x ^ 3 / 6)
  let g' : ℝ → ℝ := fun x => Real.cos x - (1 - x ^ 2 / 2)
  have hg'_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ g' x := fun x hx => by
    have hmono : MonotoneOn g' (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (Real.continuous_cos.sub (continuous_const.sub ((continuous_id.pow 2).div_const 2))).continuousOn
        (fun y _ => ((Real.hasDerivAt_cos y).sub
          ((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2))).differentiableAt.differentiableWithinAt)
        (fun y hy => by
          have hy0 : 0 ≤ y := le_of_lt (by simpa [interior_Ici] using hy)
          have hd : HasDerivAt g' (-Real.sin y + y) y := by
            convert (Real.hasDerivAt_cos y).sub
              ((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2)) using 1; ring
          rw [hd.deriv]; linarith [Real.sin_le hy0])
    have h0 : g' 0 = 0 := by dsimp only [g']; norm_num
    rw [← h0]; exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  have hg_mono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (Real.continuous_sin.sub (continuous_id.sub ((continuous_id.pow 3).div_const 6))).continuousOn
      (fun y _ => ((Real.hasDerivAt_sin y).sub
        ((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6))).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        have hd : HasDerivAt g (g' y) y := ((Real.hasDerivAt_sin y).sub
          ((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6))).congr_deriv
            (by change _ = Real.cos y - (1 - y ^ 2 / 2); norm_num; ring)
        rw [hd.deriv]; exact hg'_nonneg y (le_of_lt (by simpa [interior_Ici] using hy)))
  have h0 : g 0 = 0 := by change Real.sin 0 - (0 - 0 ^ 3 / 6) = 0; norm_num
  have hle := hg_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  rw [h0] at hle; dsimp only [g] at hle; linarith

/-- On `(0, 1/2]`, `0 ≤ 1/sin(π x) - 1/(π x) ≤ 1`. -/
lemma abs_inv_sin_pi_sub_inv_pi_le_one {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    |(Real.sin (π * x))⁻¹ - (π * x)⁻¹| ≤ 1 := by
  have hpi : 0 < π := Real.pi_pos
  have hpi_lt : π < 3.15 := Real.pi_lt_d2
  have ht0 : 0 < π * x := mul_pos hpi hx0
  have ht_le : π * x ≤ π / 2 := by nlinarith
  have hsin_lower : (2 / π) * (π * x) ≤ Real.sin (π * x) := by
    have h := Real.mul_abs_le_abs_sin (x := π * x) (by rw [abs_of_pos ht0]; exact ht_le)
    have hsin_pos : 0 < Real.sin (π * x) := Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith)
    rwa [abs_of_pos ht0, abs_of_pos hsin_pos] at h
  have hsin_pos : 0 < Real.sin (π * x) := lt_of_lt_of_le (by positivity) hsin_lower
  have hdiff_nn : 0 ≤ (Real.sin (π * x))⁻¹ - (π * x)⁻¹ :=
    sub_nonneg.mpr (inv_anti₀ hsin_pos (Real.sin_le ht0.le))
  rw [abs_of_nonneg hdiff_nn,
    show (Real.sin (π * x))⁻¹ - (π * x)⁻¹ = (π * x - Real.sin (π * x)) / (π * x * Real.sin (π * x)) by
      field_simp [hsin_pos.ne', ht0.ne'], div_le_one (mul_pos ht0 hsin_pos)]
  have htaylor : π * x - Real.sin (π * x) ≤ (π * x) ^ 3 / 6 := by
    linarith [sub_cube_div_six_le_sin ht0.le]
  have hden : 2 * x * (π * x) ≤ π * x * Real.sin (π * x) := by
    have h2x : (2 / π) * (π * x) = 2 * x := by field_simp [hpi.ne']
    rw [h2x] at hsin_lower; nlinarith
  have hpi2 : π ^ 2 / 6 * x ≤ 2 := by nlinarith
  calc π * x - Real.sin (π * x) ≤ (π * x) ^ 3 / 6 := htaylor
    _ = (π ^ 2 / 6 * x) * (x * (π * x)) := by ring
    _ ≤ 2 * (x * (π * x)) := by nlinarith [mul_pos hx0 ht0]
    _ = 2 * x * (π * x) := by ring
    _ ≤ π * x * Real.sin (π * x) := hden

/-- Smooth trigonometric remainder `R(x) = 1/sin(πx) - 1/(πx) - 1/(π(1-x)) + 1/(π(1+x))`. -/
noncomputable def cscPiRem (x : ℝ) : ℝ :=
  (Real.sin (π * x))⁻¹ - (π * x)⁻¹ - (π * (1 - x))⁻¹ + (π * (1 + x))⁻¹

lemma cscPiRem_neg (x : ℝ) : cscPiRem (-x) = -cscPiRem x := by
  unfold cscPiRem
  rw [mul_neg, Real.sin_neg, inv_neg, inv_neg, show 1 - -x = 1 + x by ring,
    show 1 + -x = 1 - x by ring]; ring

/-- Uniform bound `|R(x)| ≤ 3` for all `x ∈ (-1, 1) \ {0}`. -/
lemma abs_cscPiRem_le_three {x : ℝ} (hx0 : x ≠ 0) (hx1 : |x| < 1) : |cscPiRem x| ≤ 3 := by
  wlog hpos : 0 < x generalizing x
  · have hneg : 0 < -x := by rcases lt_or_gt_of_ne hx0 with h | h <;> [linarith; exact absurd h hpos]
    have h := this (neg_ne_zero.mpr hx0) (by simpa using hx1) hneg
    rwa [cscPiRem_neg, abs_neg] at h
  have hx_lt1 : x < 1 := by rwa [abs_of_pos hpos] at hx1
  have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
  have hinv_le : ∀ a : ℝ, 1 ≤ a → |a⁻¹| ≤ 1 := fun a ha => by
    rw [abs_of_pos (inv_pos.mpr (by linarith))]; exact inv_le_one_of_one_le₀ ha
  by_cases hhalf : x ≤ 1 / 2
  · have h1 := abs_inv_sin_pi_sub_inv_pi_le_one hpos hhalf
    have h2 : |(π * (1 - x))⁻¹| ≤ 1 := hinv_le _ (by nlinarith only [hpi3, hhalf])
    have h3 : |(π * (1 + x))⁻¹| ≤ 1 := hinv_le _ (by nlinarith only [hpi3, hpos])
    unfold cscPiRem
    have htri1 := abs_add_le (((Real.sin (π * x))⁻¹ - (π * x)⁻¹) - (π * (1 - x))⁻¹) (π * (1 + x))⁻¹
    have htri2 := abs_sub ((Real.sin (π * x))⁻¹ - (π * x)⁻¹) (π * (1 - x))⁻¹
    linarith only [htri1, htri2, h1, h2, h3]
  · have hgt : 1 / 2 < x := not_le.mp hhalf
    have hsin_sym : Real.sin (π * x) = Real.sin (π * (1 - x)) := by
      rw [show π * (1 - x) = π - π * x by ring, Real.sin_pi_sub]
    have h1 : |(Real.sin (π * x))⁻¹ - (π * (1 - x))⁻¹| ≤ 1 := by
      rw [hsin_sym]; exact abs_inv_sin_pi_sub_inv_pi_le_one (by linarith only [hx_lt1]) (by linarith only [hgt])
    have h2 : |(π * x)⁻¹| ≤ 1 := hinv_le _ (by nlinarith only [hpi3, hgt])
    have h3 : |(π * (1 + x))⁻¹| ≤ 1 := hinv_le _ (by nlinarith only [hpi3, hpos])
    unfold cscPiRem
    rw [show (Real.sin (π * x))⁻¹ - (π * x)⁻¹ - (π * (1 - x))⁻¹ + (π * (1 + x))⁻¹ =
      ((Real.sin (π * x))⁻¹ - (π * (1 - x))⁻¹) - (π * x)⁻¹ + (π * (1 + x))⁻¹ by ring]
    have htri1 := abs_add_le (((Real.sin (π * x))⁻¹ - (π * (1 - x))⁻¹) - (π * x)⁻¹) (π * (1 + x))⁻¹
    have htri2 := abs_sub ((Real.sin (π * x))⁻¹ - (π * (1 - x))⁻¹) (π * x)⁻¹
    linarith only [htri1, htri2, h1, h2, h3]

/-- Exact geometric-sum identity in terms of `sin(π x)`:
`∑_{k=0}^{L-1} e(k x) = (e((L - 1/2) x) - e((-1/2) x)) / (2 i sin(π x))` for `0 < |x| < 1`. -/
lemma geom_sum_bvExp_eq_div_sin (L : ℕ) {x : ℝ} (hx0 : x ≠ 0) (hx1 : |x| < 1) :
    ∑ k ∈ Finset.range L, bvExp ((k : ℝ) * x) =
      (bvExp (((L : ℝ) - 1 / 2) * x) - bvExp (-(1 / 2 : ℝ) * x)) /
        (2 * Complex.I * ((Real.sin (π * x) : ℝ) : ℂ)) := by
  have hsin_ne : Real.sin (π * x) ≠ 0 := by
    intro h0
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp h0
    have hmx : (m : ℝ) = x := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
    have habs : |(m : ℝ)| < 1 := by rwa [hmx]
    have ⟨hm1, hm2⟩ : (-1 : ℤ) < m ∧ m < 1 := by
      have h' := abs_lt.mp habs
      exact ⟨by exact_mod_cast h'.1, by exact_mod_cast h'.2⟩
    have hm0 : m = 0 := by omega
    rw [hm0, Int.cast_zero] at hmx; exact hx0 hmx.symm
  have hden_ne : (2 * Complex.I * ((Real.sin (π * x) : ℝ) : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hsin_ne)
  have hsin_exp : 2 * Complex.I * ((Real.sin (π * x) : ℝ) : ℂ) =
      bvExp (-(1 / 2 : ℝ) * x) * (bvExp x - 1) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have hlhs : 2 * Complex.I * ((Complex.exp (-((π * x : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((π * x : ℝ) : ℂ) * Complex.I)) * Complex.I / 2) =
        Complex.exp (((π * x : ℝ) : ℂ) * Complex.I) -
        Complex.exp (-((π * x : ℝ) : ℂ) * Complex.I) := by
      linear_combination (Complex.exp (-((π * x : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((π * x : ℝ) : ℂ) * Complex.I)) * Complex.I_sq
    rw [hlhs]
    unfold bvExp
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1 <;> congr 1 <;> push_cast <;> ring
  have hnum_exp : bvExp (((L : ℝ) - 1 / 2) * x) - bvExp (-(1 / 2 : ℝ) * x) =
      bvExp (-(1 / 2 : ℝ) * x) * (bvExp x ^ L - 1) := by
    rw [mul_sub, mul_one, ← bvExp_nat_mul, ← bvExp_add]; congr 2; ring
  have hgeom := geom_sum_mul (bvExp x) L
  simp_rw [bvExp_nat_mul]
  rw [eq_div_iff hden_ne, hsin_exp, hnum_exp]
  calc (∑ k ∈ Finset.range L, bvExp x ^ k) * (bvExp (-(1 / 2 : ℝ) * x) * (bvExp x - 1))
      = bvExp (-(1 / 2 : ℝ) * x) * ((∑ k ∈ Finset.range L, bvExp x ^ k) * (bvExp x - 1)) := by ring
    _ = bvExp (-(1 / 2 : ℝ) * x) * (bvExp x ^ L - 1) := by rw [hgeom]

/-! ## 2. Counting Mod-1 Separated Frequencies & Shifted MV Hilbert Bounds -/

/-- At most `2 / δ` points in `[0, 1)` can be pairwise `δ`-separated when `0 < δ ≤ 1`. -/
lemma card_le_two_div_of_separated {ι : Type*} (s : Finset ι) (α : ι → ℝ) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hα : ∀ i ∈ s, 0 ≤ α i ∧ α i < 1)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ |α i - α j|) :
    (s.card : ℝ) ≤ 2 / δ := by
  let f : ι → ℕ := fun i => ⌊α i / δ⌋₊
  have hinj : Set.InjOn f s := by
    intro i hi j hj heq; by_contra hij
    have h1 : 1 ≤ |α i / δ - α j / δ| := by
      rw [← sub_div, abs_div, abs_of_pos hδ0, one_le_div hδ0]; exact hsep i hi j hj hij
    have hil := Nat.floor_le (div_nonneg (hα i hi).1 hδ0.le)
    have hjl := Nat.floor_le (div_nonneg (hα j hj).1 hδ0.le)
    have hiu := Nat.lt_floor_add_one (α i / δ)
    have hju := Nat.lt_floor_add_one (α j / δ)
    change ⌊α i / δ⌋₊ = ⌊α j / δ⌋₊ at heq; rw [heq] at hil hiu
    rcases le_abs.mp h1 with h | h <;> linarith
  have hmaps : ∀ i ∈ s, f i ∈ Finset.range (⌊(1 : ℝ) / δ⌋₊ + 1) := fun i hi => by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.floor_mono (div_le_div_of_nonneg_right (hα i hi).2.le hδ0.le)
  have hcard : s.card ≤ ⌊(1 : ℝ) / δ⌋₊ + 1 :=
    (Finset.card_image_of_injOn hinj).symm.le.trans
      ((Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)).trans (Finset.card_range _).le)
  have hfl : (⌊(1 : ℝ) / δ⌋₊ : ℝ) ≤ 1 / δ := Nat.floor_le (by positivity)
  have h1le : (1 : ℝ) ≤ 1 / δ := (one_le_div hδ0).mpr hδ1
  calc (s.card : ℝ) ≤ ((⌊(1 : ℝ) / δ⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = (⌊(1 : ℝ) / δ⌋₊ : ℝ) + 1 := by push_cast; rfl
    _ ≤ 1 / δ + 1 / δ := by linarith
    _ = 2 / δ := by ring

/-- Shifted-frequency Montgomery–Vaughan bilinear bound for `1 / (α_i - (α_j + 1))`. -/
private lemma mv_shifted_plus_one_bound {ι : Type} (s : Finset ι) (α : ι → ℝ) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ m : ℤ, δ ≤ |α i - α j - m|)
    (w : ι → ℂ) :
    ‖∑ i ∈ s, ∑ j ∈ s, if i = j then (0 : ℂ)
      else w i * conj (w j) / ((α i - (α j + 1) : ℝ) : ℂ)‖ ≤
      (27 / δ) * ∑ i ∈ s, ‖w i‖ ^ 2 := by
  let τ : Type := {i : ι // i ∈ s}
  let freq : τ ⊕ τ → ℝ := Sum.elim (fun a => α a.1) (fun b => α b.1 + 1)
  let x : τ ⊕ τ → ℂ := Sum.elim (fun a => w a.1) (fun _ => 0)
  let z : τ ⊕ τ → ℂ := Sum.elim (fun _ => 0) (fun b => w b.1)
  have hgap : ∀ r t : τ ⊕ τ, r ≠ t → δ ≤ |freq r - freq t| := by
    rintro (a | a) (b | b) hne
    · simpa [freq] using hsep a.1 a.2 b.1 b.2 (fun h => hne (congrArg Sum.inl (Subtype.ext h))) 0
    · by_cases hab : a.1 = b.1
      · simp only [freq, Sum.elim_inl, Sum.elim_inr, hab]
        rw [show α b.1 - (α b.1 + 1) = -1 by ring, abs_neg, abs_one]; exact hδ1
      · simpa [freq, sub_add_eq_sub_sub] using hsep a.1 a.2 b.1 b.2 hab 1
    · by_cases hab : a.1 = b.1
      · simp only [freq, Sum.elim_inl, Sum.elim_inr, hab]
        rw [show α b.1 + 1 - α b.1 = 1 by ring, abs_one]; exact hδ1
      · have h := hsep a.1 a.2 b.1 b.2 hab (-1)
        simpa [freq, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h
    · simpa [freq] using hsep a.1 a.2 b.1 b.2 (fun h => hne (congrArg Sum.inr (Subtype.ext h))) 0
  have hinj : Function.Injective freq := fun r t heq => by
    by_contra hne; have h := hgap r t hne; rw [heq, sub_self, abs_zero] at h; linarith
  have hmv := Zeta23.MVHilbert_of_diag (by norm_num : (0 : ℝ) ≤ 13) Zeta23.MV.mvDiag_thirteen
    (τ ⊕ τ) freq (fun _ => δ) x z hinj (fun _ => hδ0) hgap
  have hnorm_x : ∑ r : τ ⊕ τ, ‖x r‖ ^ 2 / δ = (∑ i ∈ s, ‖w i‖ ^ 2) / δ := by
    rw [Fintype.sum_sum_type]
    simp only [x, Sum.elim_inl, Sum.elim_inr, norm_zero, zero_pow two_ne_zero, zero_div,
      Finset.sum_const_zero, add_zero, ← Finset.sum_div]
    rw [Finset.sum_coe_sort s (fun i => ‖w i‖ ^ 2)]
  have hnorm_z : ∑ r : τ ⊕ τ, ‖z r‖ ^ 2 / δ = (∑ i ∈ s, ‖w i‖ ^ 2) / δ := by
    rw [Fintype.sum_sum_type]
    simp only [z, Sum.elim_inl, Sum.elim_inr, norm_zero, zero_pow two_ne_zero, zero_div,
      Finset.sum_const_zero, zero_add, ← Finset.sum_div]
    rw [Finset.sum_coe_sort s (fun i => ‖w i‖ ^ 2)]
  have hmv_sum : ∑ r : τ ⊕ τ, ∑ t : τ ⊕ τ,
      (if r = t then (0 : ℂ) else x r * conj (z t) / ((freq r - freq t : ℝ) : ℂ)) =
      (∑ i ∈ s, ∑ j ∈ s, if i = j then (0 : ℂ)
        else w i * conj (w j) / ((α i - (α j + 1) : ℝ) : ℂ)) -
      ∑ i ∈ s, (w i * conj (w i)) := by
    rw [Fintype.sum_sum_type]
    have hright0 : ∑ b : τ, ∑ t : τ ⊕ τ, (if (Sum.inr b : τ ⊕ τ) = t then (0 : ℂ)
        else x (Sum.inr b) * conj (z t) / ((freq (Sum.inr b) - freq t : ℝ) : ℂ)) = 0 :=
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by split_ifs <;> simp [x]
    rw [hright0, add_zero]
    have hinner : ∀ a : τ,
        (∑ t : τ ⊕ τ, if (Sum.inl a : τ ⊕ τ) = t then (0 : ℂ)
          else x (Sum.inl a) * conj (z t) / ((freq (Sum.inl a) - freq t : ℝ) : ℂ)) =
        ∑ b : τ, w a.1 * conj (w b.1) / ((α a.1 - (α b.1 + 1) : ℝ) : ℂ) := fun a => by
      rw [Fintype.sum_sum_type]
      have hleft0 : ∑ b : τ, (if (Sum.inl a : τ ⊕ τ) = Sum.inl b then (0 : ℂ)
          else x (Sum.inl a) * conj (z (Sum.inl b)) / ((freq (Sum.inl a) - freq (Sum.inl b) : ℝ) : ℂ)) = 0 :=
        Finset.sum_eq_zero fun _ _ => by split_ifs <;> simp [z]
      rw [hleft0, zero_add]
      refine Finset.sum_congr rfl fun b _ => by simp [x, z, freq]
    simp_rw [hinner]
    rw [Finset.sum_coe_sort s (fun i => ∑ b : τ, w i * conj (w b.1) / ((α i - (α b.1 + 1) : ℝ) : ℂ))]
    have hinner2 : ∀ i ∈ s, (∑ b : τ, w i * conj (w b.1) / ((α i - (α b.1 + 1) : ℝ) : ℂ)) =
        (∑ j ∈ s, if i = j then (0 : ℂ) else w i * conj (w j) / ((α i - (α j + 1) : ℝ) : ℂ)) -
        w i * conj (w i) := fun i hi => by
      rw [Finset.sum_coe_sort s (fun j => w i * conj (w j) / ((α i - (α j + 1) : ℝ) : ℂ)),
        ← Finset.add_sum_erase s _ hi,
        ← Finset.add_sum_erase s (fun j => if i = j then (0 : ℂ)
          else w i * conj (w j) / ((α i - (α j + 1) : ℝ) : ℂ)) hi]
      simp only [↓reduceIte, zero_add]
      have hden : ((α i - (α i + 1) : ℝ) : ℂ) = -1 := by push_cast; ring
      rw [hden, div_neg, div_one, add_comm, sub_eq_add_neg]
      congr 1
      refine Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (Ne.symm (Finset.mem_erase.mp hj).1)]
    rw [Finset.sum_congr rfl hinner2, Finset.sum_sub_distrib]
  rw [hmv_sum, hnorm_x, hnorm_z] at hmv
  have hsq_nn : 0 ≤ (∑ i ∈ s, ‖w i‖ ^ 2) / δ := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hδ0.le
  rw [mul_assoc, Real.mul_self_sqrt hsq_nn] at hmv
  have hdiag : ‖∑ i ∈ s, w i * conj (w i)‖ ≤ (1 / δ) * ∑ i ∈ s, ‖w i‖ ^ 2 := by
    calc ‖∑ i ∈ s, w i * conj (w i)‖ ≤ ∑ i ∈ s, ‖w i * conj (w i)‖ := norm_sum_le _ _
      _ = ∑ i ∈ s, ‖w i‖ ^ 2 := Finset.sum_congr rfl fun i _ => by rw [norm_mul, Complex.norm_conj, sq]
      _ ≤ (1 / δ) * ∑ i ∈ s, ‖w i‖ ^ 2 := by
          have h1 : (1 : ℝ) ≤ 1 / δ := (one_le_div hδ0).mpr hδ1
          have hnn : 0 ≤ ∑ i ∈ s, ‖w i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          nlinarith
  have htri : ‖∑ i ∈ s, ∑ j ∈ s, if i = j then (0 : ℂ)
        else w i * conj (w j) / ((α i - (α j + 1) : ℝ) : ℂ)‖ ≤
      ‖(∑ i ∈ s, ∑ j ∈ s, if i = j then (0 : ℂ)
        else w i * conj (w j) / ((α i - (α j + 1) : ℝ) : ℂ)) - ∑ i ∈ s, w i * conj (w i)‖ +
      ‖∑ i ∈ s, w i * conj (w i)‖ := by
    simpa using norm_add_le ((∑ i ∈ s, ∑ j ∈ s, if i = j then (0 : ℂ)
      else w i * conj (w j) / ((α i - (α j + 1) : ℝ) : ℂ)) - ∑ i ∈ s, w i * conj (w i))
      (∑ i ∈ s, w i * conj (w i))
  linarith [hmv, hdiag, htri, show 2 * (13 : ℝ) * ((∑ i ∈ s, ‖w i‖ ^ 2) / δ) + (1 / δ) * ∑ i ∈ s, ‖w i‖ ^ 2 =
    (27 / δ) * ∑ i ∈ s, ‖w i‖ ^ 2 by ring]

/-- Core `1 / sin(π (α_i - α_j))` quadratic-form bound via `MVDiag 13`, `MVHilbert 26`, and `cscPiRem`. -/
private lemma sin_pi_quadratic_bound {ι : Type} (s : Finset ι) (α : ι → ℝ) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hα : ∀ i ∈ s, 0 ≤ α i ∧ α i < 1)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ m : ℤ, δ ≤ |α i - α j - m|)
    (w : ι → ℂ) :
    ‖∑ i ∈ s, ∑ j ∈ s, if i = j then (0 : ℂ)
      else w i * conj (w j) / ((Real.sin (π * (α i - α j)) : ℝ) : ℂ)‖ ≤
      (29 / δ) * ∑ i ∈ s, ‖w i‖ ^ 2 := by
  let T1 : ℂ := ∑ i ∈ s, ∑ j ∈ s, if i = j then (0 : ℂ) else w i * conj (w j) / ((α i - α j : ℝ) : ℂ)
  let T2 : ℂ := ∑ i ∈ s, ∑ j ∈ s, if i = j then (0 : ℂ) else w i * conj (w j) / ((α i - (α j + 1) : ℝ) : ℂ)
  let T3 : ℂ := ∑ i ∈ s, ∑ j ∈ s, if i = j then (0 : ℂ) else w i * conj (w j) / ((α i + 1 - α j : ℝ) : ℂ)
  let TR : ℂ := ∑ i ∈ s, ∑ j ∈ s, if i = j then (0 : ℂ) else w i * conj (w j) * ((cscPiRem (α i - α j) : ℝ) : ℂ)
  have hdecomp :
      (∑ i ∈ s, ∑ j ∈ s, if i = j then (0 : ℂ)
        else w i * conj (w j) / ((Real.sin (π * (α i - α j)) : ℝ) : ℂ)) =
      ((π : ℂ)⁻¹) * T1 - ((π : ℂ)⁻¹) * T2 - ((π : ℂ)⁻¹) * T3 + TR := by
    simp only [T1, T2, T3, TR, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte, cscPiRem]
      push_cast
      rw [show (π : ℂ) * (1 - ((α i : ℂ) - (α j : ℂ))) = -((π : ℂ) * ((α i : ℂ) - ((α j : ℂ) + 1))) by ring,
        show (π : ℂ) * (1 + ((α i : ℂ) - (α j : ℂ))) = (π : ℂ) * ((α i : ℂ) + 1 - (α j : ℂ)) by ring,
        inv_neg]
      simp only [div_eq_mul_inv, mul_inv]; ring
  have hT1 : ‖T1‖ ≤ (13 / δ) * ∑ i ∈ s, ‖w i‖ ^ 2 := by
    let τ : Type := {i : ι // i ∈ s}
    have hgap : ∀ r t : τ, r ≠ t → δ ≤ |α r.1 - α t.1| := fun r t hne => by
      simpa using hsep r.1 r.2 t.1 t.2 (fun h => hne (Subtype.ext h)) 0
    have hinj : Function.Injective (fun r : τ => α r.1) := fun r t heq => by
      by_contra hne; have h := hgap r t hne; dsimp only at heq; rw [heq, sub_self, abs_zero] at h; linarith
    have hmv := Zeta23.MV.mvDiag_thirteen τ (fun r => α r.1) (fun _ => δ) (fun r => w r.1)
      hinj (fun _ => hδ0) hgap
    have hL : (∑ r : τ, ∑ t : τ, if r = t then (0 : ℂ) else w r.1 * conj (w t.1) / ((α r.1 - α t.1 : ℝ) : ℂ)) = T1 := by
      have h1 : ∀ r : τ, (∑ t : τ, if r = t then (0 : ℂ) else w r.1 * conj (w t.1) / ((α r.1 - α t.1 : ℝ) : ℂ)) =
          ∑ j ∈ s, if r.1 = j then (0 : ℂ) else w r.1 * conj (w j) / ((α r.1 - α j : ℝ) : ℂ) := fun r => by
        rw [← Finset.sum_coe_sort s (fun j => if r.1 = j then (0 : ℂ) else w r.1 * conj (w j) / ((α r.1 - α j : ℝ) : ℂ))]
        exact Finset.sum_congr rfl fun t _ => by
          by_cases h : r.1 = t.1
          · have hrt : r = t := Subtype.ext h
            rw [ite_eq_left hrt, ite_eq_left h]
          · have hrt : r ≠ t := fun he => h (congrArg Subtype.val he)
            rw [ite_eq_right hrt, ite_eq_right h]
      simp_rw [h1]
      exact Finset.sum_coe_sort s (fun i => ∑ j ∈ s, if i = j then (0 : ℂ) else w i * conj (w j) / ((α i - α j : ℝ) : ℂ))
    have hR : ∑ r : τ, ‖w r.1‖ ^ 2 / δ = (∑ i ∈ s, ‖w i‖ ^ 2) / δ := by
      rw [← Finset.sum_div, Finset.sum_coe_sort s (fun i => ‖w i‖ ^ 2)]
    rw [hL, hR] at hmv
    linarith [show (13 : ℝ) * ((∑ i ∈ s, ‖w i‖ ^ 2) / δ) = (13 / δ) * ∑ i ∈ s, ‖w i‖ ^ 2 by ring]
  have hT2 : ‖T2‖ ≤ (27 / δ) * ∑ i ∈ s, ‖w i‖ ^ 2 :=
    mv_shifted_plus_one_bound s α hδ0 hδ1 hsep w
  have hT3 : ‖T3‖ ≤ (27 / δ) * ∑ i ∈ s, ‖w i‖ ^ 2 := by
    have hconj : conj T3 = -T2 := by
      simp only [T3, T2, map_sum, ← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, Ne.symm hij, ↓reduceIte, map_div₀, map_mul, RingHomCompTriple.comp_apply,
          RingHom.id_apply, Complex.conj_ofReal]
        rw [show ((α j + 1 - α i : ℝ) : ℂ) = -((α i - (α j + 1) : ℝ) : ℂ) by push_cast; ring,
          div_neg, mul_comm (conj (w j)) (w i)]
    rw [← Complex.norm_conj, hconj, norm_neg]; exact hT2
  have hTR : ‖TR‖ ≤ (6 / δ) * ∑ i ∈ s, ‖w i‖ ^ 2 := by
    have hcard := card_le_two_div_of_separated s α hδ0 hδ1 hα (fun i hi j hj hij => by
      simpa using hsep i hi j hj hij 0)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖w i‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    calc ‖TR‖ ≤ ∑ i ∈ s, ‖∑ j ∈ s, if i = j then (0 : ℂ)
            else w i * conj (w j) * ((cscPiRem (α i - α j) : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ s, ∑ j ∈ s, 3 * (‖w i‖ * ‖w j‖) := by
          refine Finset.sum_le_sum fun i hi => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
          by_cases hij : i = j
          · simp only [hij, ↓reduceIte, norm_zero]; positivity
          · simp only [hij, ↓reduceIte, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
            have hne : α i - α j ≠ 0 := fun h0 => by
              have h := hsep i hi j hj hij 0; simp [h0] at h; linarith
            have habs : |α i - α j| < 1 := abs_lt.mpr ⟨by linarith [(hα i hi).1, (hα j hj).2],
              by linarith [(hα i hi).2, (hα j hj).1]⟩
            have hr := abs_cscPiRem_le_three hne habs
            nlinarith [mul_nonneg (norm_nonneg (w i)) (norm_nonneg (w j))]
      _ = 3 * (∑ i ∈ s, ‖w i‖) ^ 2 := by
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ 3 * ((s.card : ℝ) * ∑ i ∈ s, ‖w i‖ ^ 2) := by
          exact mul_le_mul_of_nonneg_left hcs (by norm_num)
      _ ≤ 3 * ((2 / δ) * ∑ i ∈ s, ‖w i‖ ^ 2) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by norm_num)
      _ = (6 / δ) * ∑ i ∈ s, ‖w i‖ ^ 2 := by ring
  rw [hdecomp]
  have hpi_pos : 0 < π := Real.pi_pos
  have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
  have hnorm_pi : ‖((π : ℂ)⁻¹)‖ = π⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hpi_pos.le]
  have htri : ‖((π : ℂ)⁻¹) * T1 - ((π : ℂ)⁻¹) * T2 - ((π : ℂ)⁻¹) * T3 + TR‖ ≤
      π⁻¹ * ‖T1‖ + π⁻¹ * ‖T2‖ + π⁻¹ * ‖T3‖ + ‖TR‖ := by
    have ha := norm_add_le (((π : ℂ)⁻¹) * T1 - ((π : ℂ)⁻¹) * T2 - ((π : ℂ)⁻¹) * T3) TR
    have hb := norm_sub_le (((π : ℂ)⁻¹) * T1 - ((π : ℂ)⁻¹) * T2) (((π : ℂ)⁻¹) * T3)
    have hc := norm_sub_le (((π : ℂ)⁻¹) * T1) (((π : ℂ)⁻¹) * T2)
    rw [norm_mul, hnorm_pi, norm_mul, hnorm_pi] at hc
    rw [norm_mul, hnorm_pi] at hb
    linarith only [ha, hb, hc]
  have hsum_nn : 0 ≤ (∑ i ∈ s, ‖w i‖ ^ 2) / δ := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hδ0.le
  have hconst : 67 * π⁻¹ + 6 ≤ 29 := by
    have hinv : π⁻¹ < 1 / 3 := by
      rw [inv_lt_comm₀ hpi_pos (by norm_num : (0 : ℝ) < 1 / 3)]; norm_num; exact hpi3
    linarith
  have h1 := mul_le_mul_of_nonneg_left hT1 (by positivity : 0 ≤ π⁻¹)
  have h2 := mul_le_mul_of_nonneg_left hT2 (by positivity : 0 ≤ π⁻¹)
  have h3 := mul_le_mul_of_nonneg_left hT3 (by positivity : 0 ≤ π⁻¹)
  have hcomb : π⁻¹ * ((13 / δ) * ∑ i ∈ s, ‖w i‖ ^ 2) + π⁻¹ * ((27 / δ) * ∑ i ∈ s, ‖w i‖ ^ 2) +
      π⁻¹ * ((27 / δ) * ∑ i ∈ s, ‖w i‖ ^ 2) + (6 / δ) * ∑ i ∈ s, ‖w i‖ ^ 2 =
      (67 * π⁻¹ + 6) * ((∑ i ∈ s, ‖w i‖ ^ 2) / δ) := by ring
  calc _ ≤ (67 * π⁻¹ + 6) * ((∑ i ∈ s, ‖w i‖ ^ 2) / δ) := by linarith only [htri, h1, h2, h3, hTR, hcomb]
    _ ≤ 29 * ((∑ i ∈ s, ‖w i‖ ^ 2) / δ) := by nlinarith only [hconst, hsum_nn]
    _ = (29 / δ) * ∑ i ∈ s, ‖w i‖ ^ 2 := by ring

/-! ## 3. Log-Free Montgomery–Vaughan Dual & Primal Additive Large Sieves -/

/-- **Log-Free Montgomery–Vaughan Dual Additive Large Sieve (Exact Length `1 · L`, `C_ALS = 29`):** -/
theorem montgomery_vaughan_dual_large_sieve {ι : Type} (s : Finset ι) (α : ι → ℝ) {δ : ℝ}
    (hδ0 : 0 < δ)
    (hα : ∀ i ∈ s, 0 ≤ α i ∧ α i < 1)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ m : ℤ, δ ≤ |α i - α j - m|)
    (M L : ℕ) (c : ι → ℂ) :
    ∑ n ∈ Finset.Ico M (M + L), ‖∑ i ∈ s, c i * bvExp ((n : ℝ) * α i)‖ ^ 2 ≤
      ((L : ℝ) + 29 / δ) * ∑ i ∈ s, ‖c i‖ ^ 2 := by
  let c' : ι → ℂ := fun i => c i * bvExp ((M : ℝ) * α i)
  have hc'_norm : ∀ i, ‖c' i‖ = ‖c i‖ := fun i => by simp [c', norm_bvExp]
  have hshift : ∑ n ∈ Finset.Ico M (M + L), ‖∑ i ∈ s, c i * bvExp ((n : ℝ) * α i)‖ ^ 2 =
      ∑ k ∈ Finset.range L, ‖∑ i ∈ s, c' i * bvExp ((k : ℝ) * α i)‖ ^ 2 := by
    symm
    refine Finset.sum_bij (fun k _ => M + k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega
    · intro k₁ _ k₂ _ h; omega
    · intro n hn; rw [Finset.mem_Ico] at hn; exact ⟨n - M, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _
      refine congrArg (fun z : ℂ => ‖z‖ ^ 2) (Finset.sum_congr rfl fun i _ => ?_)
      have harg : ((M + k : ℕ) : ℝ) * α i = (M : ℝ) * α i + (k : ℝ) * α i := by push_cast; ring
      dsimp only [c']
      rw [harg, bvExp_add, mul_assoc]
  have hsum_c' : ∑ i ∈ s, ‖c i‖ ^ 2 = ∑ i ∈ s, ‖c' i‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [hc'_norm]
  rw [hshift, hsum_c']
  let off : ℂ := ∑ i ∈ s, ∑ j ∈ s, if i = j then (0 : ℂ)
    else c' i * conj (c' j) * ∑ k ∈ Finset.range L, bvExp ((k : ℝ) * (α i - α j))
  have hexp : ((∑ k ∈ Finset.range L, ‖∑ i ∈ s, c' i * bvExp ((k : ℝ) * α i)‖ ^ 2 : ℝ) : ℂ) =
      ((L : ℝ) * ∑ i ∈ s, ‖c' i‖ ^ 2 : ℝ) + off := by
    push_cast
    have hsq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * conj z := fun z => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    simp_rw [hsq]
    calc ∑ k ∈ Finset.range L, (∑ i ∈ s, c' i * bvExp ((k : ℝ) * α i)) *
            conj (∑ j ∈ s, c' j * bvExp ((k : ℝ) * α j))
        = ∑ k ∈ Finset.range L, ∑ i ∈ s, ∑ j ∈ s,
            c' i * conj (c' j) * bvExp ((k : ℝ) * (α i - α j)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, conj_bvExp, sub_eq_add_neg, mul_add, bvExp_add, ← mul_neg]; ring
      _ = ∑ i ∈ s, ∑ j ∈ s, c' i * conj (c' j) * ∑ k ∈ Finset.range L, bvExp ((k : ℝ) * (α i - α j)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      _ = (∑ i ∈ s, (L : ℂ) * (c' i * conj (c' i))) + off := by
          simp only [off, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [← Finset.add_sum_erase s _ hi, ← Finset.add_sum_erase s (fun j => if i = j then (0 : ℂ)
            else c' i * conj (c' j) * ∑ k ∈ Finset.range L, bvExp ((k : ℝ) * (α i - α j))) hi]
          simp only [sub_self, mul_zero, bvExp_zero, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, mul_one, ↓reduceIte, zero_add]
          rw [mul_comm (c' i * conj (c' i)) (L : ℂ)]
          congr 1
          exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (Ne.symm (Finset.mem_erase.mp hj).1)]
      _ = (L : ℂ) * (∑ i ∈ s, c' i * conj (c' i)) + off := by rw [Finset.mul_sum]
  have hreal : ∑ k ∈ Finset.range L, ‖∑ i ∈ s, c' i * bvExp ((k : ℝ) * α i)‖ ^ 2 =
      (L : ℝ) * (∑ i ∈ s, ‖c' i‖ ^ 2) + off.re := by
    simpa only [Complex.ofReal_re, Complex.add_re] using congrArg Complex.re hexp
  rw [hreal]
  suffices hoff_le : ‖off‖ ≤ (29 / δ) * ∑ i ∈ s, ‖c' i‖ ^ 2 by
    linarith [Complex.re_le_norm off,
      show ((L : ℝ) + 29 / δ) * ∑ i ∈ s, ‖c' i‖ ^ 2 =
        (L : ℝ) * ∑ i ∈ s, ‖c' i‖ ^ 2 + (29 / δ) * ∑ i ∈ s, ‖c' i‖ ^ 2 by ring]
  by_cases hδ1 : δ ≤ 1
  · let u : ι → ℂ := fun i => c' i * bvExp (((L : ℝ) - 1 / 2) * α i)
    let v : ι → ℂ := fun i => c' i * bvExp (-(1 / 2 : ℝ) * α i)
    have hu_norm : ∀ i, ‖u i‖ = ‖c' i‖ := fun i => by simp [u, norm_bvExp]
    have hv_norm : ∀ i, ‖v i‖ = ‖c' i‖ := fun i => by simp [v, norm_bvExp]
    have hoff_eq : off = ((2 * Complex.I : ℂ)⁻¹) *
        ((∑ i ∈ s, ∑ j ∈ s, if i = j then (0 : ℂ)
            else u i * conj (u j) / ((Real.sin (π * (α i - α j)) : ℝ) : ℂ)) -
         (∑ i ∈ s, ∑ j ∈ s, if i = j then (0 : ℂ)
            else v i * conj (v j) / ((Real.sin (π * (α i - α j)) : ℝ) : ℂ))) := by
      simp only [off, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ↓reduceIte]
        have hne : α i - α j ≠ 0 := fun h0 => by
          have h := hsep i hi j hj hij 0; simp [h0] at h; linarith
        have habs : |α i - α j| < 1 := abs_lt.mpr ⟨by linarith [(hα i hi).1, (hα j hj).2],
          by linarith [(hα i hi).2, (hα j hj).1]⟩
        rw [← Finset.mul_sum, geom_sum_bvExp_eq_div_sin L hne habs]
        have huij : u i * conj (u j) = c' i * conj (c' j) * bvExp (((L : ℝ) - 1 / 2) * (α i - α j)) := by
          simp only [u, map_mul, conj_bvExp]
          rw [show ((L : ℝ) - 1 / 2) * (α i - α j) = ((L : ℝ) - 1 / 2) * α i + -(((L : ℝ) - 1 / 2) * α j) by ring,
            bvExp_add]; ring
        have hvij : v i * conj (v j) = c' i * conj (c' j) * bvExp (-(1 / 2 : ℝ) * (α i - α j)) := by
          simp only [v, map_mul, conj_bvExp]
          rw [show -(1 / 2 : ℝ) * (α i - α j) = -(1 / 2 : ℝ) * α i + -(-(1 / 2 : ℝ) * α j) by ring,
            bvExp_add]; ring
        rw [huij, hvij]; simp only [div_eq_mul_inv, mul_inv]; ring
    rw [hoff_eq, norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
    have hbu := sin_pi_quadratic_bound s α hδ0 hδ1 hα hsep u
    have hbv := sin_pi_quadratic_bound s α hδ0 hδ1 hα hsep v
    have hsu : ∑ i ∈ s, ‖u i‖ ^ 2 = ∑ i ∈ s, ‖c' i‖ ^ 2 := Finset.sum_congr rfl fun i _ => by rw [hu_norm]
    have hsv : ∑ i ∈ s, ‖v i‖ ^ 2 = ∑ i ∈ s, ‖c' i‖ ^ 2 := Finset.sum_congr rfl fun i _ => by rw [hv_norm]
    rw [hsu] at hbu
    rw [hsv] at hbv
    have htri := norm_sub_le
      (∑ i ∈ s, ∑ j ∈ s, if i = j then (0 : ℂ)
        else u i * conj (u j) / ((Real.sin (π * (α i - α j)) : ℝ) : ℂ))
      (∑ i ∈ s, ∑ j ∈ s, if i = j then (0 : ℂ)
        else v i * conj (v j) / ((Real.sin (π * (α i - α j)) : ℝ) : ℂ))
    linarith
  · have hoff0 : off = 0 := Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => by
      by_cases hij : i = j
      · simp [hij]
      · exfalso
        have h1 := hsep i hi j hj hij 0
        have h2 : |α i - α j| < 1 := abs_lt.mpr ⟨by linarith [(hα i hi).1, (hα j hj).2],
          by linarith [(hα i hi).2, (hα j hj).1]⟩
        simp only [Int.cast_zero, sub_zero] at h1; linarith
    rw [hoff0, norm_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- **Log-Free Montgomery–Vaughan Primal Additive Large Sieve (`C_ALS = 29`, Exact Length `1 · L`):** -/
theorem montgomery_vaughan_additive_large_sieve {ι : Type} (s : Finset ι) (α : ι → ℝ) {δ : ℝ}
    (hδ0 : 0 < δ)
    (hα : ∀ i ∈ s, 0 ≤ α i ∧ α i < 1)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ m : ℤ, δ ≤ |α i - α j - m|)
    (M L : ℕ) (a : ℕ → ℂ) :
    ∑ i ∈ s, ‖∑ n ∈ Finset.Ico M (M + L), a n * bvExp ((n : ℝ) * α i)‖ ^ 2 ≤
      ((L : ℝ) + 29 / δ) * ∑ n ∈ Finset.Ico M (M + L), ‖a n‖ ^ 2 := by
  let τ : Type := {i : ι // i ∈ s}
  let mat : τ → Fin L → ℂ := fun i k => bvExp (((M + k.val : ℕ) : ℝ) * α i.1)
  have hIco_fin : ∀ {β : Type} [AddCommMonoid β] (f : ℕ → β),
      ∑ n ∈ Finset.Ico M (M + L), f n = ∑ k : Fin L, f (M + k.val) := fun f => by
    rw [Fin.sum_univ_eq_sum_range (fun k => f (M + k))]
    symm
    refine Finset.sum_bij (fun k _ => M + k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega
    · intro k₁ _ k₂ _ h; omega
    · intro n hn; rw [Finset.mem_Ico] at hn; exact ⟨n - M, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  have hdual : ∀ c : τ → ℂ,
      ∑ k : Fin L, ‖∑ i : τ, c i * mat i k‖ ^ 2 ≤ ((L : ℝ) + 29 / δ) * ∑ i : τ, ‖c i‖ ^ 2 := by
    intro c
    let cFull : ι → ℂ := fun i => if hi : i ∈ s then c ⟨i, hi⟩ else 0
    have hd := montgomery_vaughan_dual_large_sieve s α hδ0 hα hsep M L cFull
    have hL : ∑ k : Fin L, ‖∑ i : τ, c i * mat i k‖ ^ 2 =
        ∑ n ∈ Finset.Ico M (M + L), ‖∑ i ∈ s, cFull i * bvExp ((n : ℝ) * α i)‖ ^ 2 := by
      rw [hIco_fin (fun n => ‖∑ i ∈ s, cFull i * bvExp ((n : ℝ) * α i)‖ ^ 2)]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1; congr 1
      rw [← Finset.sum_coe_sort s (fun i => cFull i * bvExp (((M + k.val : ℕ) : ℝ) * α i))]
      exact Finset.sum_congr rfl fun i _ => by simp [cFull, i.2, mat]
    have hR : ∑ i : τ, ‖c i‖ ^ 2 = ∑ i ∈ s, ‖cFull i‖ ^ 2 := by
      rw [← Finset.sum_coe_sort s (fun i => ‖cFull i‖ ^ 2)]
      exact Finset.sum_congr rfl fun i _ => by simp [cFull, i.2]
    rw [hL, hR]; exact hd
  have hprim := matrix_l2_duality mat (by positivity) hdual (fun k : Fin L => a (M + k.val))
  rw [← Finset.sum_coe_sort s (fun i => ‖∑ n ∈ Finset.Ico M (M + L), a n * bvExp ((n : ℝ) * α i)‖ ^ 2),
    hIco_fin (fun n => ‖a n‖ ^ 2)]
  refine (le_of_eq ?_).trans hprim
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1; congr 1
  rw [hIco_fin (fun n => a n * bvExp ((n : ℝ) * α i.1))]
  exact Finset.sum_congr rfl fun k _ => by dsimp only [mat]; ring

/-! ## 4. Reduced-Fraction Farey Additive Large Sieve (Full & Dyadic Shells) -/

/-- Bridge between `LibGL2.addCharMod q' (n * y)` and `bvExp (n * unitFrequency y)`. -/
lemma addCharMod_mul_eq_bvExp {q' : ℕ} [NeZero q'] (n : ℕ) (y : (ZMod q')ˣ) :
    addCharMod q' ((n : ZMod q') * (y : ZMod q')) =
      bvExp ((n : ℝ) * (unitFrequency y : ℝ)) := by
  have hcast : (n : ZMod q') * (y : ZMod q') = (((n * y.val.val : ℕ) : ℤ) : ZMod q') := by simp
  rw [hcast, addCharMod_intCast (NeZero.ne q')]
  unfold bvExp unitFrequency; push_cast; congr 1; ring

/-- Per-modulus reduced-fraction exponential energy `∑_{y ∈ (ZMod q')ˣ} ‖∑_{n ∈ S} a_n e(n y / q')‖^2`. -/
noncomputable def unitExpEnergy (q' : ℕ) (S : Finset ℕ) (a : ℕ → ℂ) : ℝ :=
  if hq : q' = 0 then 0 else
    letI : NeZero q' := ⟨hq⟩
    ∑ y : (ZMod q')ˣ, ‖∑ n ∈ S, a n * addCharMod q' ((n : ZMod q') * (y : ZMod q'))‖ ^ 2

lemma unitExpEnergy_nonneg (q' : ℕ) (S : Finset ℕ) (a : ℕ → ℂ) : 0 ≤ unitExpEnergy q' S a := by
  unfold unitExpEnergy; split_ifs
  · exact le_rfl
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma unitExpEnergy_eq_bvExp {q' : ℕ} [NeZero q'] (S : Finset ℕ) (a : ℕ → ℂ) :
    unitExpEnergy q' S a =
      ∑ y : (ZMod q')ˣ, ‖∑ n ∈ S, a n * bvExp ((n : ℝ) * (unitFrequency y : ℝ))‖ ^ 2 := by
  unfold unitExpEnergy
  rw [dite_eq_right (NeZero.ne q')]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1; congr 1
  exact Finset.sum_congr rfl fun n _ => by rw [addCharMod_mul_eq_bvExp]

/-- **Unconditional Pure-Mathlib Reduced-Fraction Farey Additive Large Sieve (`C_ALS = 29`):** -/
theorem farey_additive_large_sieve {Q' : ℕ} (hQ' : 1 ≤ Q') (M L : ℕ) (a : ℕ → ℂ) :
    ∑ q' ∈ Finset.Icc 1 Q', unitExpEnergy q' (Finset.Ico M (M + L)) a ≤
      ((L : ℝ) + 29 * (Q' : ℝ) ^ 2) * ∑ n ∈ Finset.Ico M (M + L), ‖a n‖ ^ 2 := by
  let s : Finset ℚ := Finset.univ.image (fareyFrequency (Q := Q'))
  have hs : ∀ r ∈ s, 0 ≤ r ∧ r < 1 ∧ r.den ≤ Q' := by
    intro r hr
    obtain ⟨⟨q, u⟩, _, rfl⟩ := Finset.mem_image.mp hr
    exact ⟨(unitFrequency_bounds u).1, (unitFrequency_bounds u).2, by
      rw [fareyFrequency, unitFrequency_den]; omega⟩
  have hδ0 : (0 : ℝ) < 1 / ((Q' ^ 2 : ℕ) : ℝ) := by positivity
  have hals := montgomery_vaughan_additive_large_sieve s (fun r : ℚ => (r : ℝ)) hδ0
    (fun r hr => ⟨by exact_mod_cast (hs r hr).1, by exact_mod_cast (hs r hr).2.1⟩)
    (fun r hr t ht hrt m => rational_frequency_separation
      ⟨(hs r hr).1, (hs r hr).2.1⟩ ⟨(hs t ht).1, (hs t ht).2.1⟩ hrt
      (hs r hr).2.2 (hs t ht).2.2 m) M L a
  have hconst : (L : ℝ) + 29 / (1 / ((Q' ^ 2 : ℕ) : ℝ)) = (L : ℝ) + 29 * (Q' : ℝ) ^ 2 := by
    push_cast; field_simp
  rw [hconst] at hals
  refine (le_of_eq ?_).trans hals
  have hfin : ∑ q' ∈ Finset.Icc 1 Q', unitExpEnergy q' (Finset.Ico M (M + L)) a =
      ∑ q : Fin Q', ∑ y : (ZMod (q.val + 1))ˣ,
        ‖∑ n ∈ Finset.Ico M (M + L), a n * bvExp ((n : ℝ) * (unitFrequency y : ℝ))‖ ^ 2 := by
    symm
    refine Finset.sum_bij (fun (q : Fin Q') _ => q.val + 1)
      (fun q _ => Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ h => Fin.ext (by omega))
      (fun q' hq' => ⟨⟨q' - 1, by have := Finset.mem_Icc.mp hq'; omega⟩, Finset.mem_univ _,
        by dsimp only; have := Finset.mem_Icc.mp hq'; omega⟩)
      (fun q _ => (unitExpEnergy_eq_bvExp (q' := q.val + 1) _ _).symm)
  rw [hfin]; dsimp only [s]
  rw [Finset.sum_image (fareyFrequency_injective Q').injOn, Fintype.sum_sigma]; rfl

/-- **Dyadic-Shell Farey Additive Large Sieve on `q' ∈ [Q', 2 Q')` (and Arbitrary `S ⊆ [M, M+L)`):** -/
theorem dyadic_farey_additive_large_sieve {Q' : ℕ} (hQ' : 1 ≤ Q')
    {M L : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Ico M (M + L)) (a : ℕ → ℂ) :
    ∑ q' ∈ Finset.Ico Q' (2 * Q'), unitExpEnergy q' S a ≤
      ((L : ℝ) + 116 * (Q' : ℝ) ^ 2) * ∑ n ∈ S, ‖a n‖ ^ 2 := by
  let aS : ℕ → ℂ := fun n => if n ∈ S then a n else 0
  have henergy_eq : ∀ q' : ℕ, unitExpEnergy q' S a = unitExpEnergy q' (Finset.Ico M (M + L)) aS := by
    intro q'
    unfold unitExpEnergy
    split_ifs with hq
    · rfl
    · let _ : NeZero q' := ⟨hq⟩
      refine Finset.sum_congr rfl fun y _ => ?_
      congr 1; congr 1
      rw [← Finset.sum_subset hS]
      · exact Finset.sum_congr rfl fun n hn => by simp [aS, hn]
      · intro n _ hnot; simp [aS, hnot]
  have hnorm_aS : ∑ n ∈ Finset.Ico M (M + L), ‖aS n‖ ^ 2 = ∑ n ∈ S, ‖a n‖ ^ 2 := by
    rw [← Finset.sum_subset hS]
    · exact Finset.sum_congr rfl fun n hn => by simp [aS, hn]
    · intro n _ hnot; simp [aS, hnot]
  have hsub : Finset.Ico Q' (2 * Q') ⊆ Finset.Icc 1 (2 * Q') := fun q' hq' => by
    rw [Finset.mem_Ico] at hq'; rw [Finset.mem_Icc]; omega
  have hals := farey_additive_large_sieve (Q' := 2 * Q') (by omega) M L aS
  rw [hnorm_aS, show (L : ℝ) + 29 * ((2 * Q' : ℕ) : ℝ) ^ 2 = (L : ℝ) + 116 * (Q' : ℝ) ^ 2 by
    push_cast; ring] at hals
  calc ∑ q' ∈ Finset.Ico Q' (2 * Q'), unitExpEnergy q' S a
      = ∑ q' ∈ Finset.Ico Q' (2 * Q'), unitExpEnergy q' (Finset.Ico M (M + L)) aS :=
          Finset.sum_congr rfl fun q' _ => henergy_eq q'
    _ ≤ ∑ q' ∈ Finset.Icc 1 (2 * Q'), unitExpEnergy q' (Finset.Ico M (M + L)) aS :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun q' _ _ => unitExpEnergy_nonneg _ _ _
    _ ≤ ((L : ℝ) + 116 * (Q' : ℝ) ^ 2) * ∑ n ∈ S, ‖a n‖ ^ 2 := hals

/-! ## 5. Concrete Non-Vacuity Witnesses -/

/-- **Witness 1 (Concrete Log-Free Farey ALS at `Q' = 3, M = 10, L = 5`):** -/
example :
    ∑ q' ∈ Finset.Icc 1 3, unitExpEnergy q' (Finset.Ico 10 15) (fun n => ((n : ℝ) : ℂ)) ≤
      ((5 : ℝ) + 29 * (3 : ℝ) ^ 2) * ∑ n ∈ Finset.Ico (10 : ℕ) 15, ‖((n : ℝ) : ℂ)‖ ^ 2 :=
  farey_additive_large_sieve (Q' := 3) (by omega) 10 5 (fun n => ((n : ℝ) : ℂ))

/-- **Witness 2 (Concrete Dyadic-Shell Farey ALS on `q' ∈ [2, 4)` with prime support `{2, 3, 5, 7}`):** -/
example :
    ∑ q' ∈ Finset.Ico 2 4, unitExpEnergy q' ({2, 3, 5, 7} : Finset ℕ) (fun _ => (1 : ℂ)) ≤
      ((6 : ℝ) + 116 * (2 : ℝ) ^ 2) * ∑ _n ∈ ({2, 3, 5, 7} : Finset ℕ), ‖(1 : ℂ)‖ ^ 2 :=
  dyadic_farey_additive_large_sieve (Q' := 2) (by omega) (M := 2) (L := 6)
    (S := {2, 3, 5, 7}) (by decide) (fun _ => (1 : ℂ))

end Foundations.LibGL2Gamma1
