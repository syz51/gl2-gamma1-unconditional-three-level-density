/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Foundations.LibGL2.Weight2Petersson.HeckePoincareCont

/-!
# Exact `s = 0` Evaluation, Holomorphicity, Cusp Vanishing & Classical `q`-Expansion (`k = 2`)

Evaluates the Hecke `s`-continued weight-`2` Poincaré series `poincareWeight2CuspCont q χ α m z s`
at `s = 0` at every cusp `α ∈ SL(2, ℤ)`:

* `poincareWeight2CuspZeroCoeff` & `norm_poincareWeight2CuspZeroCoeff_le`: `O_{q,m}(n)` bound.
* `poincareWeight2CuspCont_zero_eq_tsum_pnat`: exact `s = 0` cusp-`α` holomorphic `q`-series.
* `mdifferentiable_poincareWeight2Cont_zero`: `MDifferentiable 𝓘(ℂ) 𝓘(ℂ)` on `ℍ`.
* `isZeroAtImInfty_poincareWeight2Cont_zero_slash`: exponential vanishing at EVERY cusp `α ∈ SL(2, ℤ)`.
* `cuspedKloostermanSum_one_eq`: exact character orthogonality at `α = 1` (`q ∣ c` and `q ∣ n`).
* `poincareWeight2Coeff` & `poincareWeight2Cont_zero_eq_qseries`: exact `1`-periodic `q`-series
  with classical Kloosterman–Bessel `J₁` Fourier coefficients.
-/

set_option autoImplicit false

namespace Foundations.LibGL2.Weight2Petersson

open Complex Real MeasureTheory Set Filter Topology Finset
open UpperHalfPlane ModularForm ModularGroup CongruenceSubgroup Matrix.SpecialLinearGroup
open Foundations.LibGL2
open scoped MatrixGroups Modular ModularForm Real BigOperators ComplexConjugate Manifold

/-! ## 1. Exact `s = 0` Cusp-`α` `q`-Expansion, Holomorphicity & Cusp Vanishing -/

open Classical in
/-- The `n`-th cusp-`α` `q`-expansion coefficient of `poincareWeight2CuspCont q χ α m · 0` (`n ≥ 1`). -/
noncomputable def poincareWeight2CuspZeroCoeff (q : ℕ) (χ : DirichletCharacter ℂ q) (α : SL(2, ℤ))
    (m : ℕ) (n : ℕ+) : ℂ :=
  (if α ∈ Gamma0 q ∧ (n.1 : ℤ) = (q * m : ℤ) then conj (χ ((α 0 0 : ℤ) : ZMod q)) else 0) +
  (q : ℂ)⁻¹ * (2 * π * Complex.I ^ (-(2 : ℤ)) * (((((n.1 : ℝ) / (q : ℝ)) / (m : ℝ)) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
    ∑' c : ℕ+, (cuspedKloostermanSum q χ α (m : ℤ) (n.1 : ℤ) c.1 / (c.1 : ℂ)) *
      Complex.besselJ ((1 : ℕ) : ℂ)
        ((4 * π * Real.sqrt ((m : ℝ) * (n.1 : ℝ) / (q : ℝ)) / (c.1 : ℝ) : ℝ) : ℂ)

/-- Uniform linear growth bound `‖poincareWeight2CuspZeroCoeff q χ α m n‖ ≤ C * n` (`n : ℕ+`). -/
lemma norm_poincareWeight2CuspZeroCoeff_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (α : SL(2, ℤ)) {m : ℕ} (hm : 1 ≤ m) (n : ℕ+) :
    let D0 : ℝ := ∑' c : ℕ+, ((Nat.divisors c.1).card : ℝ) * (c.1 : ℝ) ^ (-(3 / 2 : ℝ))
    ‖poincareWeight2CuspZeroCoeff q χ α m n‖ ≤
      (1 + 4 * π ^ 2 * (q : ℝ) * (m : ℝ) ^ 2 * D0) * (n.1 : ℝ) := by
  classical
  intro D0
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n.1 : ℝ) := Nat.cast_pos.mpr n.2
  have hn1 : (1 : ℝ) ≤ (n.1 : ℝ) := by exact_mod_cast n.2
  have hD0_sum : Summable fun c : ℕ+ => ((Nat.divisors c.1).card : ℝ) * (c.1 : ℝ) ^ (-(3 / 2 : ℝ)) :=
    summable_divisors_rpow (by norm_num : (1 : ℝ) < 3 / 2)
  have hD0_nn : 0 ≤ D0 := tsum_nonneg fun c => by positivity
  let A_b : ℝ := 4 * π * Real.sqrt ((m : ℝ) * (n.1 : ℝ) / (q : ℝ))
  have hterm : ∀ c : ℕ+,
      ‖(cuspedKloostermanSum q χ α (m : ℤ) (n.1 : ℤ) c.1 / (c.1 : ℂ)) *
          Complex.besselJ ((1 : ℕ) : ℂ) ((A_b / (c.1 : ℝ) : ℝ) : ℂ)‖ ≤
        ((q : ℝ) ^ 3 * (m : ℝ) ^ 2 * (A_b / 2)) *
          (((Nat.divisors c.1).card : ℝ) * (c.1 : ℝ) ^ (-(3 / 2 : ℝ))) := fun c => by
    have hc_pos : (0 : ℝ) < (c.1 : ℝ) := Nat.cast_pos.mpr c.2
    have hW := cuspedKloostermanSum_weil_bound χ α hm (n.1 : ℤ) c.2.ne'
    have hJ := norm_besselJ_ofReal_le_pow 1 (A_b / (c.1 : ℝ))
    have hnn : 0 ≤ A_b / (c.1 : ℝ) := by positivity
    rw [pow_one, Nat.factorial_one, abs_of_nonneg hnn] at hJ
    have hJ' : ‖Complex.besselJ ((1 : ℕ) : ℂ) ((A_b / (c.1 : ℝ) : ℝ) : ℂ)‖ ≤ A_b / (c.1 : ℝ) / 2 := by
      simpa using hJ
    have hpow : Real.sqrt (c.1 : ℝ) / (c.1 : ℝ) / (c.1 : ℝ) = (c.1 : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg_one,
        ← Real.rpow_add hc_pos, ← Real.rpow_add hc_pos]; congr 1; norm_num
    rw [norm_mul, norm_div, Complex.norm_natCast]
    calc _ ≤ ((q : ℝ) ^ 3 * (m : ℝ) ^ 2 * ((Nat.divisors c.1).card : ℝ) * Real.sqrt (c.1 : ℝ) / (c.1 : ℝ)) *
          (A_b / (c.1 : ℝ) / 2) :=
          mul_le_mul (div_le_div_of_nonneg_right hW hc_pos.le) hJ' (norm_nonneg _) (by positivity)
      _ = ((q : ℝ) ^ 3 * (m : ℝ) ^ 2 * (A_b / 2)) *
            (((Nat.divisors c.1).card : ℝ) * (Real.sqrt (c.1 : ℝ) / (c.1 : ℝ) / (c.1 : ℝ))) := by ring
      _ = _ := by rw [hpow]
  have hdom := hD0_sum.mul_left ((q : ℝ) ^ 3 * (m : ℝ) ^ 2 * (A_b / 2))
  have hsum_le : ‖∑' c : ℕ+, (cuspedKloostermanSum q χ α (m : ℤ) (n.1 : ℤ) c.1 / (c.1 : ℂ)) *
        Complex.besselJ ((1 : ℕ) : ℂ) ((A_b / (c.1 : ℝ) : ℝ) : ℂ)‖ ≤
      ((q : ℝ) ^ 3 * (m : ℝ) ^ 2 * (A_b / 2)) * D0 := by
    have hs := Summable.of_norm_bounded hdom hterm
    calc _ ≤ ∑' c : ℕ+, ‖_‖ := norm_tsum_le_tsum_norm hs.norm
      _ ≤ ∑' c : ℕ+, ((q : ℝ) ^ 3 * (m : ℝ) ^ 2 * (A_b / 2)) *
            (((Nat.divisors c.1).card : ℝ) * (c.1 : ℝ) ^ (-(3 / 2 : ℝ))) := hs.norm.tsum_le_tsum hterm hdom
      _ = _ := tsum_mul_left
  unfold poincareWeight2CuspZeroCoeff
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖if α ∈ Gamma0 q ∧ (n.1 : ℤ) = (q * m : ℤ) then conj (χ ((α 0 0 : ℤ) : ZMod q)) else 0‖ ≤ (n.1 : ℝ) := by
    split_ifs
    · rw [RCLike.norm_conj]; exact (χ.norm_le_one _).trans hn1
    · rw [norm_zero]; exact hn_pos.le
  have hprod_sqrt : (((n.1 : ℝ) / (q : ℝ)) / (m : ℝ)) ^ (1 / 2 : ℝ) * Real.sqrt ((m : ℝ) * (n.1 : ℝ) / (q : ℝ)) =
      (n.1 : ℝ) / (q : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]
    have hmul : (n.1 : ℝ) / (q : ℝ) / (m : ℝ) * ((m : ℝ) * (n.1 : ℝ) / (q : ℝ)) = ((n.1 : ℝ) / (q : ℝ)) ^ 2 := by
      field_simp [hm_pos.ne', hq_pos.ne']
    rw [hmul, Real.sqrt_sq (by positivity)]
  have h2 : ‖(q : ℂ)⁻¹ * (2 * π * Complex.I ^ (-(2 : ℤ)) *
        (((((n.1 : ℝ) / (q : ℝ)) / (m : ℝ)) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
        ∑' c : ℕ+, (cuspedKloostermanSum q χ α (m : ℤ) (n.1 : ℤ) c.1 / (c.1 : ℂ)) *
          Complex.besselJ ((1 : ℕ) : ℂ) ((A_b / (c.1 : ℝ) : ℝ) : ℂ)‖ ≤
      4 * π ^ 2 * (q : ℝ) * (m : ℝ) ^ 2 * D0 * (n.1 : ℝ) := by
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_mul, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      norm_zpow, Complex.norm_I, one_zpow, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    calc _ ≤ (q : ℝ)⁻¹ * (2 * π * (((n.1 : ℝ) / (q : ℝ)) / (m : ℝ)) ^ (1 / 2 : ℝ)) *
          (((q : ℝ) ^ 3 * (m : ℝ) ^ 2 * (A_b / 2)) * D0) := by gcongr
      _ = 4 * π ^ 2 * (q : ℝ) ^ 2 * (m : ℝ) ^ 2 * D0 *
            ((((n.1 : ℝ) / (q : ℝ)) / (m : ℝ)) ^ (1 / 2 : ℝ) * Real.sqrt ((m : ℝ) * (n.1 : ℝ) / (q : ℝ))) := by
          simp only [A_b]; field_simp [hq_pos.ne']
      _ = 4 * π ^ 2 * (q : ℝ) ^ 2 * (m : ℝ) ^ 2 * D0 * ((n.1 : ℝ) / (q : ℝ)) := by rw [hprod_sqrt]
      _ = 4 * π ^ 2 * (q : ℝ) * (m : ℝ) ^ 2 * D0 * (n.1 : ℝ) := by field_simp [hq_pos.ne']
  linarith

/-- At `s = 0`, all nonpositive Fourier coefficients vanish (`n ≤ 0`). -/
lemma poincareWeight2CuspCoeff_zero_nonpos {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (α : SL(2, ℤ)) {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y) {n : ℤ} (hn : n ≤ 0) :
    poincareWeight2CuspCoeff q χ α m y 0 n = 0 := by
  classical
  have hqm : 0 < (q * m : ℤ) := by
    have : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q); positivity
  have hne : n ≠ (q * m : ℤ) := by omega
  unfold poincareWeight2CuspCoeff
  have h1 : (if α ∈ Gamma0 q ∧ n = (q * m : ℤ) then
      conj (χ ((α 0 0 : ℤ) : ZMod q)) * ((y : ℂ) ^ (0 : ℂ)) * Complex.exp (-2 * π * (m : ℂ) * (y : ℂ)) else 0) = 0 := by
    simp [hne]
  rw [h1, zero_add]
  have hterm : ∀ c : ℕ+, (cuspedKloostermanSum q χ α (m : ℤ) n c.1 / ((c.1 : ℂ) ^ (2 + 2 * (0 : ℂ)))) *
      bruhatIntegralS y 0 ((m : ℝ) / (c.1 : ℝ) ^ 2) ((n : ℝ) / (q : ℝ)) = 0 := fun c => by
    have hA : 0 < (m : ℝ) / (c.1 : ℝ) ^ 2 := by
      have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have : (0 : ℝ) < (c.1 : ℝ) := Nat.cast_pos.mpr c.2; positivity
    have hB : (n : ℝ) / (q : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hn) (Nat.cast_nonneg q)
    rw [bruhatIntegralS_zero_nonpos hy hA hB, mul_zero]
  rw [tsum_congr hterm, tsum_zero, mul_zero]

/-- At `s = 0`, each positive coefficient `n : ℕ+` factors as `poincareWeight2CuspZeroCoeff * exp(-2π (n/q) y)`. -/
lemma poincareWeight2CuspCoeff_zero_pos {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (α : SL(2, ℤ)) {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y) (n : ℕ+) :
    poincareWeight2CuspCoeff q χ α m y 0 (n.1 : ℤ) =
      poincareWeight2CuspZeroCoeff q χ α m n *
        Complex.exp (-((2 * π * ((n.1 : ℝ) / (q : ℝ)) * y : ℝ) : ℂ)) := by
  classical
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n.1 : ℝ) := Nat.cast_pos.mpr n.2
  have hB : 0 < (n.1 : ℝ) / (q : ℝ) := div_pos hn_pos hq_pos
  unfold poincareWeight2CuspCoeff poincareWeight2CuspZeroCoeff
  rw [Complex.cpow_zero, mul_one, add_mul]
  congr 1
  · by_cases hcond : α ∈ Gamma0 q ∧ (n.1 : ℤ) = (q * m : ℤ)
    · have hn_eq : (n.1 : ℝ) / (q : ℝ) = (m : ℝ) := by
        have h : (n.1 : ℝ) = (q : ℝ) * (m : ℝ) := by exact_mod_cast hcond.2
        rw [h]; field_simp [hq_pos.ne']
      simp only [hcond.1, hcond.2, and_self, ↓reduceIte, hn_eq]; congr 1; push_cast; ring_nf
    · simp only [hcond, ↓reduceIte, zero_mul]
  · have hterm : ∀ c : ℕ+,
        (cuspedKloostermanSum q χ α (m : ℤ) (n.1 : ℤ) c.1 / ((c.1 : ℂ) ^ (2 + 2 * (0 : ℂ)))) *
          bruhatIntegralS y 0 ((m : ℝ) / (c.1 : ℝ) ^ 2) ((n.1 : ℝ) / (q : ℝ)) =
        (Complex.exp (-((2 * π * ((n.1 : ℝ) / (q : ℝ)) * y : ℝ) : ℂ)) *
          (2 * π * Complex.I ^ (-(2 : ℤ)) * (((((n.1 : ℝ) / (q : ℝ)) / (m : ℝ)) ^ (1 / 2 : ℝ) : ℝ) : ℂ))) *
          ((cuspedKloostermanSum q χ α (m : ℤ) (n.1 : ℤ) c.1 / (c.1 : ℂ)) *
            Complex.besselJ ((1 : ℕ) : ℂ)
              ((4 * π * Real.sqrt ((m : ℝ) * (n.1 : ℝ) / (q : ℝ)) / (c.1 : ℝ) : ℝ) : ℂ)) := fun c => by
      have hc_pos : (0 : ℝ) < (c.1 : ℝ) := Nat.cast_pos.mpr c.2
      have hcC : (c.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr c.2.ne'
      have hA : 0 < (m : ℝ) / (c.1 : ℝ) ^ 2 := by positivity
      rw [bruhatIntegralS_zero_pos hy hA hB]
      have hratio : ((n.1 : ℝ) / (q : ℝ) / ((m : ℝ) / (c.1 : ℝ) ^ 2)) ^ (1 / 2 : ℝ) =
          (c.1 : ℝ) * (((n.1 : ℝ) / (q : ℝ)) / (m : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [show (n.1 : ℝ) / (q : ℝ) / ((m : ℝ) / (c.1 : ℝ) ^ 2) =
            (c.1 : ℝ) ^ 2 * (((n.1 : ℝ) / (q : ℝ)) / (m : ℝ)) by field_simp [hm_pos.ne', hq_pos.ne', hc_pos.ne'],
          Real.mul_rpow (sq_nonneg _) (by positivity), ← Real.sqrt_eq_rpow ((c.1 : ℝ) ^ 2),
          Real.sqrt_sq hc_pos.le]
      have hsqrt : Real.sqrt ((m : ℝ) / (c.1 : ℝ) ^ 2 * ((n.1 : ℝ) / (q : ℝ))) =
          Real.sqrt ((m : ℝ) * (n.1 : ℝ) / (q : ℝ)) / (c.1 : ℝ) := by
        rw [show (m : ℝ) / (c.1 : ℝ) ^ 2 * ((n.1 : ℝ) / (q : ℝ)) =
            ((m : ℝ) * (n.1 : ℝ) / (q : ℝ)) / (c.1 : ℝ) ^ 2 by ring,
          Real.sqrt_div (by positivity), Real.sqrt_sq hc_pos.le]
      have hc2 : ((c.1 : ℂ) ^ (2 + 2 * (0 : ℂ))) = (c.1 : ℂ) ^ 2 := by
        rw [mul_zero, add_zero, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
      rw [hratio, hsqrt, hc2,
        show 4 * π * (Real.sqrt ((m : ℝ) * (n.1 : ℝ) / (q : ℝ)) / (c.1 : ℝ)) =
          4 * π * Real.sqrt ((m : ℝ) * (n.1 : ℝ) / (q : ℝ)) / (c.1 : ℝ) by ring,
        Complex.ofReal_mul]
      push_cast; field_simp [hcC]
    simp only [Int.cast_natCast]
    rw [tsum_congr hterm, tsum_mul_left]; ring

/-- **Exact `s = 0` Cusp-`α` Holomorphic `q`-Series Expansion:** -/
theorem poincareWeight2CuspCont_zero_eq_tsum_pnat {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (α : SL(2, ℤ)) {m : ℕ} (hm : 1 ≤ m) (z : ℍ) :
    poincareWeight2CuspCont q χ α m z 0 =
      ∑' n : ℕ+, poincareWeight2CuspZeroCoeff q χ α m n *
        Complex.exp (2 * π * Complex.I * ((n.1 : ℂ) / (q : ℂ)) * (z : ℂ)) := by
  let g : ℤ → ℂ := fun n => poincareWeight2CuspCoeff q χ α m z.im 0 n *
    Complex.exp (2 * π * Complex.I * ((n : ℂ) / (q : ℂ)) * (z.re : ℂ))
  have hsupp : Function.support g ⊆ Set.range (fun n : ℕ+ => (n.1 : ℤ)) := fun n hn => by
    have hpos : 0 < n := by
      by_contra hle; push Not at hle
      exact hn (by dsimp only [g]; rw [poincareWeight2CuspCoeff_zero_nonpos χ α hm z.im_pos hle, zero_mul])
    exact ⟨⟨n.toNat, by omega⟩, Int.toNat_of_nonneg hpos.le⟩
  have hinj : Function.Injective (fun n : ℕ+ => (n.1 : ℤ)) := fun a b h =>
    Subtype.ext (Int.ofNat.inj h)
  change (∑' n : ℤ, g n) = _
  rw [← tsum_subtype_eq_of_support_subset hsupp, tsum_range g hinj]
  refine tsum_congr fun n => ?_
  dsimp only [g]
  rw [poincareWeight2CuspCoeff_zero_pos χ α hm z.im_pos n, mul_assoc, ← Complex.exp_add]
  congr 2
  have hz : (z : ℂ) = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im (z : ℂ)).symm
  rw [hz]; push_cast; ring_nf; rw [Complex.I_sq]; ring

/-- Exponential-decay summability of `n ↦ n * exp(-a n)` on `ℕ+` (`a > 0`). -/
lemma summable_pnat_mul_exp_neg {a : ℝ} (ha : 0 < a) :
    Summable fun n : ℕ+ => (n.1 : ℝ) * Real.exp (-a * (n.1 : ℝ)) := by
  let r : ℝ := Real.exp (-a / 2)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable fun n : ℕ+ => (2 / a) * r ^ n.1 :=
    ((summable_geometric_of_lt_one hr_pos.le hr_lt1).comp_injective Subtype.val_injective).mul_left (2 / a)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hgeom
  have hhalf : (a / 2) * (n.1 : ℝ) ≤ Real.exp ((a / 2) * (n.1 : ℝ)) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hn_le : (n.1 : ℝ) ≤ (2 / a) * Real.exp ((a / 2) * (n.1 : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hhalf (by positivity : (0 : ℝ) ≤ 2 / a)
    rwa [← mul_assoc, show 2 / a * (a / 2) = 1 by field_simp [ha.ne'], one_mul] at this
  have hpow : r ^ n.1 = Real.exp (-(a / 2) * (n.1 : ℝ)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  calc (n.1 : ℝ) * Real.exp (-a * (n.1 : ℝ))
      ≤ ((2 / a) * Real.exp ((a / 2) * (n.1 : ℝ))) * Real.exp (-a * (n.1 : ℝ)) := by gcongr
    _ = (2 / a) * (Real.exp ((a / 2) * (n.1 : ℝ)) * Real.exp (-a * (n.1 : ℝ))) := by ring
    _ = (2 / a) * Real.exp (-(a / 2) * (n.1 : ℝ)) := by rw [← Real.exp_add]; congr 2; ring
    _ = (2 / a) * r ^ n.1 := by rw [hpow]

/-- **Holomorphicity (`MDifferentiable`) of `z ↦ poincareWeight2Cont q χ m z 0` on `ℍ`:** -/
theorem mdifferentiable_poincareWeight2Cont_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {m : ℕ} (hm : 1 ≤ m) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : ℍ => poincareWeight2Cont q χ m z 0) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  let D0 : ℝ := ∑' c : ℕ+, ((Nat.divisors c.1).card : ℝ) * (c.1 : ℝ) ^ (-(3 / 2 : ℝ))
  let C : ℝ := 1 + 4 * π ^ 2 * (q : ℝ) * (m : ℝ) ^ 2 * D0
  let F : ℂ → ℂ := fun w => ∑' n : ℕ+, poincareWeight2CuspZeroCoeff q χ 1 m n *
    Complex.exp (2 * π * Complex.I * ((n.1 : ℂ) / (q : ℂ)) * w)
  have hF_diff : DifferentiableOn ℂ F {w : ℂ | 0 < w.im} := by
    have htlu : TendstoLocallyUniformlyOn
        (fun (S : Finset ℕ+) (w : ℂ) => ∑ n ∈ S, poincareWeight2CuspZeroCoeff q χ 1 m n *
          Complex.exp (2 * π * Complex.I * ((n.1 : ℂ) / (q : ℂ)) * w))
        F atTop {w : ℂ | 0 < w.im} := by
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_upperHalfPlaneSet]
      intro K hKsub hK
      by_cases hKne : K.Nonempty
      · obtain ⟨wmin, hwminK, hwmin⟩ := hK.exists_isMinOn hKne Complex.continuous_im.continuousOn
        have hB : 0 < wmin.im := hKsub hwminK
        have hdom : Summable fun n : ℕ+ =>
            C * ((n.1 : ℝ) * Real.exp (-(2 * π * wmin.im / (q : ℝ)) * (n.1 : ℝ))) :=
          (summable_pnat_mul_exp_neg (by positivity)).mul_left C
        refine tendstoUniformlyOn_tsum hdom fun n w hwK => ?_
        have hwB : wmin.im ≤ w.im := hwmin hwK
        have hre : (2 * π * Complex.I * ((n.1 : ℂ) / (q : ℂ)) * w).re =
            -(2 * π * w.im / (q : ℝ)) * (n.1 : ℝ) := by
          simp [Complex.mul_re, Complex.mul_im]; ring
        rw [norm_mul, Complex.norm_exp, hre]
        have hexp_le : Real.exp (-(2 * π * w.im / (q : ℝ)) * (n.1 : ℝ)) ≤
            Real.exp (-(2 * π * wmin.im / (q : ℝ)) * (n.1 : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have : 2 * π * wmin.im / (q : ℝ) * (n.1 : ℝ) ≤ 2 * π * w.im / (q : ℝ) * (n.1 : ℝ) := by gcongr
          linarith
        calc ‖poincareWeight2CuspZeroCoeff q χ 1 m n‖ * Real.exp (-(2 * π * w.im / (q : ℝ)) * (n.1 : ℝ))
            ≤ (C * (n.1 : ℝ)) * Real.exp (-(2 * π * wmin.im / (q : ℝ)) * (n.1 : ℝ)) :=
              mul_le_mul (norm_poincareWeight2CuspZeroCoeff_le χ 1 hm n) hexp_le (Real.exp_pos _).le (by positivity)
          _ = _ := by ring
      · rw [Set.not_nonempty_iff_eq_empty] at hKne; subst hKne; exact tendstoUniformlyOn_empty
    refine htlu.differentiableOn (Filter.Eventually.of_forall fun S => ?_) isOpen_upperHalfPlaneSet
    exact DifferentiableOn.fun_sum fun n _ =>
      (differentiableOn_const _).mul (((differentiableOn_const _).mul differentiableOn_id).cexp)
  intro τ
  have hcomp : (fun z : ℍ => poincareWeight2Cont q χ m z 0) = fun z : ℍ => F (z : ℂ) :=
    funext fun z => poincareWeight2CuspCont_zero_eq_tsum_pnat χ 1 hm z
  rw [hcomp]
  exact ((hF_diff.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds τ.2)).mdifferentiableAt).comp τ τ.mdifferentiable_coe

/-- **Cusp Vanishing at EVERY Cusp `α ∈ SL(2, ℤ)` for `z ↦ poincareWeight2Cont q χ m z 0`:** -/
theorem isZeroAtImInfty_poincareWeight2Cont_zero_slash {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ (-1) = 1) {m : ℕ} (hm : 1 ≤ m) (α : SL(2, ℤ)) :
    IsZeroAtImInfty ((fun w => poincareWeight2Cont q χ m w 0) ∣[(2 : ℤ)] α) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  let D0 : ℝ := ∑' c : ℕ+, ((Nat.divisors c.1).card : ℝ) * (c.1 : ℝ) ^ (-(3 / 2 : ℝ))
  let C : ℝ := 1 + 4 * π ^ 2 * (q : ℝ) * (m : ℝ) ^ 2 * D0
  let S1 : ℝ := ∑' n : ℕ+, (n.1 : ℝ) * Real.exp (-(π / (q : ℝ)) * (n.1 : ℝ))
  have hS1_sum : Summable fun n : ℕ+ => (n.1 : ℝ) * Real.exp (-(π / (q : ℝ)) * (n.1 : ℝ)) :=
    summable_pnat_mul_exp_neg (by positivity)
  have hD0_nn : 0 ≤ D0 := tsum_nonneg fun c => by positivity
  have hC_nn : 0 ≤ C := by positivity
  rw [IsZeroAtImInfty, Filter.ZeroAtFilter, tendsto_zero_iff_norm_tendsto_zero]
  have htend : Tendsto (fun z : ℍ => (C * S1) * Real.exp (-(π / (q : ℝ)) * z.im)) atImInfty (𝓝 0) := by
    have hlin : Tendsto (fun y : ℝ => -(π / (q : ℝ)) * y) atTop atBot := by
      have : (fun y : ℝ => -(π / (q : ℝ)) * y) = fun y : ℝ => -((π / (q : ℝ)) * y) := by ext y; ring
      rw [this]; exact tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop (by positivity) tendsto_id)
    have h1 : Tendsto (fun y : ℝ => (C * S1) * Real.exp (-(π / (q : ℝ)) * y)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (C * S1)
    exact h1.comp tendsto_comap
  refine squeeze_zero_norm' ?_ htend
  filter_upwards [preimage_mem_comap (Ici_mem_atTop (1 : ℝ))] with z hz1
  have hz1' : (1 : ℝ) ≤ z.im := hz1
  rw [Real.norm_of_nonneg (norm_nonneg _),
    poincareWeight2CuspCont_eq_slash_cont hχ hm α z (by simp),
    poincareWeight2CuspCont_zero_eq_tsum_pnat χ α hm z]
  have hterm : ∀ n : ℕ+,
      ‖poincareWeight2CuspZeroCoeff q χ α m n *
          Complex.exp (2 * π * Complex.I * ((n.1 : ℂ) / (q : ℂ)) * (z : ℂ))‖ ≤
        (C * Real.exp (-(π / (q : ℝ)) * z.im)) * ((n.1 : ℝ) * Real.exp (-(π / (q : ℝ)) * (n.1 : ℝ))) := fun n => by
    have hre : (2 * π * Complex.I * ((n.1 : ℂ) / (q : ℂ)) * (z : ℂ)).re =
        -(2 * π / (q : ℝ)) * (n.1 : ℝ) * z.im := by
      have h1 : (2 * π * Complex.I * ((n.1 : ℂ) / (q : ℂ)) * (z : ℂ)).re =
          -(2 * π * ((n.1 : ℝ) / (q : ℝ)) * (z : ℂ).im) := by simp [Complex.mul_re, Complex.mul_im]
      rw [h1]; change -(2 * π * ((n.1 : ℝ) / (q : ℝ)) * z.im) = _; ring
    rw [norm_mul, Complex.norm_exp, hre]
    have hn1 : (1 : ℝ) ≤ (n.1 : ℝ) := by exact_mod_cast n.2
    have h1 : (π / (q : ℝ)) * z.im ≤ (π / (q : ℝ)) * ((n.1 : ℝ) * z.im) := by
      have : z.im ≤ (n.1 : ℝ) * z.im := by nlinarith [z.im_pos]
      gcongr
    have h2 : (π / (q : ℝ)) * (n.1 : ℝ) ≤ (π / (q : ℝ)) * ((n.1 : ℝ) * z.im) := by
      have : (n.1 : ℝ) ≤ (n.1 : ℝ) * z.im := by nlinarith
      gcongr
    have hsum_exp : -(2 * π / (q : ℝ)) * (n.1 : ℝ) * z.im ≤
        -(π / (q : ℝ)) * z.im + -(π / (q : ℝ)) * (n.1 : ℝ) := by
      have hsplit : -(2 * π / (q : ℝ)) * (n.1 : ℝ) * z.im =
          -(π / (q : ℝ)) * ((n.1 : ℝ) * z.im) + -(π / (q : ℝ)) * ((n.1 : ℝ) * z.im) := by ring
      linarith
    have hexp : Real.exp (-(2 * π / (q : ℝ)) * (n.1 : ℝ) * z.im) ≤
        Real.exp (-(π / (q : ℝ)) * z.im) * Real.exp (-(π / (q : ℝ)) * (n.1 : ℝ)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hsum_exp
    calc _ ≤ (C * (n.1 : ℝ)) * (Real.exp (-(π / (q : ℝ)) * z.im) * Real.exp (-(π / (q : ℝ)) * (n.1 : ℝ))) :=
          mul_le_mul (norm_poincareWeight2CuspZeroCoeff_le χ α hm n) hexp (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  have hdom := hS1_sum.mul_left (C * Real.exp (-(π / (q : ℝ)) * z.im))
  have hs := Summable.of_norm_bounded hdom hterm
  calc ‖∑' n : ℕ+, _‖ ≤ ∑' n : ℕ+, ‖_‖ := norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' n : ℕ+, (C * Real.exp (-(π / (q : ℝ)) * z.im)) * ((n.1 : ℝ) * Real.exp (-(π / (q : ℝ)) * (n.1 : ℝ))) :=
        hs.norm.tsum_le_tsum hterm hdom
    _ = (C * Real.exp (-(π / (q : ℝ)) * z.im)) * S1 := tsum_mul_left
    _ = (C * S1) * Real.exp (-(π / (q : ℝ)) * z.im) := by ring

/-! ## 2. Exact `α = 1` Orthogonality & Classical Kloosterman–Bessel `q`-Expansion -/

/-- Exact character orthogonality for `cuspedKloostermanSum q χ 1 m n c`:
vanishes unless `q ∣ c` and `(q : ℤ) ∣ n`, and equals `q * kloostermanSumChi q χ m (n / q) c` when
`q ∣ c` and `(q : ℤ) ∣ n`. -/
theorem cuspedKloostermanSum_one_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (m n : ℤ) {c : ℕ} (hc : c ≠ 0) :
    cuspedKloostermanSum q χ 1 m n c =
      if q ∣ c ∧ (q : ℤ) ∣ n then (q : ℂ) * kloostermanSumChi q χ m (n / (q : ℤ)) c else 0 := by
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hc_pos : 0 < c := Nat.pos_of_ne_zero hc
  have hqc_pos : 0 < q * c := mul_pos hq_pos hc_pos
  have : NeZero c := ⟨hc⟩
  have : NeZero (q * c) := ⟨hqc_pos.ne'⟩
  unfold cuspedKloostermanSum generalizedKloosterman
  rw [dite_eq_right hqc_pos.ne']
  have h10 : ((1 : SL(2, ℤ)) 1 0 : ZMod q) = 0 := by simp
  have h11 : ((1 : SL(2, ℤ)) 1 1 : ZMod q) = 1 := by simp
  have h01 : ((1 : SL(2, ℤ)) 0 1 : ZMod q) = 0 := by simp
  have h00 : ((1 : SL(2, ℤ)) 0 0 : ZMod q) = 1 := by simp
  simp only [h10, h11, h01, h00, mul_one, mul_zero, sub_zero, neg_zero, zero_add]
  by_cases hqc : q ∣ c
  · have hc0 : ((c : ℤ) : ZMod q) = 0 := by
      rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff]; exact hqc
    simp only [hc0, ↓reduceIte]
    let e : ZMod c × Fin q ≃ ZMod (q * c) :=
      { toFun := fun p => ((p.1.val + p.2.1 * c : ℕ) : ZMod (q * c))
        invFun := fun d => (((d.val % c : ℕ) : ZMod c), ⟨d.val / c, Nat.div_lt_of_lt_mul (mul_comm q c ▸ d.val_lt)⟩)
        left_inv := fun ⟨u, j⟩ => by
          have hlt : u.val + j.1 * c < q * c := by have hu := u.val_lt; have hj := j.2; nlinarith
          have hval : (((u.val + j.1 * c : ℕ) : ZMod (q * c)).val) = u.val + j.1 * c :=
            ZMod.val_natCast_of_lt hlt
          ext
          · simp only [hval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.val_lt, ZMod.natCast_zmod_val]
          · simp only [hval, Nat.add_mul_div_right _ _ hc_pos, Nat.div_eq_of_lt u.val_lt, zero_add]
        right_inv := fun d => by
          dsimp only
          have hlt : d.val % c < c := Nat.mod_lt _ hc_pos
          rw [ZMod.val_natCast_of_lt hlt, mul_comm (d.val / c) c, Nat.mod_add_div, ZMod.natCast_zmod_val] }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have he_val : ∀ (u : ZMod c) (j : Fin q), e (u, j) = ((u.val + j.1 * c : ℕ) : ZMod (q * c)) :=
      fun _ _ => rfl
    have he_c : ∀ (u : ZMod c) (j : Fin q), ZMod.castHom (dvd_mul_left c q) (ZMod c) (e (u, j)) = u := fun u j => by
      rw [he_val, map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, ZMod.natCast_zmod_val]
    have he_q : ∀ (u : ZMod c) (j : Fin q),
        ZMod.castHom (dvd_mul_right q c) (ZMod q) (e (u, j)) = ZMod.castHom hqc (ZMod q) u := fun u j => by
      have hcq0 : (c : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff c q).mpr hqc
      rw [he_val, map_natCast, Nat.cast_add, Nat.cast_mul, hcq0, mul_zero, add_zero]
      conv_rhs => rw [← ZMod.natCast_zmod_val u, map_natCast]
    let ζ : ℂ := Complex.exp (2 * π * Complex.I * (n : ℂ) / (q : ℂ))
    have he_add : ∀ (u : ZMod c) (j : Fin q),
        addCharMod (q * c) ((n : ZMod (q * c)) * e (u, j)) =
          addCharMod (q * c) ((n : ZMod (q * c)) * ((u.val : ℕ) : ZMod (q * c))) * ζ ^ j.1 := fun u j => by
      have h1 : (n : ZMod (q * c)) * e (u, j) =
          (n : ZMod (q * c)) * ((u.val : ℕ) : ZMod (q * c)) +
            ((n * ((j.1 * c : ℕ) : ℤ) : ℤ) : ZMod (q * c)) := by
        rw [he_val, Nat.cast_add, mul_add]; congr 1; push_cast; rfl
      rw [h1, addCharMod_add, addCharMod_intCast hqc_pos.ne']
      congr 1; rw [← Complex.exp_nat_mul]; congr 1
      have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc
      have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
      push_cast; field_simp [hqC, hcC]
    have hinner : ∀ u : ZMod c,
        (∑ j : Fin q,
          if hd : IsUnit (ZMod.castHom (dvd_mul_left c q) (ZMod c) (e (u, j))) then
            conj (χ (ZMod.castHom (dvd_mul_right q c) (ZMod q) (e (u, j)))) *
              addCharMod c ((m : ZMod c) * ((hd.unit⁻¹ : (ZMod c)ˣ) : ZMod c)) *
              addCharMod (q * c) ((n : ZMod (q * c)) * e (u, j))
          else 0) =
        (if hd : IsUnit u then
          conj (χ (ZMod.castHom hqc (ZMod q) u)) *
            addCharMod c ((m : ZMod c) * ((hd.unit⁻¹ : (ZMod c)ˣ) : ZMod c)) *
            addCharMod (q * c) ((n : ZMod (q * c)) * ((u.val : ℕ) : ZMod (q * c)))
        else 0) * (∑ j : Fin q, ζ ^ j.1) := fun u => by
      simp_rw [he_c, he_q, he_add]
      by_cases hu : IsUnit u
      · simp only [hu, ↓reduceDIte]
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      · simp [hu]
    simp_rw [hinner, ← Finset.sum_mul]
    by_cases hqn : (q : ℤ) ∣ n
    · obtain ⟨k, rfl⟩ := hqn
      have hdiv : (q : ℤ) * k / (q : ℤ) = k := Int.mul_ediv_cancel_left k (Int.natCast_ne_zero.mpr (NeZero.ne q))
      have hζ1 : ζ = 1 := by
        have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
        dsimp only [ζ]
        rw [show 2 * π * Complex.I * (((q : ℤ) * k : ℤ) : ℂ) / (q : ℂ) = (k : ℂ) * (2 * π * Complex.I) by
          push_cast; field_simp [hqC]]
        exact Complex.exp_int_mul_two_pi_mul_I k
      have hgeom : (∑ j : Fin q, ζ ^ j.1) = (q : ℂ) := by simp [hζ1]
      simp only [hqc, dvd_mul_right, and_self, ↓reduceIte, hdiv, hgeom, mul_comm _ (q : ℂ)]
      congr 1; rw [kloostermanSumChi, dite_eq_right hc]
      classical
      have hsub : (∑ u : ZMod c, if hd : IsUnit u then
          conj (χ (ZMod.castHom hqc (ZMod q) u)) *
            addCharMod c ((m : ZMod c) * ((hd.unit⁻¹ : (ZMod c)ˣ) : ZMod c)) *
            addCharMod (q * c) ((((q : ℤ) * k : ℤ) : ZMod (q * c)) * ((u.val : ℕ) : ZMod (q * c))) else 0) =
        ∑ u ∈ Finset.univ.filter (fun x : ZMod c => IsUnit x),
          (if hd : IsUnit u then
            conj (χ (ZMod.castHom hqc (ZMod q) u)) *
              addCharMod c ((m : ZMod c) * ((hd.unit⁻¹ : (ZMod c)ˣ) : ZMod c)) *
              addCharMod (q * c) ((((q : ℤ) * k : ℤ) : ZMod (q * c)) * ((u.val : ℕ) : ZMod (q * c))) else 0) := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun u _ => by split_ifs <;> rfl
      rw [hsub]
      refine Finset.sum_nbij' (fun u : ZMod c => if hd : IsUnit u then hd.unit else 1)
        (fun u : (ZMod c)ˣ => (u : ZMod c))
        (fun _ _ => Finset.mem_univ _)
        (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩)
        (fun u hu => by have h := (Finset.mem_filter.mp hu).2; simp [h])
        (fun u _ => by simp [u.isUnit]) fun u hu => ?_
      have h := (Finset.mem_filter.mp hu).2
      simp only [h, ↓reduceDIte, mul_assoc]
      congr 1
      · congr 2; conv_lhs => rw [← ZMod.natCast_zmod_val u, map_natCast]
        rw [IsUnit.unit_spec]
      · have hadd : addCharMod (q * c) ((((q : ℤ) * k : ℤ) : ZMod (q * c)) * ((u.val : ℕ) : ZMod (q * c))) =
            addCharMod c ((k : ZMod c) * u) := by
          have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
          have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc
          calc addCharMod (q * c) ((((q : ℤ) * k : ℤ) : ZMod (q * c)) * ((u.val : ℕ) : ZMod (q * c)))
              = addCharMod (q * c) ((((q : ℤ) * k * (u.val : ℤ) : ℤ) : ZMod (q * c))) := by
                congr 1; push_cast; rfl
            _ = addCharMod c ((k * (u.val : ℤ) : ℤ) : ZMod c) := by
                rw [addCharMod_intCast hqc_pos.ne', addCharMod_intCast hc]
                congr 1; push_cast; field_simp [hqC, hcC]
            _ = addCharMod c ((k : ZMod c) * u) := by congr 1; push_cast; rw [ZMod.natCast_zmod_val]
        rw [hadd, ← addCharMod_add, IsUnit.unit_spec]
    · simp only [hqc, hqn, and_false, ↓reduceIte]
      have hζ_ne1 : ζ ≠ 1 := by
        intro h1; rw [Complex.exp_eq_one_iff] at h1; obtain ⟨k, hk⟩ := h1
        have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
        have h2pi : (2 * π * Complex.I : ℂ) ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
        have hnk : (n : ℂ) = ((q : ℤ) * k : ℤ) := by
          have hmul := congrArg (· * (q : ℂ)) hk; rw [div_mul_cancel₀ _ hqC] at hmul
          have hmul2 : (2 * π * Complex.I) * (n : ℂ) = (2 * π * Complex.I) * (((q : ℤ) * k : ℤ) : ℂ) := by
            push_cast; linear_combination hmul
          exact mul_left_cancel₀ h2pi hmul2
        exact hqn ⟨k, by exact_mod_cast hnk⟩
      have hζq : ζ ^ q = 1 := by
        rw [← Complex.exp_nat_mul]
        have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
        rw [show (q : ℂ) * (2 * π * Complex.I * (n : ℂ) / (q : ℂ)) = (n : ℂ) * (2 * π * Complex.I) by
          field_simp [hqC]]
        exact Complex.exp_int_mul_two_pi_mul_I n
      have hgeom : (∑ j : Fin q, ζ ^ j.1) = 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun j => ζ ^ j)]
        have h := geom_sum_mul ζ q; rw [hζq, sub_self] at h
        exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hζ_ne1)
      rw [hgeom, mul_zero]
  · have hc0 : ((c : ℤ) : ZMod q) ≠ 0 := by
      rw [Int.cast_natCast, ne_eq, ZMod.natCast_eq_zero_iff]; exact hqc
    simp only [hc0, hqc, false_and, ↓reduceIte, zero_mul, dite_eq_ite, ite_self, Finset.sum_const_zero]

/-- Exact classical `n`-th Fourier coefficient (`n ≥ 1`) of the weight-`2` Poincaré series `P_{2,m,χ}`. -/
noncomputable def poincareWeight2Coeff (q : ℕ) (χ : DirichletCharacter ℂ q) (m n : ℕ) : ℂ :=
  ((((n : ℝ) / (m : ℝ)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
    ((if m = n then (1 : ℂ) else 0) +
      2 * π * Complex.I ^ (-(2 : ℤ)) *
        ∑' c : PosMult q, (kloostermanSumChi q χ (m : ℤ) (n : ℤ) c.1 / (c.1 : ℂ)) *
          Complex.besselJ ((1 : ℕ) : ℂ) ((4 * π * Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ) : ℝ) : ℂ))

/-- For `α = 1`, `poincareWeight2CuspZeroCoeff q χ 1 m (q * k) = poincareWeight2Coeff q χ m k`. -/
lemma poincareWeight2CuspZeroCoeff_one_mul {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {m : ℕ} (hm : 1 ≤ m) (k : ℕ+) :
    poincareWeight2CuspZeroCoeff q χ 1 m ⟨q * k.1, mul_pos (Nat.pos_of_ne_zero (NeZero.ne q)) k.2⟩ =
      poincareWeight2Coeff q χ m k.1 := by
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  unfold poincareWeight2CuspZeroCoeff poincareWeight2Coeff
  have h1mem : (1 : SL(2, ℤ)) ∈ Gamma0 q := one_mem _
  have h100 : ((1 : SL(2, ℤ)) 0 0 : ZMod q) = 1 := by simp
  have hmeq : ((q * k.1 : ℕ) : ℤ) = (q * m : ℤ) ↔ m = k.1 := by
    constructor
    · intro h
      have hN : q * k.1 = q * m := by exact_mod_cast h
      exact (Nat.eq_of_mul_eq_mul_left hq_pos hN).symm
    · rintro rfl; push_cast; rfl
  have hdiv_r : ((q * k.1 : ℕ) : ℝ) / (q : ℝ) = (k.1 : ℝ) := by push_cast; field_simp [hqR]
  have hsqrt_r : (m : ℝ) * ((q * k.1 : ℕ) : ℝ) / (q : ℝ) = ((m * k.1 : ℕ) : ℝ) := by push_cast; field_simp [hqR]
  have hterm_c : ∀ c : ℕ+,
      (cuspedKloostermanSum q χ 1 (m : ℤ) ((q * k.1 : ℕ) : ℤ) c.1 / (c.1 : ℂ)) *
        Complex.besselJ ((1 : ℕ) : ℂ) ((4 * π * Real.sqrt ((m : ℝ) * ((q * k.1 : ℕ) : ℝ) / (q : ℝ)) / (c.1 : ℝ) : ℝ) : ℂ) =
      if q ∣ c.1 then
        (q : ℂ) * ((kloostermanSumChi q χ (m : ℤ) (k.1 : ℤ) c.1 / (c.1 : ℂ)) *
          Complex.besselJ ((1 : ℕ) : ℂ) ((4 * π * Real.sqrt ((m * k.1 : ℕ) : ℝ) / (c.1 : ℝ) : ℝ) : ℂ))
      else 0 := fun c => by
    rw [cuspedKloostermanSum_one_eq χ (m : ℤ) ((q * k.1 : ℕ) : ℤ) c.2.ne', hsqrt_r]
    have hqd : (q : ℤ) ∣ ((q * k.1 : ℕ) : ℤ) := ⟨(k.1 : ℤ), by push_cast; rfl⟩
    have hqdiv : ((q * k.1 : ℕ) : ℤ) / (q : ℤ) = (k.1 : ℤ) := by
      rw [Nat.cast_mul]; exact Int.mul_ediv_cancel_left (k.1 : ℤ) (Int.natCast_ne_zero.mpr (NeZero.ne q))
    by_cases hqc : q ∣ c.1
    · simp only [hqc, hqd, and_self, ↓reduceIte, hqdiv]; ring
    · simp only [hqc, false_and, ↓reduceIte, zero_div, zero_mul]
  simp_rw [hterm_c]
  have hposmult : (∑' c : ℕ+, if q ∣ c.1 then
        (q : ℂ) * ((kloostermanSumChi q χ (m : ℤ) (k.1 : ℤ) c.1 / (c.1 : ℂ)) *
          Complex.besselJ ((1 : ℕ) : ℂ) ((4 * π * Real.sqrt ((m * k.1 : ℕ) : ℝ) / (c.1 : ℝ) : ℝ) : ℂ))
      else 0) =
      (q : ℂ) * ∑' c : PosMult q, (kloostermanSumChi q χ (m : ℤ) (k.1 : ℤ) c.1 / (c.1 : ℂ)) *
        Complex.besselJ ((1 : ℕ) : ℂ) ((4 * π * Real.sqrt ((m * k.1 : ℕ) : ℝ) / (c.1 : ℝ) : ℝ) : ℂ) := by
    let emb : PosMult q → ℕ+ := fun c => ⟨c.1, c.2.1⟩
    let F : ℕ+ → ℂ := fun c => if q ∣ c.1 then
      (q : ℂ) * ((kloostermanSumChi q χ (m : ℤ) (k.1 : ℤ) c.1 / (c.1 : ℂ)) *
        Complex.besselJ ((1 : ℕ) : ℂ) ((4 * π * Real.sqrt ((m * k.1 : ℕ) : ℝ) / (c.1 : ℝ) : ℝ) : ℂ)) else 0
    have hinj : Function.Injective emb := fun a b h => Subtype.ext (congrArg PNat.val h)
    have hsupp : Function.support F ⊆ Set.range emb := fun c hc => by
      by_cases hqc : q ∣ c.1
      · exact ⟨⟨c.1, c.2, hqc⟩, Subtype.ext rfl⟩
      · exact absurd (by simp [F, hqc]) hc
    change (∑' c : ℕ+, F c) = _
    rw [← tsum_subtype_eq_of_support_subset hsupp, tsum_range F hinj, ← tsum_mul_left]
    exact tsum_congr fun c => by simp [F, emb, c.2.2]
  rw [hposmult, hdiv_r]
  simp only [h1mem, true_and, hmeq, h100, map_one]
  have hdelta : (if m = k.1 then (1 : ℂ) else 0) =
      ((((k.1 : ℝ) / (m : ℝ)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (if m = k.1 then (1 : ℂ) else 0) := by
    split_ifs with h
    · subst h; rw [div_self (Nat.cast_ne_zero.mpr (by omega)), Real.one_rpow, Complex.ofReal_one, one_mul]
    · simp
  conv_lhs => rw [hdelta]
  field_simp [hqC]

/-- Exact `1`-periodic `q`-expansion of `poincareWeight2Cont q χ m z 0` at cusp `∞` (`α = 1`). -/
theorem poincareWeight2Cont_zero_eq_qseries {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {m : ℕ} (hm : 1 ≤ m) (z : ℍ) :
    poincareWeight2Cont q χ m z 0 =
      ∑' n : ℕ+, poincareWeight2Coeff q χ m n.1 *
        Complex.exp (2 * π * Complex.I * (n.1 : ℂ) * (z : ℂ)) := by
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [poincareWeight2Cont, poincareWeight2CuspCont_zero_eq_tsum_pnat χ 1 hm z]
  have hnot_dvd : ∀ n : ℕ+, ¬ q ∣ n.1 → poincareWeight2CuspZeroCoeff q χ 1 m n = 0 := fun n hnd => by
    unfold poincareWeight2CuspZeroCoeff
    have hne : (n.1 : ℤ) ≠ (q * m : ℤ) := fun h => hnd ⟨m, by exact_mod_cast h⟩
    have hndZ : ¬ (q : ℤ) ∣ (n.1 : ℤ) := fun h => hnd (Int.ofNat_dvd.mp h)
    have hc_zero : ∀ c : ℕ+, cuspedKloostermanSum q χ 1 (m : ℤ) (n.1 : ℤ) c.1 = 0 := fun c => by
      rw [cuspedKloostermanSum_one_eq χ (m : ℤ) (n.1 : ℤ) c.2.ne']; simp [hndZ]
    simp [hne, hc_zero]
  let embN : ℕ+ → ℕ+ := fun k => ⟨q * k.1, mul_pos hq_pos k.2⟩
  let G : ℕ+ → ℂ := fun n => poincareWeight2CuspZeroCoeff q χ 1 m n *
    Complex.exp (2 * π * Complex.I * ((n.1 : ℂ) / (q : ℂ)) * (z : ℂ))
  have hinjN : Function.Injective embN := fun a b h =>
    Subtype.ext (Nat.eq_of_mul_eq_mul_left hq_pos (congrArg PNat.val h))
  have hsuppN : Function.support G ⊆ Set.range embN := fun n hn => by
    by_cases hqd : q ∣ n.1
    · obtain ⟨k, hk⟩ := hqd
      have hk_pos : 0 < k := by have := n.2; nlinarith
      exact ⟨⟨k, hk_pos⟩, Subtype.ext hk.symm⟩
    · exact absurd (by dsimp only [G]; rw [hnot_dvd n hqd, zero_mul]) hn
  change (∑' n : ℕ+, G n) = _
  rw [← tsum_subtype_eq_of_support_subset hsuppN, tsum_range G hinjN]
  refine tsum_congr fun k => ?_
  dsimp only [G, embN]
  rw [poincareWeight2CuspZeroCoeff_one_mul χ hm k]
  congr 2; push_cast; field_simp [hqC]

/-! ## 3. Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: holomorphicity on `ℍ` and exact `1`-periodic `q`-expansion at `s = 0`
for `poincareWeight2Cont 5 χ 1 · 0` (for every even character `χ` mod `5`). -/
example (χ : DirichletCharacter ℂ 5) (hχ : χ (-1) = 1) (z : ℍ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun w : ℍ => poincareWeight2Cont 5 χ 1 w 0) ∧
    IsZeroAtImInfty ((fun w => poincareWeight2Cont 5 χ 1 w 0) ∣[(2 : ℤ)] ModularGroup.S) ∧
    poincareWeight2Cont 5 χ 1 z 0 =
      ∑' n : ℕ+, poincareWeight2Coeff 5 χ 1 n.1 *
        Complex.exp (2 * π * Complex.I * (n.1 : ℂ) * (z : ℂ)) :=
  ⟨mdifferentiable_poincareWeight2Cont_zero χ le_rfl,
   isZeroAtImInfty_poincareWeight2Cont_zero_slash hχ le_rfl ModularGroup.S,
   poincareWeight2Cont_zero_eq_qseries χ le_rfl z⟩

end Foundations.LibGL2.Weight2Petersson
