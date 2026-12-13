/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-GL2` ` Real-Analytic Eisenstein Series):
1. Positive-definite binary quadratic form `epsteinQuad z c d = |c z + d|² / Im z` with explicit
   uniform ellipticity bound `epsteinMin z * (c² + d²) ≤ epsteinQuad z c d`.
2. 2D Epstein lattice theta series `epsteinTheta z t = ∑_{(c, d) ∈ ℤ²} exp(-π t |c z + d|² / y)`:
   absolute summability, continuity on `(0, ∞)`, exact 2D Poisson functional equation
   `epsteinTheta z t = t⁻¹ * epsteinTheta z t⁻¹` proved directly from Mathlib's
   `Complex.tsum_exp_neg_quadratic`, and explicit exponential decay
   `0 ≤ epsteinTheta z t - 1 ≤ epsteinDecayConst z * exp(-(π * epsteinMin z / 2) * t)` on `[1, ∞)`.
3. Classical `Γ₀(q)` real-analytic Eisenstein series `eisensteinSeries q z s` (`Re s > 1`):
   absolute convergence (`summable_eisensteinSeries`), exact `Γ₀(q)`-invariance
   (`eisensteinSeries_smul_gamma0`), real positivity (`eisensteinSeries_real_ge`), and exact
   hyperbolic-volume residue normalization `eisensteinResidue q = 3 / (π * [SL₂(ℤ) : Γ₀(q)])`
   reusing `FundamentalDomainVolume`.
-/
import Foundations.LibGL2.PoincareCosets
import Foundations.LibGL2.FundamentalDomainVolume
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

set_option autoImplicit false

namespace Foundations.LibGL2

open MeasureTheory Complex UpperHalfPlane ModularGroup CongruenceSubgroup Filter Set
open scoped MatrixGroups Modular Real Topology BigOperators

/-! ## 1. 2D Epstein Quadratic Form & Lattice Theta Series -/

/-- Positive-definite binary quadratic form `Q_z(c, d) = |c z + d|² / Im z` on `ℤ × ℤ`. -/
noncomputable def epsteinQuad (z : ℍ) (c d : ℤ) : ℝ :=
  Complex.normSq ((c : ℂ) * (z : ℂ) + (d : ℂ)) / z.im

/-- Explicit ellipticity constant `α(z) = Im(z) / (4 (1 + Re(z)² + Im(z)²)) > 0`. -/
noncomputable def epsteinMin (z : ℍ) : ℝ :=
  z.im / (4 * (1 + z.re ^ 2 + z.im ^ 2))

lemma epsteinMin_pos (z : ℍ) : 0 < epsteinMin z := by
  unfold epsteinMin
  have hy := z.im_pos
  positivity

lemma epsteinQuad_eq (z : ℍ) (c d : ℤ) :
    epsteinQuad z c d = (((c : ℝ) * z.re + (d : ℝ)) ^ 2 + (c : ℝ) ^ 2 * z.im ^ 2) / z.im := by
  unfold epsteinQuad
  congr 1
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.add_im, Complex.mul_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
    zero_mul, sub_zero, add_zero]
  ring

lemma epsteinQuad_nonneg (z : ℍ) (c d : ℤ) : 0 ≤ epsteinQuad z c d := by
  rw [epsteinQuad_eq]
  exact div_nonneg (by positivity) z.im_pos.le

/-- Uniform ellipticity lower bound `epsteinMin z * (c² + d²) ≤ epsteinQuad z c d`. -/
theorem epsteinMin_mul_sq_le_epsteinQuad (z : ℍ) (c d : ℤ) :
    epsteinMin z * ((c : ℝ) ^ 2 + (d : ℝ) ^ 2) ≤ epsteinQuad z c d := by
  rw [epsteinQuad_eq, epsteinMin]
  have hy : 0 < z.im := z.im_pos
  have hD : (0 : ℝ) < 4 * (1 + z.re ^ 2 + z.im ^ 2) := by positivity
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hD hy]
  have hmain : z.im ^ 2 * ((c : ℝ) ^ 2 + (d : ℝ) ^ 2) ≤
      (((c : ℝ) * z.re + (d : ℝ)) ^ 2 + (c : ℝ) ^ 2 * z.im ^ 2) *
        (4 * (1 + z.re ^ 2 + z.im ^ 2)) := by
    by_cases h : |(c : ℝ) * z.re + (d : ℝ)| ≥ |(d : ℝ)| / 2
    · have h1 : (d : ℝ) ^ 2 / 4 ≤ ((c : ℝ) * z.re + (d : ℝ)) ^ 2 := by
        have hsq : ((d : ℝ) / 2) ^ 2 ≤ ((c : ℝ) * z.re + (d : ℝ)) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; exact h)
        nlinarith
      have h2 : z.im ^ 2 ≤ 1 + z.re ^ 2 + z.im ^ 2 := by nlinarith
      have hA : z.im ^ 2 * ((d : ℝ) ^ 2 / 4) ≤ (1 + z.re ^ 2 + z.im ^ 2) * ((c : ℝ) * z.re + (d : ℝ)) ^ 2 :=
        mul_le_mul h2 h1 (by positivity) (by positivity)
      have hB : z.im ^ 2 * (c : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 * z.im ^ 2 * (4 * (1 + z.re ^ 2 + z.im ^ 2)) := by
        have : (1 : ℝ) ≤ 4 * (1 + z.re ^ 2 + z.im ^ 2) := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
        nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg (sq_nonneg (c : ℝ)) (sq_nonneg z.im))]
      linarith
    · push Not at h
      have htri : |(d : ℝ)| ≤ |(c : ℝ) * z.re + (d : ℝ)| + |(c : ℝ) * z.re| := by
        calc |(d : ℝ)| = |((c : ℝ) * z.re + (d : ℝ)) - (c : ℝ) * z.re| := by ring_nf
          _ ≤ |(c : ℝ) * z.re + (d : ℝ)| + |(c : ℝ) * z.re| := abs_sub _ _
      have hcd : |(d : ℝ)| / 2 ≤ |(c : ℝ) * z.re| := by linarith
      have hsq : (d : ℝ) ^ 2 / 4 ≤ (c : ℝ) ^ 2 * z.re ^ 2 := by
        have hsq' : ((d : ℝ) / 2) ^ 2 ≤ ((c : ℝ) * z.re) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; exact hcd)
        nlinarith
      have hA : z.im ^ 2 * ((d : ℝ) ^ 2 / 4) ≤ z.im ^ 2 * ((c : ℝ) ^ 2 * z.re ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg z.im)
      have hB : 0 ≤ ((c : ℝ) * z.re + (d : ℝ)) ^ 2 * (4 * (1 + z.re ^ 2 + z.im ^ 2)) := by positivity
      have hC : 0 ≤ (c : ℝ) ^ 2 * z.im ^ 2 * (4 * z.im ^ 2) := by positivity
      have hD' : 0 ≤ (c : ℝ) ^ 2 * z.im ^ 2 := by positivity
      linarith
  nlinarith

private lemma int_sq_ge_one_of_ne_zero {n : ℤ} (hn : n ≠ 0) : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
  have h1 : (1 : ℤ) ≤ n ^ 2 := by
    rcases lt_or_gt_of_ne hn with hlt | hgt <;> nlinarith
  exact_mod_cast h1

lemma epsteinQuad_pos_of_ne_zero (z : ℍ) {p : ℤ × ℤ} (hp : p ≠ (0, 0)) :
    0 < epsteinQuad z p.1 p.2 := by
  have hne : (1 : ℝ) ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
    have h1 : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
      by_contra h; push Not at h; exact hp (Prod.ext h.1 h.2)
    rcases h1 with hc | hd
    · linarith [int_sq_ge_one_of_ne_zero hc, sq_nonneg (p.2 : ℝ)]
    · linarith [int_sq_ge_one_of_ne_zero hd, sq_nonneg (p.1 : ℝ)]
  exact lt_of_lt_of_le (mul_pos (epsteinMin_pos z) (by linarith))
    (epsteinMin_mul_sq_le_epsteinQuad z p.1 p.2)

/-- 1D Gaussian summability over `ℤ`: `∑_{n ∈ ℤ} exp(-a n²)` is summable for `a > 0`. -/
lemma summable_exp_neg_mul_int_sq {a : ℝ} (ha : 0 < a) :
    Summable fun n : ℤ => Real.exp (-a * (n : ℝ) ^ 2) := by
  have h1 : Summable fun n : ℕ => Real.exp (-a) ^ n :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  have hnat : Summable fun n : ℕ => Real.exp (-a * (n : ℝ) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_) h1
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
    nlinarith
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat, by simpa [neg_sq] using hnat⟩

/-- 2D Epstein lattice theta function `Θ_z(t) = ∑_{(c, d) ∈ ℤ²} exp(-π t |c z + d|² / Im z)`. -/
noncomputable def epsteinTheta (z : ℍ) (t : ℝ) : ℝ :=
  ∑' p : ℤ × ℤ, Real.exp (-π * t * epsteinQuad z p.1 p.2)

lemma summable_epsteinTheta_term (z : ℍ) {t : ℝ} (ht : 0 < t) :
    Summable fun p : ℤ × ℤ => Real.exp (-π * t * epsteinQuad z p.1 p.2) := by
  have ha : 0 < π * t * epsteinMin z := mul_pos (mul_pos Real.pi_pos ht) (epsteinMin_pos z)
  have hprod : Summable fun p : ℤ × ℤ =>
      Real.exp (-(π * t * epsteinMin z) * (p.1 : ℝ) ^ 2) *
        Real.exp (-(π * t * epsteinMin z) * (p.2 : ℝ) ^ 2) :=
    (summable_exp_neg_mul_int_sq ha).mul_of_nonneg (summable_exp_neg_mul_int_sq ha)
      (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun p => ?_) hprod
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hQ := epsteinMin_mul_sq_le_epsteinQuad z p.1 p.2
  nlinarith [mul_pos Real.pi_pos ht]

private lemma epsteinTheta_inner1 (z : ℍ) {t : ℝ} (ht : 0 < t) (c : ℤ) :
    (∑' d : ℤ, Complex.exp (-π * (t : ℂ) * ((epsteinQuad z c d : ℝ) : ℂ))) =
      ((z.im / t : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
        ∑' m : ℤ, Complex.exp (-π * ((z.im / t : ℝ) : ℂ) * (m : ℂ) ^ 2 -
          π * ((t * z.im : ℝ) : ℂ) * (c : ℂ) ^ 2 -
          2 * π * Complex.I * (c : ℂ) * (z.re : ℂ) * (m : ℂ)) := by
  have hy : 0 < z.im := z.im_pos
  have hyt : 0 < z.im / t := div_pos hy ht
  have ha1 : 0 < (((z.im / t : ℝ) : ℂ)).re := by simpa using hyt
  have hpois := Complex.tsum_exp_neg_quadratic ha1 (-Complex.I * (c : ℂ) * (z.re : ℂ))
  have hsqrt_ne : (((z.im / t : ℝ) : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hyt.le]
    exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hyt _).ne'
  have hflip : (∑' d : ℤ, Complex.exp (-π / ((z.im / t : ℝ) : ℂ) *
        ((d : ℂ) + Complex.I * (-Complex.I * (c : ℂ) * (z.re : ℂ))) ^ 2)) =
      ((z.im / t : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
        ∑' m : ℤ, Complex.exp (-π * ((z.im / t : ℝ) : ℂ) * (m : ℂ) ^ 2 +
          2 * π * (-Complex.I * (c : ℂ) * (z.re : ℂ)) * (m : ℂ)) := by
    have hmul := congrArg (((z.im / t : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ·) hpois
    have hmul' : ((z.im / t : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
        (1 / ((z.im / t : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
          ∑' n : ℤ, Complex.exp (-π / ((z.im / t : ℝ) : ℂ) *
            ((n : ℂ) + Complex.I * (-Complex.I * (c : ℂ) * (z.re : ℂ))) ^ 2)) =
        ∑' n : ℤ, Complex.exp (-π / ((z.im / t : ℝ) : ℂ) *
          ((n : ℂ) + Complex.I * (-Complex.I * (c : ℂ) * (z.re : ℂ))) ^ 2) := by
      rw [← mul_assoc, mul_one_div_cancel hsqrt_ne, one_mul]
    rw [← hmul', ← hmul]
  have hfac : ∀ d : ℤ,
      Complex.exp (-π * (t : ℂ) * ((epsteinQuad z c d : ℝ) : ℂ)) =
        Complex.exp (-π * ((t * z.im : ℝ) : ℂ) * (c : ℂ) ^ 2) *
          Complex.exp (-π / ((z.im / t : ℝ) : ℂ) *
            ((d : ℂ) + Complex.I * (-Complex.I * (c : ℂ) * (z.re : ℂ))) ^ 2) := fun d => by
    rw [← Complex.exp_add, epsteinQuad_eq]
    congr 1
    have hI2 : Complex.I * (-Complex.I * (c : ℂ) * (z.re : ℂ)) = (c : ℂ) * (z.re : ℂ) := by
      linear_combination -(c : ℂ) * (z.re : ℂ) * Complex.I_sq
    rw [hI2]; push_cast
    have hyC : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    field_simp [hyC, htC]; ring
  simp_rw [hfac, tsum_mul_left, hflip]
  rw [mul_left_comm, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun m => by rw [← Complex.exp_add]; congr 1; ring

private lemma epsteinTheta_inner2 (z : ℍ) {t : ℝ} (ht : 0 < t) (m : ℤ) :
    (∑' c : ℤ, Complex.exp (-π * ((z.im / t : ℝ) : ℂ) * (m : ℂ) ^ 2 -
        π * ((t * z.im : ℝ) : ℂ) * (c : ℂ) ^ 2 -
        2 * π * Complex.I * (c : ℂ) * (z.re : ℂ) * (m : ℂ))) =
      1 / ((t * z.im : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
        ∑' n : ℤ, Complex.exp (-π * ((t⁻¹ : ℝ) : ℂ) * ((epsteinQuad z m n : ℝ) : ℂ)) := by
  have hy : 0 < z.im := z.im_pos
  have hty : 0 < t * z.im := mul_pos ht hy
  have ha2 : 0 < (((t * z.im : ℝ) : ℂ)).re := by simpa using hty
  have hpois2 := Complex.tsum_exp_neg_quadratic ha2 (-Complex.I * (m : ℂ) * (z.re : ℂ))
  have hsep : ∀ c : ℤ,
      Complex.exp (-π * ((z.im / t : ℝ) : ℂ) * (m : ℂ) ^ 2 -
          π * ((t * z.im : ℝ) : ℂ) * (c : ℂ) ^ 2 -
          2 * π * Complex.I * (c : ℂ) * (z.re : ℂ) * (m : ℂ)) =
        Complex.exp (-π * ((z.im / t : ℝ) : ℂ) * (m : ℂ) ^ 2) *
          Complex.exp (-π * ((t * z.im : ℝ) : ℂ) * (c : ℂ) ^ 2 +
            2 * π * (-Complex.I * (m : ℂ) * (z.re : ℂ)) * (c : ℂ)) := fun c => by
    rw [← Complex.exp_add]; congr 1; ring
  simp_rw [hsep, tsum_mul_left, hpois2]
  rw [mul_left_comm, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun n => ?_
  rw [← Complex.exp_add, epsteinQuad_eq]
  congr 1
  have hI2 : Complex.I * (-Complex.I * (m : ℂ) * (z.re : ℂ)) = (m : ℂ) * (z.re : ℂ) := by
    linear_combination -(m : ℂ) * (z.re : ℂ) * Complex.I_sq
  rw [hI2]; push_cast
  have hyC : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  field_simp [hyC, htC]; ring

private lemma epsteinTheta_summable_cm (z : ℍ) {t : ℝ} (ht : 0 < t) :
    Summable fun p : ℤ × ℤ =>
      Complex.exp (-π * ((z.im / t : ℝ) : ℂ) * (p.2 : ℂ) ^ 2 -
        π * ((t * z.im : ℝ) : ℂ) * (p.1 : ℂ) ^ 2 -
        2 * π * Complex.I * (p.1 : ℂ) * (z.re : ℂ) * (p.2 : ℂ)) := by
  have hy : 0 < z.im := z.im_pos
  have hty : 0 < t * z.im := mul_pos ht hy
  have hyt : 0 < z.im / t := div_pos hy ht
  refine Summable.of_norm ?_
  have hdom : Summable fun p : ℤ × ℤ =>
      Real.exp (-(π * (t * z.im)) * (p.1 : ℝ) ^ 2) *
        Real.exp (-(π * (z.im / t)) * (p.2 : ℝ) ^ 2) :=
    (summable_exp_neg_mul_int_sq (mul_pos Real.pi_pos hty)).mul_of_nonneg
      (summable_exp_neg_mul_int_sq (mul_pos Real.pi_pos hyt))
      (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  refine hdom.congr fun p => ?_
  rw [Complex.norm_exp, ← Real.exp_add]
  congr 1
  have hre_I : (2 * (π : ℂ) * Complex.I * (p.1 : ℂ) * (z.re : ℂ) * (p.2 : ℂ)).re = 0 := by
    have : (2 * (π : ℂ) * Complex.I * (p.1 : ℂ) * (z.re : ℂ) * (p.2 : ℂ)) =
        Complex.I * ((2 * π * (p.1 : ℝ) * z.re * (p.2 : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.I_mul_re, Complex.ofReal_im]; norm_num
  have h1 : ((π : ℂ) * ((z.im / t : ℝ) : ℂ) * (p.2 : ℂ) ^ 2).re = π * (z.im / t) * (p.2 : ℝ) ^ 2 := by
    rw [show (π : ℂ) * ((z.im / t : ℝ) : ℂ) * (p.2 : ℂ) ^ 2 =
      ((π * (z.im / t) * (p.2 : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  have h2 : ((π : ℂ) * ((t * z.im : ℝ) : ℂ) * (p.1 : ℂ) ^ 2).re = π * (t * z.im) * (p.1 : ℝ) ^ 2 := by
    rw [show (π : ℂ) * ((t * z.im : ℝ) : ℂ) * (p.1 : ℂ) ^ 2 =
      ((π * (t * z.im) * (p.1 : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  have hneg : (-((π : ℂ) * ((z.im / t : ℝ) : ℂ) * (p.2 : ℂ) ^ 2)).re =
      -(π * (z.im / t) * (p.2 : ℝ) ^ 2) := by rw [Complex.neg_re, h1]
  have harg : (-π * ((z.im / t : ℝ) : ℂ) * (p.2 : ℂ) ^ 2 -
      π * ((t * z.im : ℝ) : ℂ) * (p.1 : ℂ) ^ 2 -
      2 * π * Complex.I * (p.1 : ℂ) * (z.re : ℂ) * (p.2 : ℂ)).re =
    -(π * (t * z.im)) * (p.1 : ℝ) ^ 2 + -(π * (z.im / t)) * (p.2 : ℝ) ^ 2 := by
    rw [Complex.sub_re, Complex.sub_re, hre_I, sub_zero, h2,
      show -π * ((z.im / t : ℝ) : ℂ) * (p.2 : ℂ) ^ 2 =
        -((π : ℂ) * ((z.im / t : ℝ) : ℂ) * (p.2 : ℂ) ^ 2) by ring, hneg]
    ring
  exact harg.symm

/-- **Exact 2D Epstein Theta Functional Equation (`Θ_z(t) = t⁻¹ Θ_z(t⁻¹)`):**
Proved unconditionally from Mathlib's 1D Gaussian Poisson summation (`Complex.tsum_exp_neg_quadratic`)
applied twice (first in `d ∈ ℤ`, then in `c ∈ ℤ` after `Summable.tsum_comm'`). -/
theorem epsteinTheta_functional_equation (z : ℍ) {t : ℝ} (ht : 0 < t) :
    epsteinTheta z t = t⁻¹ * epsteinTheta z t⁻¹ := by
  have hy : 0 < z.im := z.im_pos
  have hty : 0 < t * z.im := mul_pos ht hy
  have hyt : 0 < z.im / t := div_pos hy ht
  suffices hC : ((epsteinTheta z t : ℝ) : ℂ) = ((t⁻¹ * epsteinTheta z t⁻¹ : ℝ) : ℂ) by
    exact Complex.ofReal_injective hC
  have hprod_of : ∀ {u : ℝ}, 0 < u → ((epsteinTheta z u : ℝ) : ℂ) =
      ∑' c : ℤ, ∑' d : ℤ, Complex.exp (-π * (u : ℂ) * ((epsteinQuad z c d : ℝ) : ℂ)) := fun {u} hu => by
    unfold epsteinTheta; rw [Complex.ofReal_tsum]
    have hsumC : Summable fun p : ℤ × ℤ =>
        Complex.exp (-π * (u : ℂ) * ((epsteinQuad z p.1 p.2 : ℝ) : ℂ)) := by
      refine Summable.of_norm ((summable_epsteinTheta_term z hu).congr fun p => ?_)
      rw [show (-π * (u : ℂ) * ((epsteinQuad z p.1 p.2 : ℝ) : ℂ)) =
        ((-π * u * epsteinQuad z p.1 p.2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [← hsumC.tsum_prod' (fun b => hsumC.prod_factor b)]
    exact tsum_congr fun p => by rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  have hsum_cm := epsteinTheta_summable_cm z ht
  have hsqrt_prod : ((z.im / t : ℝ) : ℂ) ^ (1 / 2 : ℂ) * (1 / ((t * z.im : ℝ) : ℂ) ^ (1 / 2 : ℂ)) =
      ((t⁻¹ : ℝ) : ℂ) := by
    have h1 : ((z.im / t : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (((z.im / t) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.ofReal_cpow hyt.le]
    have h2 : ((t * z.im : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (((t * z.im) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.ofReal_cpow hty.le]
    rw [h1, h2, one_div (((t * z.im) ^ (1 / 2 : ℝ) : ℝ) : ℂ), ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    congr 1
    rw [Real.div_rpow hy.le ht.le, Real.mul_rpow ht.le hy.le, mul_inv, div_eq_mul_inv]
    have hys : z.im ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
    have hts : t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = t := by
      rw [← Real.rpow_add ht]; norm_num
    have hts_ne : t ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
    field_simp [hys, ht.ne', hts_ne]
    rw [sq, hts]
  rw [hprod_of ht]
  simp_rw [epsteinTheta_inner1 z ht]
  rw [tsum_mul_left, ← Summable.tsum_comm' hsum_cm (fun c => hsum_cm.prod_factor c)
    (fun m => (hsum_cm.comp_injective Prod.swap_injective).prod_factor m)]
  simp_rw [epsteinTheta_inner2 z ht]
  rw [tsum_mul_left, ← mul_assoc, hsqrt_prod, ← hprod_of (inv_pos.mpr ht), Complex.ofReal_mul]

/-! ## 2. Continuity & Exponential Decay of `epsteinTheta z t - 1` on `[1, ∞)` -/

lemma epsteinTheta_sub_one_eq_tsum (z : ℍ) {t : ℝ} (ht : 0 < t) :
    epsteinTheta z t - 1 =
      ∑' p : {p : ℤ × ℤ // p ≠ (0, 0)}, Real.exp (-π * t * epsteinQuad z p.1.1 p.1.2) := by
  unfold epsteinTheta
  have hsum := summable_epsteinTheta_term z ht
  have h0 : Real.exp (-π * t * epsteinQuad z (0 : ℤ) (0 : ℤ)) = 1 := by simp [epsteinQuad]
  have hsplit := hsum.tsum_eq_add_tsum_ite (0, 0)
  rw [h0] at hsplit
  have hsub : (∑' p : ℤ × ℤ, if p = (0, 0) then (0 : ℝ) else Real.exp (-π * t * epsteinQuad z p.1 p.2)) =
      ∑' p : {p : ℤ × ℤ // p ≠ (0, 0)}, Real.exp (-π * t * epsteinQuad z p.1.1 p.1.2) := by
    rw [← tsum_subtype_eq_of_support_subset (s := {p : ℤ × ℤ | p ≠ (0, 0)})]
    · refine tsum_congr fun p => ?_; exact ite_eq_right_iff.mpr fun h => absurd h p.2
    · intro p hp; simp only [Function.mem_support, ne_eq, Set.mem_ofPred_eq] at hp ⊢
      intro h0'; exact hp (by simp [h0'])
  linarith

lemma epsteinTheta_sub_one_nonneg (z : ℍ) {t : ℝ} (ht : 0 < t) :
    0 ≤ epsteinTheta z t - 1 := by
  rw [epsteinTheta_sub_one_eq_tsum z ht]
  exact tsum_nonneg fun _ => (Real.exp_pos _).le

/-- Explicit decay prefactor `C_Θ(z) = (∑_{n ∈ ℤ} exp(-π α(z) n² / 2))²` for `t ≥ 1`. -/
noncomputable def epsteinDecayConst (z : ℍ) : ℝ :=
  (∑' n : ℤ, Real.exp (-(π * epsteinMin z / 2) * (n : ℝ) ^ 2)) ^ 2

lemma epsteinDecayConst_pos (z : ℍ) : 0 < epsteinDecayConst z := by
  unfold epsteinDecayConst
  have ha : 0 < π * epsteinMin z / 2 := by linarith [mul_pos Real.pi_pos (epsteinMin_pos z)]
  have hpos : 0 < ∑' n : ℤ, Real.exp (-(π * epsteinMin z / 2) * (n : ℝ) ^ 2) :=
    lt_of_lt_of_le (Real.exp_pos _)
      ((summable_exp_neg_mul_int_sq ha).le_tsum (0 : ℤ) (fun _ _ => (Real.exp_pos _).le))
  positivity

/-- Explicit exponential decay `0 ≤ Θ_z(t) - 1 ≤ C_Θ(z) · exp(-π α(z) t / 2)` for all `t ≥ 1`. -/
theorem epsteinTheta_sub_one_le_exp (z : ℍ) {t : ℝ} (ht : 1 ≤ t) :
    epsteinTheta z t - 1 ≤ epsteinDecayConst z * Real.exp (-(π * epsteinMin z / 2) * t) := by
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  rw [epsteinTheta_sub_one_eq_tsum z ht0]
  have ha : 0 < π * epsteinMin z / 2 := by linarith [mul_pos Real.pi_pos (epsteinMin_pos z)]
  have h1d := summable_exp_neg_mul_int_sq ha
  have h2d : Summable fun p : ℤ × ℤ =>
      Real.exp (-(π * epsteinMin z / 2) * (p.1 : ℝ) ^ 2) *
        Real.exp (-(π * epsteinMin z / 2) * (p.2 : ℝ) ^ 2) :=
    h1d.mul_of_nonneg h1d (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  have hconst : ∑' p : ℤ × ℤ,
      Real.exp (-(π * epsteinMin z / 2) * (p.1 : ℝ) ^ 2) *
        Real.exp (-(π * epsteinMin z / 2) * (p.2 : ℝ) ^ 2) = epsteinDecayConst z := by
    rw [← h1d.tsum_mul_tsum h1d h2d, ← sq]; rfl
  have hterm : ∀ p : {p : ℤ × ℤ // p ≠ (0, 0)},
      Real.exp (-π * t * epsteinQuad z p.1.1 p.1.2) ≤
        Real.exp (-(π * epsteinMin z / 2) * t) *
          (Real.exp (-(π * epsteinMin z / 2) * (p.1.1 : ℝ) ^ 2) *
            Real.exp (-(π * epsteinMin z / 2) * (p.1.2 : ℝ) ^ 2)) := by
    intro p
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hQ := epsteinMin_mul_sq_le_epsteinQuad z p.1.1 p.1.2
    have hge1 : (1 : ℝ) ≤ (p.1.1 : ℝ) ^ 2 + (p.1.2 : ℝ) ^ 2 := by
      have h1 : p.1.1 ≠ 0 ∨ p.1.2 ≠ 0 := by
        by_contra h; push Not at h; exact p.2 (Prod.ext h.1 h.2)
      rcases h1 with hc | hd
      · linarith [int_sq_ge_one_of_ne_zero hc, sq_nonneg (p.1.2 : ℝ)]
      · linarith [int_sq_ge_one_of_ne_zero hd, sq_nonneg (p.1.1 : ℝ)]
    have hα : 0 < π * epsteinMin z := mul_pos Real.pi_pos (epsteinMin_pos z)
    have hstep1 : π * epsteinMin z * t * ((p.1.1 : ℝ) ^ 2 + (p.1.2 : ℝ) ^ 2) ≤
        π * t * epsteinQuad z p.1.1 p.1.2 := by
      have hpt : 0 < π * t := mul_pos Real.pi_pos ht0
      have := mul_le_mul_of_nonneg_left hQ hpt.le
      linarith
    have hts : (t + ((p.1.1 : ℝ) ^ 2 + (p.1.2 : ℝ) ^ 2)) / 2 ≤
        t * ((p.1.1 : ℝ) ^ 2 + (p.1.2 : ℝ) ^ 2) := by nlinarith
    have hstep2 : (π * epsteinMin z / 2) * t + (π * epsteinMin z / 2) * ((p.1.1 : ℝ) ^ 2 + (p.1.2 : ℝ) ^ 2) ≤
        π * epsteinMin z * t * ((p.1.1 : ℝ) ^ 2 + (p.1.2 : ℝ) ^ 2) := by
      have := mul_le_mul_of_nonneg_left hts hα.le
      linarith
    linarith
  have hsub_dom : Summable fun p : {p : ℤ × ℤ // p ≠ (0, 0)} =>
      Real.exp (-(π * epsteinMin z / 2) * t) *
        (Real.exp (-(π * epsteinMin z / 2) * (p.1.1 : ℝ) ^ 2) *
          Real.exp (-(π * epsteinMin z / 2) * (p.1.2 : ℝ) ^ 2)) :=
    (h2d.subtype _).mul_left _
  have hsub_lhs : Summable fun p : {p : ℤ × ℤ // p ≠ (0, 0)} =>
      Real.exp (-π * t * epsteinQuad z p.1.1 p.1.2) :=
    (summable_epsteinTheta_term z ht0).subtype _
  have hsub_le_full : (∑' p : {p : ℤ × ℤ // p ≠ (0, 0)},
      Real.exp (-(π * epsteinMin z / 2) * (p.1.1 : ℝ) ^ 2) *
        Real.exp (-(π * epsteinMin z / 2) * (p.1.2 : ℝ) ^ 2)) ≤
      ∑' p : ℤ × ℤ,
        Real.exp (-(π * epsteinMin z / 2) * (p.1 : ℝ) ^ 2) *
          Real.exp (-(π * epsteinMin z / 2) * (p.2 : ℝ) ^ 2) :=
    Summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
      (fun _ _ => by positivity) (fun _ => le_rfl) (h2d.subtype _) h2d
  calc ∑' p : {p : ℤ × ℤ // p ≠ (0, 0)}, Real.exp (-π * t * epsteinQuad z p.1.1 p.1.2)
      ≤ ∑' p : {p : ℤ × ℤ // p ≠ (0, 0)},
          Real.exp (-(π * epsteinMin z / 2) * t) *
            (Real.exp (-(π * epsteinMin z / 2) * (p.1.1 : ℝ) ^ 2) *
              Real.exp (-(π * epsteinMin z / 2) * (p.1.2 : ℝ) ^ 2)) :=
        hsub_lhs.tsum_le_tsum hterm hsub_dom
    _ = Real.exp (-(π * epsteinMin z / 2) * t) *
          ∑' p : {p : ℤ × ℤ // p ≠ (0, 0)},
            Real.exp (-(π * epsteinMin z / 2) * (p.1.1 : ℝ) ^ 2) *
              Real.exp (-(π * epsteinMin z / 2) * (p.1.2 : ℝ) ^ 2) := tsum_mul_left
    _ ≤ Real.exp (-(π * epsteinMin z / 2) * t) *
          ∑' p : ℤ × ℤ,
            Real.exp (-(π * epsteinMin z / 2) * (p.1 : ℝ) ^ 2) *
              Real.exp (-(π * epsteinMin z / 2) * (p.2 : ℝ) ^ 2) := by gcongr
    _ = epsteinDecayConst z * Real.exp (-(π * epsteinMin z / 2) * t) := by rw [hconst, mul_comm]

lemma continuous_epsteinTheta (z : ℍ) :
    ContinuousOn (fun t : ℝ => epsteinTheta z t) (Ioi (0 : ℝ)) := by
  intro t₀ ht₀
  have ht₀_pos : 0 < t₀ := Set.mem_Ioi.mp ht₀
  let ε : ℝ := t₀ / 2
  have hε : 0 < ε := half_pos ht₀_pos
  have hu : ContinuousOn (fun t : ℝ => epsteinTheta z t) (Ici ε) := by
    apply continuousOn_tsum (u := fun p : ℤ × ℤ => Real.exp (-π * ε * epsteinQuad z p.1 p.2))
    · intro p; fun_prop
    · exact summable_epsteinTheta_term z hε
    · intro p t ht
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.mpr
      have hQ := epsteinQuad_nonneg z p.1 p.2
      have ht' : ε ≤ t := Set.mem_Ici.mp ht
      have hpiQ : 0 ≤ π * epsteinQuad z p.1 p.2 := mul_nonneg Real.pi_pos.le hQ
      nlinarith
  exact (hu.continuousAt (Ici_mem_nhds (show ε < t₀ by simp only [ε]; linarith))).continuousWithinAt

/-! ## 3. Classical `Γ₀(q)` Real-Analytic Eisenstein Series `E_q(z, s)` & Volume Residue -/

/-- Classical real-analytic Eisenstein series on `Γ₀(q)` for `Re s > 1`:
`E_q(z, s) := ∑_{r ∈ Γ_∞ \ Γ₀(q)} (Im (γ_r · z))^s`. -/
noncomputable def eisensteinSeries (q : ℕ) (z : ℍ) (s : ℂ) : ℂ :=
  ∑' r : PoincareBottomRow q, (((poincareRep r • z : ℍ).im : ℝ) : ℂ) ^ s

lemma im_poincareRep_smul_eq (q : ℕ) (r : PoincareBottomRow q) (z : ℍ) :
    (poincareRep r • z : ℍ).im = (epsteinQuad z r.1.1 r.1.2)⁻¹ := by
  have him : (poincareRep r • z : ℍ).im =
      z.im / Complex.normSq (UpperHalfPlane.denom (poincareRep r : GL (Fin 2) ℝ) z) := by
    simpa using UpperHalfPlane.im_smul_eq_div_normSq (poincareRep r : GL (Fin 2) ℝ) z
  rw [him, denom_sl2z_apply, poincareRep_10, poincareRep_11, epsteinQuad, inv_div]

/-- Absolute convergence of `eisensteinSeries q z s` for all `Re s > 1`. -/
theorem summable_eisensteinSeries (q : ℕ) (z : ℍ) {s : ℂ} (hs : 1 < s.re) :
    Summable fun r : PoincareBottomRow q => (((poincareRep r • z : ℍ).im : ℝ) : ℂ) ^ s := by
  refine Summable.of_norm ?_
  have h2s : 2 < 2 * s.re := by linarith
  have hbase := summable_bottomRowVec_rpow (q := q) (1 : SL(2, ℤ)) h2s
  have hdom : Summable fun r : PoincareBottomRow q =>
      (epsteinMin z) ^ (-s.re) *
        (‖(![(poincareRep r * 1) 1 0, (poincareRep r * 1) 1 1] : Fin 2 → ℤ)‖ ^ (2 * s.re))⁻¹ :=
    hbase.mul_left _
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_) hdom
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (poincareRep r • z : ℍ).im_pos,
    im_poincareRep_smul_eq, Real.inv_rpow (epsteinQuad_nonneg z r.1.1 r.1.2)]
  have hvec_sq : ‖(![(poincareRep r * 1) 1 0, (poincareRep r * 1) 1 1] : Fin 2 → ℤ)‖ ^ 2 ≤
      (r.1.1 : ℝ) ^ 2 + (r.1.2 : ℝ) ^ 2 := by
    rw [mul_one, poincareRep_10, poincareRep_11, Pi.norm_def]
    have hsup : ((Finset.univ.sup fun b : Fin 2 => ‖(![r.1.1, r.1.2] : Fin 2 → ℤ) b‖₊ : NNReal) : ℝ) =
        max (‖(r.1.1 : ℤ)‖₊ : ℝ) (‖(r.1.2 : ℤ)‖₊ : ℝ) := by
      simp [Fin.univ_succ, Finset.sup_insert, Finset.sup_singleton]
    rw [hsup]
    have h0 : (‖(r.1.1 : ℤ)‖₊ : ℝ) ^ 2 = (r.1.1 : ℝ) ^ 2 := by
      rw [coe_nnNorm, Int.norm_eq_abs, sq_abs]
    have h1 : (‖(r.1.2 : ℤ)‖₊ : ℝ) ^ 2 = (r.1.2 : ℝ) ^ 2 := by
      rw [coe_nnNorm, Int.norm_eq_abs, sq_abs]
    rcases le_total (‖(r.1.1 : ℤ)‖₊ : ℝ) (‖(r.1.2 : ℤ)‖₊ : ℝ) with hle | hle
    · rw [max_eq_right hle, h1]; linarith [sq_nonneg (r.1.1 : ℝ)]
    · rw [max_eq_left hle, h0]; linarith [sq_nonneg (r.1.2 : ℝ)]
  have hvec_pos : 0 < ‖(![(poincareRep r * 1) 1 0, (poincareRep r * 1) 1 1] : Fin 2 → ℤ)‖ :=
    norm_pos_iff.mpr (bottomRowVec_mul_ne_zero 1 r)
  have hlo : epsteinMin z * ‖(![(poincareRep r * 1) 1 0, (poincareRep r * 1) 1 1] : Fin 2 → ℤ)‖ ^ 2 ≤
      epsteinQuad z r.1.1 r.1.2 :=
    (mul_le_mul_of_nonneg_left hvec_sq (epsteinMin_pos z).le).trans
      (epsteinMin_mul_sq_le_epsteinQuad z r.1.1 r.1.2)
  have hbase_pos : 0 < epsteinMin z * ‖(![(poincareRep r * 1) 1 0, (poincareRep r * 1) 1 1] : Fin 2 → ℤ)‖ ^ 2 :=
    mul_pos (epsteinMin_pos z) (sq_pos_of_pos hvec_pos)
  have hpow_le : (epsteinMin z * ‖(![(poincareRep r * 1) 1 0, (poincareRep r * 1) 1 1] : Fin 2 → ℤ)‖ ^ 2) ^ s.re ≤
      (epsteinQuad z r.1.1 r.1.2) ^ s.re :=
    Real.rpow_le_rpow hbase_pos.le hlo (by linarith)
  have hinv_le := inv_anti₀ (Real.rpow_pos_of_pos hbase_pos s.re) hpow_le
  refine hinv_le.trans (le_of_eq ?_)
  rw [Real.mul_rpow (epsteinMin_pos z).le (sq_nonneg _), mul_inv,
    ← Real.rpow_neg (epsteinMin_pos z).le,
    ← Real.rpow_natCast (‖_‖) 2, ← Real.rpow_mul hvec_pos.le,
    show ((2 : ℕ) : ℝ) * s.re = 2 * s.re by norm_cast]

/-- Exact `Γ₀(q)`-invariance of `eisensteinSeries q z s` for `Re s > 1`. -/
theorem eisensteinSeries_smul_gamma0 (q : ℕ) (σ : SL(2, ℤ)) (hσ : σ ∈ Gamma0 q)
    (z : ℍ) {s : ℂ} (_hs : 1 < s.re) :
    eisensteinSeries q (σ • z) s = eisensteinSeries q z s := by
  unfold eisensteinSeries
  have hterm : ∀ r : PoincareBottomRow q,
      (((poincareRep r • (σ • z) : ℍ).im : ℝ) : ℂ) ^ s =
        (((poincareRep (bottomRowMulEquiv σ hσ r) • z : ℍ).im : ℝ) : ℂ) ^ s := by
    intro r
    dsimp only [bottomRowMulEquiv, Equiv.coe_fn_mk]
    obtain ⟨b, n, hfac⟩ := eq_sign_T_zpow_mul_poincareRep (poincareRep r * σ)
      (mul_mem (poincareRep_mem_gamma0 r) hσ)
    have hsign : ∀ w : ℍ, (((if b then (1 : SL(2, ℤ)) else (-1 : SL(2, ℤ))) • w : ℍ).im) = w.im := by
      intro w; cases b
      · have h1 : toPSL2Z (-1 : SL(2, ℤ)) = 1 := by
          show (QuotientGroup.mk (-1 : SL(2, ℤ)) : PSL2Z) = 1
          exact (QuotientGroup.eq_one_iff (-1 : SL(2, ℤ))).mpr (Subgroup.mem_zpowers (-1 : SL(2, ℤ)))
        have hneg_smul : ((-1 : SL(2, ℤ)) • w : ℍ) = w := by
          rw [← toPSL2Z_smul, h1, one_smul]
        simp only [Bool.false_eq_true, ↓reduceIte, hneg_smul]
      · simp only [↓reduceIte, one_smul]
    have him_eq : ((poincareRep r • (σ • z) : ℍ).im) =
        (poincareRep (bottomRowOf (poincareRep r * σ) (mul_mem (poincareRep_mem_gamma0 r) hσ)) • z : ℍ).im := by
      conv_lhs => rw [← mul_smul, hfac]
      rw [mul_smul, mul_smul, hsign, UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.vadd_im]
    rw [him_eq]
  calc ∑' r : PoincareBottomRow q, (((poincareRep r • (σ • z) : ℍ).im : ℝ) : ℂ) ^ s
      = ∑' r : PoincareBottomRow q, (((poincareRep (bottomRowMulEquiv σ hσ r) • z : ℍ).im : ℝ) : ℂ) ^ s :=
        tsum_congr hterm
    _ = ∑' r : PoincareBottomRow q, (((poincareRep r • z : ℍ).im : ℝ) : ℂ) ^ s :=
        (bottomRowMulEquiv σ hσ).tsum_eq (fun r : PoincareBottomRow q =>
          (((poincareRep r • z : ℍ).im : ℝ) : ℂ) ^ s)

/-- Positivity lower bound `y^σ ≤ Re E_q(z, σ)` for real `σ > 1`. -/
theorem eisensteinSeries_real_ge (q : ℕ) (z : ℍ) {σ : ℝ} (hσ : 1 < σ) :
    z.im ^ σ ≤ (eisensteinSeries q z (σ : ℂ)).re := by
  unfold eisensteinSeries
  have hsum := summable_eisensteinSeries q z (s := (σ : ℂ)) (by simpa using hσ)
  have hreal : ∀ r : PoincareBottomRow q,
      (((poincareRep r • z : ℍ).im : ℝ) : ℂ) ^ (σ : ℂ) =
        (((poincareRep r • z : ℍ).im ^ σ : ℝ) : ℂ) := fun r =>
    (Complex.ofReal_cpow (poincareRep r • z : ℍ).im_pos.le σ).symm
  simp_rw [hreal]
  rw [← Complex.ofReal_tsum, Complex.ofReal_re]
  have hsumR : Summable fun r : PoincareBottomRow q => (poincareRep r • z : ℍ).im ^ σ := by
    refine hsum.norm.congr fun r => ?_
    rw [hreal r, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (poincareRep r • z : ℍ).im_pos.le _)]
  have h1 := hsumR.le_tsum (poincareBottomRowOne q)
    (fun r _ => Real.rpow_nonneg (poincareRep r • z : ℍ).im_pos.le _)
  simpa [poincareRep_one] using h1

/-- Canonical hyperbolic-volume Eisenstein residue `1 / vol(Γ₀(q) \ ℍ)` reusing `FundamentalDomainVolume`. -/
noncomputable def eisensteinResidue (q : ℕ) [NeZero q] : ℝ :=
  ((volume (subgroupFD (pslSubgroup (Gamma0 q)))).toReal)⁻¹

theorem eisensteinResidue_eq (q : ℕ) [NeZero q] :
    eisensteinResidue q = 3 / (π * ((Gamma0 q).index : ℝ)) := by
  unfold eisensteinResidue
  rw [volume_subgroupFD_toReal_eq_index_mul_pi_div_three,
    show (pslSubgroup (Gamma0 q)).index = pslIndex (Gamma0 q) from rfl,
    pslIndex_gamma0 q]
  field_simp [Real.pi_ne_zero]

theorem gamma0_one_index : (Gamma0 1).index = 1 := by
  rw [show Gamma0 1 = ⊤ from by
    ext g; simp only [Gamma0_mem, Subgroup.mem_top, iff_true]; exact Subsingleton.elim _ _]
  exact Subgroup.index_top

/-- Sign helper `true ↦ 1, false ↦ -1` for the primitive-lattice factorization of `ℤ² \ {(0,0)}`. -/
def sgnInt (b : Bool) : ℤ := if b then 1 else -1

private noncomputable def nzIntPairInv (x : Bool × ℕ+ × PoincareBottomRow 1) :
    {p : ℤ × ℤ // p ≠ (0, 0)} :=
  ⟨(sgnInt x.1 * (x.2.1.1 : ℤ) * x.2.2.1.1, sgnInt x.1 * (x.2.1.1 : ℤ) * x.2.2.1.2), by
    intro h0
    have hsgn : sgnInt x.1 ≠ 0 := by cases x.1 <;> decide
    have hne : sgnInt x.1 * (x.2.1.1 : ℤ) ≠ 0 := mul_ne_zero hsgn (by exact_mod_cast x.2.1.2.ne')
    have h1 : x.2.2.1.1 = 0 := (mul_eq_zero.mp (congrArg Prod.fst h0)).resolve_left hne
    have h2 : x.2.2.1.2 = 0 := (mul_eq_zero.mp (congrArg Prod.snd h0)).resolve_left hne
    rcases x.2.2.2.2.2 with hpos | ⟨_, hd1⟩ <;> omega⟩

/-- Exact bijection `Bool × ℕ+ × (Γ̄_∞ \ SL₂(ℤ)) ≃ ℤ² \ {(0, 0)}` factoring every nonzero lattice
point uniquely as `±g · (c₀, d₀)` with `gcd(c₀, d₀) = 1`. -/
noncomputable def nzIntPairEquiv :
    Bool × ℕ+ × PoincareBottomRow 1 ≃ {p : ℤ × ℤ // p ≠ (0, 0)} :=
  Equiv.ofBijective nzIntPairInv <| by
    refine ⟨?_, ?_⟩
    · rintro ⟨b₁, g₁, r₁⟩ ⟨b₂, g₂, r₂⟩ h
      have hf := congrArg (fun p : {p : ℤ × ℤ // p ≠ (0, 0)} => p.1.1) h
      have hs := congrArg (fun p : {p : ℤ × ℤ // p ≠ (0, 0)} => p.1.2) h
      dsimp only [nzIntPairInv] at hf hs
      have hgcd : ∀ (b : Bool) (g : ℕ+) (r : PoincareBottomRow 1),
          Int.gcd (sgnInt b * (g.1 : ℤ) * r.1.1) (sgnInt b * (g.1 : ℤ) * r.1.2) = g.1 := fun b g r => by
        rw [Int.gcd_mul_left, Int.isCoprime_iff_gcd_eq_one.mp r.2.2.1, mul_one]
        cases b <;> simp [sgnInt]
      have hg_eq : g₁ = g₂ := Subtype.ext (by rw [← hgcd b₁ g₁ r₁, ← hgcd b₂ g₂ r₂, hf, hs])
      subst hg_eq
      have hg0 : (g₁.1 : ℤ) ≠ 0 := by exact_mod_cast g₁.2.ne'
      have hc : sgnInt b₁ * r₁.1.1 = sgnInt b₂ * r₂.1.1 := mul_right_cancel₀ hg0 (by linarith)
      have hd : sgnInt b₁ * r₁.1.2 = sgnInt b₂ * r₂.1.2 := mul_right_cancel₀ hg0 (by linarith)
      have hb_eq : b₁ = b₂ := by
        cases b₁ <;> cases b₂ <;> simp [sgnInt] at hc hd ⊢
        · rcases r₁.2.2.2 with h1 | ⟨h1, h2⟩ <;> rcases r₂.2.2.2 with k1 | ⟨k1, k2⟩ <;> omega
        · rcases r₁.2.2.2 with h1 | ⟨h1, h2⟩ <;> rcases r₂.2.2.2 with k1 | ⟨k1, k2⟩ <;> omega
      subst hb_eq
      have hsgn : sgnInt b₁ ≠ 0 := by cases b₁ <;> decide
      exact Prod.ext rfl (Prod.ext rfl (Subtype.ext (Prod.ext (mul_left_cancel₀ hsgn hc) (mul_left_cancel₀ hsgn hd))))
    · rintro ⟨⟨c, d⟩, hp⟩
      let g : ℕ := Int.gcd c d
      have hg_pos : 0 < g := Int.gcd_pos_iff.mpr (by
        by_contra h; push Not at h; exact hp (Prod.ext h.1 h.2))
      let c₀ : ℤ := c / (g : ℤ)
      let d₀ : ℤ := d / (g : ℤ)
      have hd1 : (g : ℤ) ∣ c := Int.gcd_dvd_left c d
      have hd2 : (g : ℤ) ∣ d := Int.gcd_dvd_right c d
      have hcop : IsCoprime c₀ d₀ := by
        have hm := Int.gcd_mul_left (g : ℤ) c₀ d₀
        rw [Int.mul_ediv_cancel' hd1, Int.mul_ediv_cancel' hd2] at hm
        have hnat : g = g * Int.gcd c₀ d₀ := by simpa [g, Int.natAbs_natCast] using hm
        exact Int.isCoprime_iff_gcd_eq_one.mpr (Nat.eq_of_mul_eq_mul_left hg_pos (by linarith)).symm
      by_cases hpos : 0 < c₀ ∨ (c₀ = 0 ∧ 0 < d₀)
      · refine ⟨(true, ⟨g, hg_pos⟩, ⟨(c₀, d₀), one_dvd _, hcop, ?_⟩), ?_⟩
        · rcases hpos with h1 | ⟨h1, h2⟩
          · exact Or.inl h1
          · right; refine ⟨h1, ?_⟩
            rw [h1] at hcop; rcases Int.isUnit_iff.mp (isCoprime_zero_left.mp hcop) with hd | hd <;> omega
        · apply Subtype.ext; simp only [nzIntPairInv, sgnInt, ↓reduceIte, one_mul]
          exact Prod.ext (Int.mul_ediv_cancel' hd1) (Int.mul_ediv_cancel' hd2)
      · push Not at hpos
        refine ⟨(false, ⟨g, hg_pos⟩, ⟨(-c₀, -d₀), one_dvd _, hcop.neg_left.neg_right, ?_⟩), ?_⟩
        · rcases lt_or_eq_of_le hpos.1 with hneg | hc0
          · exact Or.inl (by omega)
          · right; refine ⟨by omega, ?_⟩
            rw [hc0] at hcop; rcases Int.isUnit_iff.mp (isCoprime_zero_left.mp hcop) with hd | hd
            · exfalso; have := hpos.2 hc0; omega
            · omega
        · apply Subtype.ext; simp only [nzIntPairInv, sgnInt, Bool.false_eq_true, ↓reduceIte,
            neg_mul, one_mul, mul_neg, neg_neg]
          exact Prod.ext (Int.mul_ediv_cancel' hd1) (Int.mul_ediv_cancel' hd2)

/-- Exact scaling of `epsteinQuad` under `nzIntPairEquiv`: `Q_z(±g(c₀, d₀)) = g² / Im(γ_r z)`. -/
lemma epsteinQuad_nzIntPairEquiv (z : ℍ) (x : Bool × ℕ+ × PoincareBottomRow 1) :
    epsteinQuad z (nzIntPairEquiv x).1.1 (nzIntPairEquiv x).1.2 =
      ((x.2.1.1 : ℝ) ^ 2) * ((poincareRep x.2.2 • z : ℍ).im)⁻¹ := by
  rcases x with ⟨b, g, r⟩
  rw [im_poincareRep_smul_eq, inv_inv]
  change epsteinQuad z (sgnInt b * (g.1 : ℤ) * r.1.1) (sgnInt b * (g.1 : ℤ) * r.1.2) = _
  rw [epsteinQuad_eq, epsteinQuad_eq]
  have hsgn2 : (sgnInt b : ℝ) ^ 2 = 1 := by cases b <;> simp [sgnInt]
  push_cast
  calc (((sgnInt b : ℝ) * (g.1 : ℝ) * (r.1.1 : ℝ) * z.re + (sgnInt b : ℝ) * (g.1 : ℝ) * (r.1.2 : ℝ)) ^ 2 +
          ((sgnInt b : ℝ) * (g.1 : ℝ) * (r.1.1 : ℝ)) ^ 2 * z.im ^ 2) / z.im
      = ((sgnInt b : ℝ) ^ 2 * (g.1 : ℝ) ^ 2 *
          (((r.1.1 : ℝ) * z.re + (r.1.2 : ℝ)) ^ 2 + (r.1.1 : ℝ) ^ 2 * z.im ^ 2)) / z.im := by ring
    _ = (g.1 : ℝ) ^ 2 * (((r.1.1 : ℝ) * z.re + (r.1.2 : ℝ)) ^ 2 + (r.1.1 : ℝ) ^ 2 * z.im ^ 2) / z.im := by
        rw [hsgn2, one_mul]
    _ = _ := mul_div_assoc _ _ _

/-! ## 4. Concrete Non-Vacuity Witness (`non-vacuity witness check`) -/

/-- Witness: 2D Epstein theta functional equation at `z = i, t = 2`, real positivity `1 ≤ Re E₁(i, 2)`,
and exact hyperbolic-volume residue `eisensteinResidue 1 = 3 / π`. -/
example :
    epsteinTheta ⟨Complex.I, by simp⟩ 2 = (2 : ℝ)⁻¹ * epsteinTheta ⟨Complex.I, by simp⟩ (2 : ℝ)⁻¹
      ∧ (1 : ℝ) ≤ (eisensteinSeries 1 ⟨Complex.I, by simp⟩ 2).re
      ∧ eisensteinResidue 1 = 3 / π := by
  refine ⟨epsteinTheta_functional_equation ⟨Complex.I, by simp⟩ two_pos, ?_, ?_⟩
  · have h := eisensteinSeries_real_ge 1 ⟨Complex.I, by simp⟩ (σ := 2) (by norm_num)
    have him : (⟨Complex.I, by simp⟩ : ℍ).im = 1 := rfl
    rw [him, Real.one_rpow] at h
    exact h
  · rw [eisensteinResidue_eq 1, gamma0_one_index]; simp

end Foundations.LibGL2
