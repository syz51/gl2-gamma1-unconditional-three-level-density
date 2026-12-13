/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-GL2` :
Proves:
1. `gl2LShifted`: entire-on-half-plane (`Re z > -7/2`) version of `gl2LFunction` agreeing with
   `gl2LFunction` whenever `z.im ≠ 0` or `0 < z.re`.
2. `norm_complexGamma_ge_exp_neg_pi`: Euler-reflection exponential lower bound
   `c * exp(-π |w.im|) ≤ ‖Complex.Gamma w‖` for all `0 ≤ w.re, 1 ≤ |w.im|`.
3. `norm_gl2LFunction_le_of_re_ge_four` and `norm_gl2LFunction_ge_half_of_re_eq_five`.
4. `norm_gl2LShifted_poly_bound`: unconditional degree-7 vertical-strip polynomial bound
   `‖gl2LShifted q hk f z‖ ≤ C * (|z.im| + 2)^7` on `-3 ≤ Re z ≤ 13` via `PhragmenLindelof.vertical_strip`.
5. `norm_logDeriv_gl2GammaFactor_le`: `‖logDeriv (gl2GammaFactor q k) s‖ ≤ C * log(|s.im| + 3)` on
   `-1 ≤ Re s ≤ 2, 1 ≤ |s.im|` via `Zeta23.StirlingVert.digamma_stirling`.
-/
import Foundations.LibGL2.GL2LogDeriv
import Foundations.LibGL2.LFunctionContour
import FormalMath.Zeta23.GammaFacts.StirlingVert
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.NumberTheory.ZetaValues

set_option autoImplicit false

namespace Foundations.LibGL2

open Complex MeasureTheory Filter Set Finset CongruenceSubgroup
open FormalMath.ModularForms
open scoped Real BigOperators Topology

/-! ## 1. Entire-on-Strip Shifted `L`-Function & Euler-Reflection Gamma Lower Bound -/

/-- Positive-real ratio power identity `((a / b : ℝ) : ℂ) ^ u = (a : ℂ) ^ u * (b : ℂ) ^ (-u)`. -/
lemma ofReal_div_cpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u : ℂ) :
    (((a / b : ℝ) : ℂ) ^ u) = (a : ℂ) ^ u * (b : ℂ) ^ (-u) := by
  have hab : (0 : ℝ) < a / b := div_pos ha hb
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hab.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne'),
    ← Complex.exp_add, ← Complex.ofReal_log hab.le, ← Complex.ofReal_log ha.le,
    ← Complex.ofReal_log hb.le, Real.log_div ha.ne' hb.ne']
  congr 1; push_cast; ring

lemma gl2GammaFactor_eq_ratio_mul_gamma (q : ℕ) [NeZero q] (k : ℤ) (z : ℂ) :
    gl2GammaFactor q k z =
      (((Real.sqrt q / (2 * π) : ℝ) : ℂ) ^ (z + ((k : ℂ) - 1) / 2)) *
        Complex.Gamma (z + ((k : ℂ) - 1) / 2) := by
  have hsq : (0 : ℝ) < Real.sqrt q :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q)))
  unfold gl2GammaFactor
  rw [ofReal_div_cpow hsq (by positivity : (0 : ℝ) < 2 * π), Complex.ofReal_mul, Complex.ofReal_ofNat]

lemma gl2GammaFactor_ne_zero_of_im_ne {q : ℕ} [NeZero q] {k : ℤ} {z : ℂ} (hz : z.im ≠ 0) :
    gl2GammaFactor q k z ≠ 0 := by
  rw [gl2GammaFactor_eq_ratio_mul_gamma]
  have hbase : (0 : ℝ) < Real.sqrt q / (2 * π) :=
    div_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q)))) (by positivity)
  refine mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hbase.ne')))
    (Complex.Gamma_ne_zero fun m hm => hz (by have := congrArg Complex.im hm; simpa using this))

lemma differentiableAt_gl2GammaFactor_of_im_ne {q : ℕ} [NeZero q] {k : ℤ} {z : ℂ} (hz : z.im ≠ 0) :
    DifferentiableAt ℂ (gl2GammaFactor q k) z := by
  have hbase : (0 : ℝ) < Real.sqrt q / (2 * π) :=
    div_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q)))) (by positivity)
  have hu : DifferentiableAt ℂ (fun w : ℂ => w + ((k : ℂ) - 1) / 2) z := by fun_prop
  have hu_ne : ∀ m : ℕ, z + ((k : ℂ) - 1) / 2 ≠ -(m : ℂ) := fun m hm =>
    hz (by have := congrArg Complex.im hm; simpa using this)
  have hfn : gl2GammaFactor q k = fun w =>
      (((Real.sqrt q / (2 * π) : ℝ) : ℂ) ^ (w + ((k : ℂ) - 1) / 2)) *
        Complex.Gamma (w + ((k : ℂ) - 1) / 2) := funext (gl2GammaFactor_eq_ratio_mul_gamma q k)
  rw [hfn]
  exact (hu.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hbase.ne'))).mul
    ((Complex.differentiableAt_Gamma _ hu_ne).comp z hu)

/-- Shifted quotient matching `gl2LFunction q hk f z` whenever `z.im ≠ 0` or `0 < z.re`,
while remaining holomorphic on the ENTIRE half-plane `-7/2 < z.re` (since `Re(z + (k-1)/2 + 3) > 0`). -/
noncomputable def gl2LShifted (q : ℕ) [NeZero q] {k : ℤ} (hk : 0 < k)
    (f : CuspForm (Gamma0 q) k) (z : ℂ) : ℂ :=
  let u : ℂ := z + ((k : ℂ) - 1) / 2
  completedLStd q hk f z *
    ((((2 * π / Real.sqrt q : ℝ) : ℂ) ^ u) * (u * (u + 1) * (u + 2))) /
    Complex.Gamma (u + 3)

lemma gl2LShifted_eq_gl2LFunction {q : ℕ} [NeZero q] {k : ℤ} (hk : 2 ≤ k)
    (f : CuspForm (Gamma0 q) k) {z : ℂ} (hz : z.im ≠ 0 ∨ (0 : ℝ) < z.re) :
    gl2LShifted q (by omega) f z = gl2LFunction q (by omega) f z := by
  set u : ℂ := z + ((k : ℂ) - 1) / 2
  have hu_ne : ∀ m : ℕ, u ≠ -(m : ℂ) := by
    intro m hm
    rcases hz with him | hre
    · have := congrArg Complex.im hm; simp [u] at this; exact him this
    · have := congrArg Complex.re hm; simp [u] at this
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith [Nat.cast_nonneg (α := ℝ) m]
  have hu0 : u ≠ 0 := by simpa using hu_ne 0
  have hu1 : u + 1 ≠ 0 := fun h => hu_ne 1 (by linear_combination h)
  have hu2 : u + 2 ≠ 0 := fun h => hu_ne 2 (by linear_combination h)
  have hgam3 : Complex.Gamma (u + 3) = (u + 2) * (u + 1) * u * Complex.Gamma u := by
    rw [show u + 3 = (u + 2) + 1 by ring, Complex.Gamma_add_one _ hu2,
      show u + 2 = (u + 1) + 1 by ring, Complex.Gamma_add_one _ hu1,
      Complex.Gamma_add_one _ hu0]
    ring
  have hgam_ne : Complex.Gamma u ≠ 0 := Complex.Gamma_ne_zero hu_ne
  have hsq : (0 : ℝ) < Real.sqrt q :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q)))
  have hbase_pos : (0 : ℝ) < Real.sqrt q / (2 * π) := div_pos hsq (by positivity)
  have hpow_inv : (((2 * π / Real.sqrt q : ℝ) : ℂ) ^ u) =
      ((((Real.sqrt q / (2 * π) : ℝ) : ℂ) ^ u))⁻¹ := by
    rw [show (2 * π / Real.sqrt q : ℝ) = (Real.sqrt q / (2 * π))⁻¹ by field_simp,
      Complex.ofReal_inv, Complex.inv_cpow_eq_ite]
    have harg : (((Real.sqrt q / (2 * π) : ℝ) : ℂ)).arg ≠ π := by
      rw [Complex.arg_ofReal_of_nonneg hbase_pos.le]; exact Real.pi_ne_zero.symm
    simp only [harg, ↓reduceIte]
  have hpow_ne : (((Real.sqrt q / (2 * π) : ℝ) : ℂ) ^ u) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hbase_pos.ne'))
  unfold gl2LShifted gl2LFunction; dsimp only
  rw [gl2GammaFactor_eq_ratio_mul_gamma, show z + ((k : ℂ) - 1) / 2 = u from rfl, hgam3, hpow_inv]
  set P : ℂ := (((Real.sqrt q / (2 * π) : ℝ) : ℂ) ^ u)
  set G : ℂ := Complex.Gamma u
  set L : ℂ := completedLStd q (by omega) f z
  field_simp [hu0, hu1, hu2, hgam_ne, hpow_ne]

lemma differentiableOn_gl2LShifted {q : ℕ} [NeZero q] {k : ℤ} (hk : 2 ≤ k)
    (f : CuspForm (Gamma0 q) k) :
    DifferentiableOn ℂ (gl2LShifted q (by omega) f) {z : ℂ | (-7 / 2 : ℝ) < z.re} := by
  intro z hz
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hz' : (-7 / 2 : ℝ) < z.re := hz
  have hgam_ne_nat : ∀ m : ℕ, z + ((k : ℂ) - 1) / 2 + 3 ≠ -(m : ℂ) := fun m hm => by
    have := congrArg Complex.re hm; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hbase_ne : (((2 * π / Real.sqrt q : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_pos (by positivity)
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))))).ne'
  have hu_diff : DifferentiableAt ℂ (fun w : ℂ => w + ((k : ℂ) - 1) / 2) z := by fun_prop
  have hpoly_diff : DifferentiableAt ℂ
      (fun w : ℂ => (w + ((k : ℂ) - 1) / 2) * (w + ((k : ℂ) - 1) / 2 + 1) * (w + ((k : ℂ) - 1) / 2 + 2)) z := by
    fun_prop
  exact (((differentiable_completedLStd q (by omega) f).differentiableAt.mul
    ((hu_diff.const_cpow (Or.inl hbase_ne)).mul hpoly_diff)).div
    ((Complex.differentiableAt_Gamma _ hgam_ne_nat).comp z (hu_diff.add (differentiableAt_const 3)))
    (Complex.Gamma_ne_zero hgam_ne_nat)).differentiableWithinAt

private lemma gamma_shift_nat (w : ℂ) (r : ℕ) (hw : ∀ j : ℕ, j < r → w + (j : ℂ) ≠ 0) :
    Complex.Gamma (w + (r : ℂ)) = (∏ j ∈ Finset.range r, (w + (j : ℂ))) * Complex.Gamma w := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ (hw r (Nat.lt_succ_self r)),
      ih (fun j hj => hw j (Nat.lt_succ_of_lt hj)), Finset.prod_range_succ]
    ring

private lemma norm_sin_le_exp_abs_im (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin]
  have hre1 : (-(z * Complex.I)).re = z.im := by simp [Complex.mul_re]
  have hre2 : (z * Complex.I).re = -z.im := by simp [Complex.mul_re]
  have h2 : ‖Complex.exp (-(z * Complex.I)) - Complex.exp (z * Complex.I)‖ ≤
      Real.exp z.im + Real.exp (-z.im) := by
    calc ‖Complex.exp (-(z * Complex.I)) - Complex.exp (z * Complex.I)‖
        ≤ ‖Complex.exp (-(z * Complex.I))‖ + ‖Complex.exp (z * Complex.I)‖ := norm_sub_le _ _
      _ = Real.exp z.im + Real.exp (-z.im) := by rw [Complex.norm_exp, Complex.norm_exp, hre1, hre2]
  have h1 : ‖(Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) * Complex.I / 2‖ =
      ‖Complex.exp (-(z * Complex.I)) - Complex.exp (z * Complex.I)‖ / 2 := by
    rw [neg_mul, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
  have he1 : Real.exp z.im ≤ Real.exp |z.im| := Real.exp_le_exp.mpr (le_abs_self z.im)
  have he2 : Real.exp (-z.im) ≤ Real.exp |z.im| := Real.exp_le_exp.mpr (neg_le_abs z.im)
  linarith

/-- **Euler-Reflection Exponential Lower Bound on `‖Γ(w)‖`:**
There exists `c > 0` such that `c * exp(-π |w.im|) ≤ ‖Complex.Gamma w‖` for ALL `w : ℂ` with
`0 ≤ w.re` and `1 ≤ |w.im|`. -/
lemma norm_complexGamma_ge_exp_neg_pi :
    ∃ c : ℝ, 0 < c ∧ ∀ w : ℂ, 0 ≤ w.re → 1 ≤ |w.im| →
      c * Real.exp (-π * |w.im|) ≤ ‖Complex.Gamma w‖ := by
  have hcont : ContinuousOn Real.Gamma (Set.Icc (1 / 2 : ℝ) (3 / 2)) := fun x hx =>
    (Real.differentiableAt_Gamma fun m hm => by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith [hx.1]).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  set M₀ : ℝ := max M 1
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨π / M₀, div_pos Real.pi_pos hM₀_pos, fun w hre him => ?_⟩
  let m : ℕ := ⌊w.re⌋₊
  let r : ℕ := if w.re - (m : ℝ) ≤ 1 / 2 then m else m + 1
  let w' : ℂ := w - (r : ℂ)
  have hm_le : (m : ℝ) ≤ w.re := Nat.floor_le hre
  have hm_lt : w.re < (m : ℝ) + 1 := Nat.lt_floor_add_one w.re
  have hw'_im : w'.im = w.im := by simp [w']
  have hw'_re : (-1 / 2 : ℝ) ≤ w'.re ∧ w'.re ≤ 1 / 2 := by
    simp only [w', Complex.sub_re, Complex.natCast_re, r]
    split_ifs with h
    · constructor <;> linarith
    · push_cast; constructor <;> linarith
  have h1w'_re : (1 / 2 : ℝ) ≤ (1 - w').re ∧ (1 - w').re ≤ 3 / 2 := by
    simp only [Complex.sub_re, Complex.one_re]; constructor <;> linarith [hw'_re.1, hw'_re.2]
  have hw'_add_ne : ∀ j : ℕ, w' + (j : ℂ) ≠ 0 := fun j h0 => by
    have := congrArg Complex.im h0; simp [hw'_im] at this; rw [this, abs_zero] at him; linarith
  have hshift := gamma_shift_nat w' r (fun j _ => hw'_add_ne j)
  rw [show w' + (r : ℂ) = w by simp [w']] at hshift
  have hprod_ge1 : (1 : ℝ) ≤ ‖∏ j ∈ Finset.range r, (w' + (j : ℂ))‖ := by
    rw [norm_prod]
    calc (1 : ℝ) = ∏ _j ∈ Finset.range r, (1 : ℝ) := by simp
      _ ≤ ∏ j ∈ Finset.range r, ‖w' + (j : ℂ)‖ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
          (fun j _ => le_trans him (by simpa [hw'_im] using Complex.abs_im_le_norm (w' + (j : ℂ))))
  have hrefl := Complex.Gamma_mul_Gamma_one_sub w'
  have hsin_le : ‖Complex.sin ((π : ℂ) * w')‖ ≤ Real.exp (π * |w.im|) := by
    have h1 := norm_sin_le_exp_abs_im ((π : ℂ) * w')
    have him2 : (((π : ℂ) * w').im) = π * w.im := by simp [hw'_im]
    rw [him2, abs_mul, abs_of_pos Real.pi_pos] at h1
    exact h1
  have hsin_pos : 0 < ‖Complex.sin ((π : ℂ) * w')‖ := by
    rw [norm_pos_iff]
    intro h0
    have hpi0 : (π : ℂ) / Complex.sin ((π : ℂ) * w') = 0 := by rw [h0, div_zero]
    rw [← hrefl] at hpi0
    rcases mul_eq_zero.mp hpi0 with hg1 | hg2
    · exact Complex.Gamma_ne_zero (fun n hn => by
        have := congrArg Complex.im hn; simp [hw'_im] at this; rw [this, abs_zero] at him; linarith) hg1
    · exact Complex.Gamma_ne_zero (fun n hn => by
        have := congrArg Complex.re hn; simp at this; linarith [h1w'_re.1, Nat.cast_nonneg (α := ℝ) n]) hg2
  have hG1_le : ‖Complex.Gamma (1 - w')‖ ≤ M₀ := by
    have hle := norm_complexGamma_le_realGamma (show (0 : ℝ) < (1 - w').re by linarith [h1w'_re.1])
    have hb := hM (1 - w').re h1w'_re
    rw [Real.norm_eq_abs, abs_of_pos (Real.Gamma_pos_of_pos (by linarith [h1w'_re.1]))] at hb
    exact hle.trans (hb.trans (le_max_left _ _))
  have hGw'_ge : (π / M₀) * Real.exp (-π * |w.im|) ≤ ‖Complex.Gamma w'‖ := by
    have hnorm_refl : ‖Complex.Gamma w'‖ * ‖Complex.Gamma (1 - w')‖ = π / ‖Complex.sin ((π : ℂ) * w')‖ := by
      rw [← norm_mul, hrefl, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have h1 : π / Real.exp (π * |w.im|) ≤ ‖Complex.Gamma w'‖ * M₀ := by
      calc π / Real.exp (π * |w.im|)
          ≤ π / ‖Complex.sin ((π : ℂ) * w')‖ :=
            div_le_div_of_nonneg_left Real.pi_pos.le hsin_pos hsin_le
        _ = ‖Complex.Gamma w'‖ * ‖Complex.Gamma (1 - w')‖ := hnorm_refl.symm
        _ ≤ ‖Complex.Gamma w'‖ * M₀ := mul_le_mul_of_nonneg_left hG1_le (norm_nonneg _)
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_div, mul_comm M₀, ← div_div]
    exact (div_le_iff₀ hM₀_pos).mpr h1
  rw [hshift, norm_mul]
  calc (π / M₀) * Real.exp (-π * |w.im|)
      = 1 * ((π / M₀) * Real.exp (-π * |w.im|)) := (one_mul _).symm
    _ ≤ ‖∏ j ∈ Finset.range r, (w' + (j : ℂ))‖ * ‖Complex.Gamma w'‖ :=
        mul_le_mul hprod_ge1 hGw'_ge (by positivity) (norm_nonneg _)

/-! ## 2. Dirichlet-Series Bounds on `Re s ≥ 4` and Phragmén–Lindelöf Strip Bound -/

lemma norm_gl2LFunction_le_of_re_ge_four
    (hRP : RamanujanPeterssonDeligneInput) {q : ℕ} [NeZero q] (hsqf : Squarefree q)
    {k : ℤ} (hk : 2 ≤ k) {f : CuspForm (Gamma0 q) k} (hf : IsNormalizedNewform q k f)
    {s : ℂ} (hs : (4 : ℝ) ≤ s.re) :
    ‖gl2LFunction q (by omega) f s‖ ≤ 4 := by
  have hs32 : (3 / 2 : ℝ) < s.re := by linarith
  rw [gl2LFunction_eq_LSeries (by omega) f hs32, LSeries]
  have hsum2 : Summable (fun n : ℕ => 2 * ((1 : ℝ) / (n : ℝ) ^ 2)) :=
    hasSum_zeta_two.summable.mul_left 2
  have hdom : ∀ n : ℕ, ‖LSeries.term (normHeckeCoeff f) s n‖ ≤ 2 * ((1 : ℝ) / (n : ℝ) ^ 2) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    have hτ := (norm_normHeckeCoeff_le_divisors hRP hsqf hk hf n).trans (card_divisors_le_two_sqrt n)
    have hpow_ge : (n : ℝ) ^ (5 / 2 : ℝ) ≤ (n : ℝ) ^ s.re :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    calc ‖normHeckeCoeff f n‖ / (n : ℝ) ^ s.re
        ≤ (2 * Real.sqrt (n : ℝ)) / (n : ℝ) ^ (5 / 2 : ℝ) :=
          div_le_div₀ (by positivity) hτ (Real.rpow_pos_of_pos hnpos _) hpow_ge
      _ = 2 * ((1 : ℝ) / (n : ℝ) ^ 2) := by
          rw [Real.sqrt_eq_rpow, mul_div_assoc, ← Real.rpow_sub hnpos,
            show (1 / 2 : ℝ) - 5 / 2 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hnpos.le,
            Real.rpow_natCast, one_div]
  have hls := (lSeriesSummable_of_le_divisors (norm_normHeckeCoeff_le_divisors hRP hsqf hk hf) hs32).norm
  have hle := (norm_tsum_le_tsum_norm hls).trans (Summable.tsum_le_tsum hdom hls hsum2)
  rw [tsum_mul_left, hasSum_zeta_two.tsum_eq] at hle
  have hpi : π < 3.15 := Real.pi_lt_d2
  have hpi0 : 0 < π := Real.pi_pos
  nlinarith

lemma norm_gl2LFunction_ge_half_of_re_eq_five
    (hRP : RamanujanPeterssonDeligneInput) {q : ℕ} [NeZero q] (hsqf : Squarefree q)
    {k : ℤ} (hk : 2 ≤ k) {f : CuspForm (Gamma0 q) k} (hf : IsNormalizedNewform q k f)
    {s : ℂ} (hs : s.re = 5) :
    (1 / 2 : ℝ) ≤ ‖gl2LFunction q (by omega) f s‖ := by
  have hs32 : (3 / 2 : ℝ) < s.re := by linarith
  rw [gl2LFunction_eq_LSeries (by omega) f hs32, LSeries]
  have hls : LSeriesSummable (normHeckeCoeff f) s :=
    lSeriesSummable_of_le_divisors (norm_normHeckeCoeff_le_divisors hRP hsqf hk hf) hs32
  have hsplit : ∑' n : ℕ, LSeries.term (normHeckeCoeff f) s n =
      1 + ∑' n : ℕ, LSeries.term (normHeckeCoeff f) s (n + 2) := by
    rw [hls.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hls).tsum_eq_zero_add]
    simp [LSeries.term, normHeckeCoeff_one hf, Nat.add_assoc]
  have hsum4_shift : Summable (fun n : ℕ => 2 * ((1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 4)) :=
    ((summable_nat_add_iff 2).mpr hasSum_zeta_four.summable).mul_left 2
  have hdom : ∀ n : ℕ,
      ‖LSeries.term (normHeckeCoeff f) s (n + 2)‖ ≤ 2 * ((1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 4) := by
    intro n
    have hn : n + 2 ≠ 0 := by omega
    have hnpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 2 by omega)
    rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast_cpow_of_pos (by omega), hs]
    have hτ := (norm_normHeckeCoeff_le_divisors hRP hsqf hk hf (n + 2)).trans (card_divisors_le_two_sqrt (n + 2))
    have hpow_ge : ((n + 2 : ℕ) : ℝ) ^ (9 / 2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ (5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    calc ‖normHeckeCoeff f (n + 2)‖ / ((n + 2 : ℕ) : ℝ) ^ (5 : ℝ)
        ≤ (2 * Real.sqrt ((n + 2 : ℕ) : ℝ)) / ((n + 2 : ℕ) : ℝ) ^ (9 / 2 : ℝ) :=
          div_le_div₀ (by positivity) hτ (Real.rpow_pos_of_pos hnpos _) hpow_ge
      _ = 2 * ((1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 4) := by
          rw [Real.sqrt_eq_rpow, mul_div_assoc, ← Real.rpow_sub hnpos,
            show (1 / 2 : ℝ) - 9 / 2 = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hnpos.le,
            Real.rpow_natCast, one_div]
  have hls2 : Summable (fun n : ℕ => ‖LSeries.term (normHeckeCoeff f) s (n + 2)‖) :=
    (summable_nat_add_iff 2).mpr hls.norm
  have htail_le : ‖∑' n : ℕ, LSeries.term (normHeckeCoeff f) s (n + 2)‖ ≤ 2 * (π ^ 4 / 90 - 1) := by
    have h1 := (norm_tsum_le_tsum_norm hls2).trans (Summable.tsum_le_tsum hdom hls2 hsum4_shift)
    have hz4 : ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 4 = π ^ 4 / 90 - 1 := by
      have h0 := hasSum_zeta_four.summable.tsum_eq_zero_add
      have h1' := ((summable_nat_add_iff 1).mpr hasSum_zeta_four.summable).tsum_eq_zero_add
      rw [hasSum_zeta_four.tsum_eq] at h0
      simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        div_zero, zero_add, Nat.cast_one, one_pow, div_one, Nat.add_assoc] at h0 h1'
      linarith
    rw [tsum_mul_left, hz4] at h1
    exact h1
  have hpi : π < 3.15 := Real.pi_lt_d2
  have hpi0 : 0 < π := Real.pi_pos
  have hpi2 : π ^ 2 < 10 := by nlinarith
  have hpi4 : π ^ 4 < 100 := by nlinarith
  have hsmall : 2 * (π ^ 4 / 90 - 1) < 1 / 2 := by linarith
  rw [hsplit]
  have hrev := norm_sub_norm_le (1 : ℂ) (-(∑' n : ℕ, LSeries.term (normHeckeCoeff f) s (n + 2)))
  simp only [sub_neg_eq_add, norm_one, norm_neg] at hrev
  linarith

/-- **Polynomial Vertical-Strip Growth of `gl2LShifted` (`-3 ≤ Re z ≤ 13`):**
Proved unconditionally via `PhragmenLindelof.vertical_strip`, `completedLStd_functional_equation_eigen`,
4+3 applications of `Complex.Gamma_add_one` + `Complex.Gamma_conj`, and Euler's reflection bound. -/
theorem norm_gl2LShifted_poly_bound
    (hRP : RamanujanPeterssonDeligneInput) {q : ℕ} [NeZero q] (hsqf : Squarefree q)
    {k : ℤ} (hk : 2 ≤ k) {f : CuspForm (Gamma0 q) k} (hf : IsNormalizedNewform q k f)
    {w_f : ℂ} (hw_eig : frickeOp q k f = w_f • f) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, -3 ≤ z.re → z.re ≤ 13 →
      ‖gl2LShifted q (by omega) f z‖ ≤ C * (|z.im| + 2) ^ 7 := by
  have hk0 : 0 < k := by omega
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsq : (0 : ℝ) < Real.sqrt q :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q)))
  have hbase_pos : (0 : ℝ) < 2 * π / Real.sqrt q := div_pos (by positivity) hsq
  set g : ℂ → ℂ := fun z => gl2LShifted q hk0 f z / (z + 10) ^ 7
  have hg_diff : DiffContOnCl ℂ g (Complex.re ⁻¹' Set.Ioo (-3 : ℝ) 13) := by
    have hopen : DifferentiableOn ℂ g {z : ℂ | (-7 / 2 : ℝ) < z.re} := by
      refine (differentiableOn_gl2LShifted hk f).div (by fun_prop) fun z hz h0 => ?_
      have h1 : z + 10 = 0 := eq_zero_of_pow_eq_zero h0
      have hre := congrArg Complex.re h1
      simp only [Complex.add_re, Complex.re_ofNat, Complex.zero_re] at hre
      change (-7 / 2 : ℝ) < z.re at hz; linarith
    refine ⟨hopen.mono fun z hz => by change (-7 / 2 : ℝ) < z.re; linarith [hz.1], ?_⟩
    have hcl : closure (Complex.re ⁻¹' Set.Ioo (-3 : ℝ) 13) ⊆ {z : ℂ | (-7 / 2 : ℝ) < z.re} :=
      (closure_minimal (preimage_mono Set.Ioo_subset_Icc_self)
        (isClosed_Icc.preimage Complex.continuous_re)).trans fun z hz => by
        change (-7 / 2 : ℝ) < z.re; linarith [hz.1]
    exact hopen.continuousOn.mono hcl
  have hright : ∀ z : ℂ, z.re = 13 → ‖g z‖ ≤ 4 := by
    intro z hz
    rw [show g z = gl2LShifted q hk0 f z / (z + 10) ^ 7 from rfl,
      gl2LShifted_eq_gl2LFunction hk f (Or.inr (by linarith)), norm_div, norm_pow]
    have hL := norm_gl2LFunction_le_of_re_ge_four hRP hsqf hk hf (s := z) (by linarith)
    have hden7 : (1 : ℝ) ≤ ‖z + 10‖ ^ 7 := one_le_pow₀ (by
      calc (1 : ℝ) ≤ (z + 10).re := by simp [hz]; norm_num
        _ ≤ ‖z + 10‖ := Complex.re_le_norm _)
    exact (div_le_self (norm_nonneg _) hden7).trans hL
  set K₀ : ℝ := (k : ℝ) + 10
  have hK₀_pos : 0 < K₀ := by simp only [K₀]; linarith
  set C_left : ℝ := ‖w_f‖ * 4 * (2 * π / Real.sqrt q) ^ (-7 : ℝ) * K₀ ^ 7
  have hleft : ∀ z : ℂ, z.re = -3 → ‖g z‖ ≤ C_left := by
    intro z hz
    set u : ℂ := z + ((k : ℂ) - 1) / 2
    set v : ℂ := (1 - z) + ((k : ℂ) - 1) / 2
    have h1z_re : (1 - z).re = 4 := by simp [hz]; ring
    have hv_re : (0 : ℝ) < v.re := by simp [v, h1z_re]; linarith
    have hu3_re : (0 : ℝ) < (u + 3).re := by simp [u, hz]; linarith
    have hconj_v : starRingEnd ℂ v = u + 7 := by
      have hre_k : starRingEnd ℂ (((k : ℂ) - 1) / 2) = ((k : ℂ) - 1) / 2 := by
        rw [map_div₀, map_sub, map_intCast, map_one, map_ofNat]
      simp only [v, u, map_add, map_sub, map_one, hre_k]
      apply Complex.ext
      · simp [hz]; ring
      · simp
    have hgam_eq : ‖Complex.Gamma v‖ = ‖(u + 3) * (u + 4) * (u + 5) * (u + 6)‖ * ‖Complex.Gamma (u + 3)‖ := by
      rw [show ‖Complex.Gamma v‖ = ‖Complex.Gamma (u + 7)‖ by
        rw [← hconj_v, Complex.Gamma_conj, Complex.norm_conj]]
      have hu3_re' : (0 : ℝ) < u.re + 3 := by simpa using hu3_re
      have hne : ∀ j : ℕ, j < 4 → (u + 3) + (j : ℂ) ≠ 0 := fun j _ h0 => by
        have hre := congrArg Complex.re h0
        simp only [Complex.add_re, Complex.re_ofNat, Complex.natCast_re, Complex.zero_re] at hre
        linarith [hu3_re', Nat.cast_nonneg (α := ℝ) j]
      have hsh := gamma_shift_nat (u + 3) 4 hne
      rw [show (u + 3) + (4 : ℕ) = u + 7 by push_cast; ring] at hsh
      rw [hsh, norm_mul]
      congr 1
      rw [show ∏ j ∈ Finset.range 4, ((u + 3) + (j : ℂ)) = (u + 3) * (u + 4) * (u + 5) * (u + 6) by
        simp [Finset.prod_range_succ]; ring]
    have hFE := completedLStd_functional_equation_eigen q hk0 hw_eig z
    have hG1z_ne : gl2GammaFactor q k (1 - z) ≠ 0 := gl2GammaFactor_ne_zero (by linarith)
    have hcomp_1z : completedLStd q hk0 f (1 - z) = gl2GammaFactor q k (1 - z) * gl2LFunction q hk0 f (1 - z) := by
      unfold gl2LFunction; exact (mul_div_cancel₀ _ hG1z_ne).symm
    have hgam_u3_ne : Complex.Gamma (u + 3) ≠ 0 := Complex.Gamma_ne_zero fun n hn => by
      have hre := congrArg Complex.re hn
      simp only [Complex.neg_re, Complex.natCast_re] at hre
      linarith [hu3_re, Nat.cast_nonneg (α := ℝ) n]
    have hnorm_G1z : ‖gl2GammaFactor q k (1 - z)‖ =
        (Real.sqrt q / (2 * π)) ^ v.re * ‖Complex.Gamma v‖ := by
      rw [gl2GammaFactor_eq_ratio_mul_gamma, norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hsq (by positivity))]
    have hpow_comb : (Real.sqrt q / (2 * π)) ^ v.re * (2 * π / Real.sqrt q) ^ u.re =
        (2 * π / Real.sqrt q) ^ (-7 : ℝ) := by
      have hre_diff : u.re - v.re = -7 := by simp [u, v, hz]; ring
      rw [show Real.sqrt q / (2 * π) = (2 * π / Real.sqrt q)⁻¹ by field_simp,
        Real.inv_rpow hbase_pos.le, ← Real.rpow_neg hbase_pos.le, ← Real.rpow_add hbase_pos]
      congr 1; linarith
    have hnorm_sh : ‖gl2LShifted q hk0 f z‖ =
        ‖w_f‖ * ‖gl2LFunction q hk0 f (1 - z)‖ * (2 * π / Real.sqrt q) ^ (-7 : ℝ) *
          (‖(u + 3) * (u + 4) * (u + 5) * (u + 6)‖ * ‖u * (u + 1) * (u + 2)‖) := by
      change ‖completedLStd q hk0 f z *
          ((((2 * π / Real.sqrt q : ℝ) : ℂ) ^ u) * (u * (u + 1) * (u + 2))) /
          Complex.Gamma (u + 3)‖ = _
      rw [hFE, hcomp_1z, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
        norm_zpow, Complex.norm_I, one_zpow, one_mul, hnorm_G1z, hgam_eq,
        Complex.norm_cpow_eq_rpow_re_of_pos hbase_pos]
      have hgn : ‖Complex.Gamma (u + 3)‖ ≠ 0 := norm_ne_zero_iff.mpr hgam_u3_ne
      rw [← hpow_comb]; field_simp [hgn]
    have hfac : ∀ j : ℕ, j ≤ 6 → ‖u + (j : ℂ)‖ ≤ K₀ * ‖z + 10‖ := fun j hj => by
      have h1_le : (1 : ℝ) ≤ ‖z + 10‖ :=
        le_trans (by simp [hz]; norm_num : (1 : ℝ) ≤ (z + 10).re) (Complex.re_le_norm _)
      have him_le : |z.im| ≤ ‖z + 10‖ := by simpa using Complex.abs_im_le_norm (z + 10)
      have hj6 : (j : ℝ) ≤ 6 := by exact_mod_cast hj
      have hre_uj : |(u + (j : ℂ)).re| ≤ (k : ℝ) / 2 + 4 := by
        simp only [u, Complex.add_re, Complex.div_ofNat_re, Complex.sub_re, Complex.intCast_re,
          Complex.one_re, Complex.natCast_re, hz]
        rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j]
      have hmul_le : (k : ℝ) / 2 + 4 ≤ ((k : ℝ) / 2 + 4) * ‖z + 10‖ :=
        le_mul_of_one_le_right (by linarith) h1_le
      calc ‖u + (j : ℂ)‖
          ≤ |(u + (j : ℂ)).re| + |(u + (j : ℂ)).im| := Complex.norm_le_abs_re_add_abs_im _
        _ = |(u + (j : ℂ)).re| + |z.im| := by simp [u]
        _ ≤ ((k : ℝ) / 2 + 4) * ‖z + 10‖ + 1 * ‖z + 10‖ := by linarith
        _ ≤ K₀ * ‖z + 10‖ := by simp only [K₀]; nlinarith [norm_nonneg (z + 10)]
    have hprod7 : ‖(u + 3) * (u + 4) * (u + 5) * (u + 6)‖ * ‖u * (u + 1) * (u + 2)‖ ≤
        K₀ ^ 7 * ‖z + 10‖ ^ 7 := by
      have h0 : ‖u‖ ≤ K₀ * ‖z + 10‖ := by simpa using hfac 0 (by omega)
      have h1 : ‖u + 1‖ ≤ K₀ * ‖z + 10‖ := by simpa using hfac 1 (by omega)
      have h2 : ‖u + 2‖ ≤ K₀ * ‖z + 10‖ := by simpa using hfac 2 (by omega)
      have h3 : ‖u + 3‖ ≤ K₀ * ‖z + 10‖ := by simpa using hfac 3 (by omega)
      have h4 : ‖u + 4‖ ≤ K₀ * ‖z + 10‖ := by simpa using hfac 4 (by omega)
      have h5 : ‖u + 5‖ ≤ K₀ * ‖z + 10‖ := by simpa using hfac 5 (by omega)
      have h6 : ‖u + 6‖ ≤ K₀ * ‖z + 10‖ := by simpa using hfac 6 (by omega)
      simp only [norm_mul]
      calc ‖u + 3‖ * ‖u + 4‖ * ‖u + 5‖ * ‖u + 6‖ * (‖u‖ * ‖u + 1‖ * ‖u + 2‖)
          ≤ (K₀ * ‖z + 10‖) * (K₀ * ‖z + 10‖) * (K₀ * ‖z + 10‖) * (K₀ * ‖z + 10‖) *
              ((K₀ * ‖z + 10‖) * (K₀ * ‖z + 10‖) * (K₀ * ‖z + 10‖)) := by gcongr
        _ = K₀ ^ 7 * ‖z + 10‖ ^ 7 := by ring
    have hL1z : ‖gl2LFunction q hk0 f (1 - z)‖ ≤ 4 :=
      norm_gl2LFunction_le_of_re_ge_four hRP hsqf hk hf (by linarith)
    have hz10_pos : 0 < ‖z + 10‖ ^ 7 := by
      have : (7 : ℝ) ≤ ‖z + 10‖ := le_trans (by simp [hz]; norm_num : (7 : ℝ) ≤ (z + 10).re) (Complex.re_le_norm _)
      positivity
    rw [show g z = gl2LShifted q hk0 f z / (z + 10) ^ 7 from rfl, norm_div, norm_pow, hnorm_sh,
      div_le_iff₀ hz10_pos]
    calc ‖w_f‖ * ‖gl2LFunction q hk0 f (1 - z)‖ * (2 * π / Real.sqrt q) ^ (-7 : ℝ) *
          (‖(u + 3) * (u + 4) * (u + 5) * (u + 6)‖ * ‖u * (u + 1) * (u + 2)‖)
        ≤ ‖w_f‖ * 4 * (2 * π / Real.sqrt q) ^ (-7 : ℝ) * (K₀ ^ 7 * ‖z + 10‖ ^ 7) := by gcongr
      _ = C_left * ‖z + 10‖ ^ 7 := by simp only [C_left]; ring
  have hB : ∃ c < π / (13 - (-3 : ℝ)), ∃ B,
      g =O[comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo (-3 : ℝ) 13)]
        fun z => Real.exp (B * Real.exp (c * |z.im|)) := by
    obtain ⟨M_Λ, hM_Λ, hΛ_bd⟩ := completedLStd_bounded_on_strip q hk0 f (-3) 13
    obtain ⟨cΓ, hcΓ, hΓ_lb⟩ := norm_complexGamma_ge_exp_neg_pi
    refine ⟨1 / 10, by linarith [Real.pi_gt_three], 100, ?_⟩
    set M_pow : ℝ := max ((2 * π / Real.sqrt q) ^ (-3 + ((k : ℝ) - 1) / 2))
      ((2 * π / Real.sqrt q) ^ (13 + ((k : ℝ) - 1) / 2))
    set A : ℝ := M_Λ * M_pow * (K₀ + 20) ^ 3 / cΓ
    refine Asymptotics.IsBigO.of_bound (max A 1) ?_
    have hev1 : ∀ᶠ z : ℂ in comap (_root_.abs ∘ Complex.im) atTop, (1 : ℝ) ≤ |z.im| :=
      eventually_comap.mpr ((eventually_ge_atTop (1 : ℝ)).mono fun b h z hz => by
        change |z.im| = b at hz; rw [hz]; exact h)
    have hev2 : ∀ᶠ z : ℂ in 𝓟 (Complex.re ⁻¹' Set.Ioo (-3 : ℝ) 13), -3 < z.re ∧ z.re < 13 :=
      eventually_principal.mpr fun _ hz => hz
    filter_upwards [Filter.Eventually.filter_mono inf_le_left hev1,
      Filter.Eventually.filter_mono inf_le_right hev2] with z him ⟨hre1, hre2⟩
    set u : ℂ := z + ((k : ℂ) - 1) / 2
    have hΓ := hΓ_lb (u + 3) (by simp [u]; linarith) (by simpa [u] using him)
    rw [show |(u + 3).im| = |z.im| by simp [u]] at hΓ
    have hpow_le : ‖(((2 * π / Real.sqrt q : ℝ) : ℂ) ^ u)‖ ≤ M_pow := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hbase_pos]
      have hure : -3 + ((k : ℝ) - 1) / 2 ≤ u.re ∧ u.re ≤ 13 + ((k : ℝ) - 1) / 2 := by
        simp [u]; constructor <;> linarith
      rcases le_or_gt 1 (2 * π / Real.sqrt q) with h1 | h1
      · exact (Real.rpow_le_rpow_of_exponent_le h1 hure.2).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_exponent_ge hbase_pos h1.le hure.1).trans (le_max_left _ _)
    have hstep : ∀ j : ℕ, j ≤ 2 → ‖u + (j : ℂ)‖ ≤ (K₀ + 20) * (|z.im| + 1) := fun j hj => by
      have hj2 : (j : ℝ) ≤ 2 := by exact_mod_cast hj
      have hre_b : |(u + (j : ℂ)).re| ≤ K₀ + 15 := by
        simp only [u, Complex.add_re, Complex.div_ofNat_re, Complex.sub_re, Complex.intCast_re,
          Complex.one_re, Complex.natCast_re, K₀]
        rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j]
      calc ‖u + (j : ℂ)‖
          ≤ |(u + (j : ℂ)).re| + |(u + (j : ℂ)).im| := Complex.norm_le_abs_re_add_abs_im _
        _ = |(u + (j : ℂ)).re| + |z.im| := by simp [u]
        _ ≤ (K₀ + 15) + |z.im| := by linarith
        _ ≤ (K₀ + 20) * (|z.im| + 1) := by nlinarith [abs_nonneg z.im]
    have hpoly_le : ‖u * (u + 1) * (u + 2)‖ ≤ (K₀ + 20) ^ 3 * (|z.im| + 1) ^ 3 := by
      have h0 : ‖u‖ ≤ (K₀ + 20) * (|z.im| + 1) := by simpa using hstep 0 (by omega)
      have h1 : ‖u + 1‖ ≤ (K₀ + 20) * (|z.im| + 1) := by simpa using hstep 1 (by omega)
      have h2 : ‖u + 2‖ ≤ (K₀ + 20) * (|z.im| + 1) := by simpa using hstep 2 (by omega)
      simp only [norm_mul]
      calc ‖u‖ * ‖u + 1‖ * ‖u + 2‖ ≤ ((K₀ + 20) * (|z.im| + 1)) * ((K₀ + 20) * (|z.im| + 1)) * ((K₀ + 20) * (|z.im| + 1)) := by gcongr
        _ = (K₀ + 20) ^ 3 * (|z.im| + 1) ^ 3 := by ring
    have hz10_ge : (1 : ℝ) ≤ ‖z + 10‖ ^ 7 := one_le_pow₀ (le_trans (by simp; linarith) (Complex.re_le_norm _))
    have hexp_dom : (|z.im| + 1) ^ 3 * Real.exp (π * |z.im|) ≤
        Real.exp (100 * Real.exp ((1 / 10 : ℝ) * |z.im|)) := by
      have h3 : (|z.im| + 1) ^ 3 ≤ Real.exp (3 * |z.im|) := by
        calc (|z.im| + 1) ^ 3 ≤ (Real.exp |z.im|) ^ 3 :=
              pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp |z.im|]) 3
          _ = Real.exp (3 * |z.im|) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
      calc (|z.im| + 1) ^ 3 * Real.exp (π * |z.im|)
          ≤ Real.exp (3 * |z.im|) * Real.exp (π * |z.im|) := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
        _ = Real.exp ((3 + π) * |z.im|) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (100 * Real.exp ((1 / 10 : ℝ) * |z.im|)) :=
            Real.exp_le_exp.mpr (by
              have h10 := Real.add_one_le_exp ((1 / 10 : ℝ) * |z.im|)
              have hpi4 : π < 4 := Real.pi_lt_four
              nlinarith [abs_nonneg z.im])
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hMpow_nn : 0 ≤ M_pow := le_trans (Real.rpow_nonneg hbase_pos.le _) (le_max_left _ _)
    have hgz : ‖g z‖ ≤ A * ((|z.im| + 1) ^ 3 * Real.exp (π * |z.im|)) := by
      rw [show g z = gl2LShifted q hk0 f z / (z + 10) ^ 7 from rfl, norm_div, norm_pow]
      refine (div_le_self (norm_nonneg _) hz10_ge).trans ?_
      unfold gl2LShifted; dsimp only
      rw [norm_div, norm_mul, norm_mul]
      calc ‖completedLStd q hk0 f z‖ * (‖(((2 * π / Real.sqrt q : ℝ) : ℂ) ^ u)‖ *
              ‖u * (u + 1) * (u + 2)‖) / ‖Complex.Gamma (u + 3)‖
          ≤ M_Λ * (M_pow * ((K₀ + 20) ^ 3 * (|z.im| + 1) ^ 3)) / (cΓ * Real.exp (-π * |z.im|)) :=
            div_le_div₀ (by positivity)
              (mul_le_mul (hΛ_bd z hre1.le hre2.le)
                (mul_le_mul hpow_le hpoly_le (norm_nonneg _) hMpow_nn) (by positivity) hM_Λ)
              (by positivity) hΓ
        _ = A * ((|z.im| + 1) ^ 3 * Real.exp (π * |z.im|)) := by
            rw [neg_mul, Real.exp_neg, div_mul_eq_div_div, div_inv_eq_mul]; simp only [A]; ring
    exact hgz.trans (mul_le_mul (le_max_left A 1) hexp_dom (by positivity) (le_trans zero_le_one (le_max_right A 1)))
  set M_g : ℝ := max 4 C_left
  have hM_g_pos : 0 < M_g := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hg_bd : ∀ z : ℂ, -3 ≤ z.re → z.re ≤ 13 → ‖g z‖ ≤ M_g := fun z h1 h2 =>
    PhragmenLindelof.vertical_strip hg_diff hB
      (fun w hw => (hleft w hw).trans (le_max_right _ _))
      (fun w hw => (hright w hw).trans (le_max_left _ _)) h1 h2
  refine ⟨M_g * 12 ^ 7, by positivity, fun z h1 h2 => ?_⟩
  have hbound := hg_bd z h1 h2
  rw [show g z = gl2LShifted q hk0 f z / (z + 10) ^ 7 from rfl, norm_div, norm_pow,
    div_le_iff₀ (by
      have : (7 : ℝ) ≤ ‖z + 10‖ := le_trans (by simp; linarith) (Complex.re_le_norm _)
      positivity)] at hbound
  have hz10_le : ‖z + 10‖ ≤ 12 * (|z.im| + 2) := by
    have hre_le : |(z + 10).re| ≤ 23 := by simp; rw [abs_le]; constructor <;> linarith
    calc ‖z + 10‖ ≤ |(z + 10).re| + |(z + 10).im| := Complex.norm_le_abs_re_add_abs_im _
      _ = |(z + 10).re| + |z.im| := by simp
      _ ≤ 23 + |z.im| := by linarith
      _ ≤ 12 * (|z.im| + 2) := by linarith [abs_nonneg z.im]
  calc ‖gl2LShifted q hk0 f z‖
      ≤ M_g * ‖z + 10‖ ^ 7 := hbound
    _ ≤ M_g * (12 * (|z.im| + 2)) ^ 7 := by gcongr
    _ = M_g * 12 ^ 7 * (|z.im| + 2) ^ 7 := by ring

/-! ## 3. Logarithmic Derivative Bound for `gl2GammaFactor` (`|Im s| ≥ 1`) -/

/-- Exact formula `logDeriv (gl2GammaFactor q k) s = log(√q / 2π) + digamma(s + (k-1)/2)`
whenever `s.im ≠ 0` or `0 < (s + (k-1)/2).re`. -/
lemma logDeriv_gl2GammaFactor_eq {q : ℕ} [NeZero q] {k : ℤ} {s : ℂ}
    (hs : ∀ m : ℕ, s + ((k : ℂ) - 1) / 2 ≠ -(m : ℂ)) :
    logDeriv (gl2GammaFactor q k) s =
      Complex.log (((Real.sqrt q / (2 * π) : ℝ) : ℂ)) + Complex.digamma (s + ((k : ℂ) - 1) / 2) := by
  have hsq : (0 : ℝ) < Real.sqrt q :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q)))
  have hbase : (0 : ℝ) < Real.sqrt q / (2 * π) := div_pos hsq (by positivity)
  have hbase_ne : (((Real.sqrt q / (2 * π) : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hbase.ne'
  set u : ℂ := s + ((k : ℂ) - 1) / 2
  have hu_deriv : HasDerivAt (fun z : ℂ => z + ((k : ℂ) - 1) / 2) 1 s :=
    (hasDerivAt_id s).add_const _
  have hpow_ne : (((Real.sqrt q / (2 * π) : ℝ) : ℂ) ^ u) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hbase_ne)
  have hpow_deriv : HasDerivAt (fun z : ℂ => (((Real.sqrt q / (2 * π) : ℝ) : ℂ) ^ (z + ((k : ℂ) - 1) / 2)))
      ((((Real.sqrt q / (2 * π) : ℝ) : ℂ) ^ u) * Complex.log (((Real.sqrt q / (2 * π) : ℝ) : ℂ))) s := by
    simpa [mul_one] using hu_deriv.const_cpow (Or.inl hbase_ne)
  have hfn : gl2GammaFactor q k = fun z : ℂ =>
      (((Real.sqrt q / (2 * π) : ℝ) : ℂ) ^ (z + ((k : ℂ) - 1) / 2)) *
        Complex.Gamma (z + ((k : ℂ) - 1) / 2) := funext (gl2GammaFactor_eq_ratio_mul_gamma q k)
  rw [hfn, logDeriv_fun_mul (f := fun z : ℂ => (((Real.sqrt q / (2 * π) : ℝ) : ℂ) ^ (z + ((k : ℂ) - 1) / 2)))
    (g := fun z : ℂ => Complex.Gamma (z + ((k : ℂ) - 1) / 2)) s hpow_ne (Complex.Gamma_ne_zero hs)
    hpow_deriv.differentiableAt ((Complex.differentiableAt_Gamma u hs).comp s hu_deriv.differentiableAt)]
  have h1 : logDeriv (fun z : ℂ => (((Real.sqrt q / (2 * π) : ℝ) : ℂ) ^ (z + ((k : ℂ) - 1) / 2))) s =
      Complex.log (((Real.sqrt q / (2 * π) : ℝ) : ℂ)) := by
    rw [logDeriv_apply, hpow_deriv.deriv, mul_div_cancel_left₀ _ hpow_ne]
  have h2 : logDeriv (fun z : ℂ => Complex.Gamma (z + ((k : ℂ) - 1) / 2)) s = Complex.digamma u := by
    simpa [Complex.digamma] using hu_deriv.logDeriv_Gamma hs
  rw [h1, h2]

/-- **Logarithmic Derivative Bound for `gl2GammaFactor` on Vertical Strips (`|Im s| ≥ 1`):**
Directly from `Zeta23.StirlingVert.digamma_stirling`. -/
lemma norm_logDeriv_gl2GammaFactor_le {q : ℕ} [NeZero q] {k : ℤ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖logDeriv (gl2GammaFactor q k) s‖ ≤ C * Real.log (|s.im| + 3) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsq : (0 : ℝ) < Real.sqrt q :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q)))
  have hbase : (0 : ℝ) < Real.sqrt q / (2 * π) := div_pos hsq (by positivity)
  set c_base : ℝ := |Real.log (Real.sqrt q / (2 * π))|
  set B_re : ℝ := 4 + (k : ℝ) / 2
  have hB_pos : 0 < B_re := by simp only [B_re]; linarith
  have hconst_nn : 0 ≤ c_base + 12 + Real.log (B_re + 1) + π := by
    have : 0 ≤ Real.log (B_re + 1) := Real.log_nonneg (by linarith)
    positivity
  refine ⟨(c_base + 12 + Real.log (B_re + 1) + π) / Real.log 4 + 2, by positivity,
    fun s hs1 hs2 him => ?_⟩
  set u : ℂ := s + ((k : ℂ) - 1) / 2
  have hu_im : u.im = s.im := by simp [u]
  have hu_ne : ∀ m : ℕ, u ≠ -(m : ℂ) := fun m hm => by
    have := congrArg Complex.im hm; simp [hu_im] at this; rw [this, abs_zero] at him; linarith
  have hld_eq := logDeriv_gl2GammaFactor_eq (q := q) (k := k) hu_ne
  set w : ℂ := u + 2
  have hw_re : (0 : ℝ) < w.re := by simp [w, u]; linarith
  have hw_im : (1 / 2 : ℝ) ≤ |w.im| := by simp [w, hu_im]; linarith
  have hdig_shift : Complex.digamma u = Complex.digamma w - u⁻¹ - (u + 1)⁻¹ := by
    have h1 := Complex.digamma_apply_add_one u hu_ne
    have h2 := Complex.digamma_apply_add_one (u + 1)
      (fun m hm => hu_ne (m + 1) (by push_cast; linear_combination hm))
    rw [show (u + 1) + 1 = w by simp [w]; ring] at h2
    linear_combination -h1 - h2
  have hst := Zeta23.StirlingVert.digamma_stirling hw_re hw_im
  have hw_im_eq : w.im = s.im := by simp [w, hu_im]
  have hlog_w : ‖Complex.log w‖ ≤ Real.log (|s.im| + 3) + Real.log (B_re + 1) + π := by
    have hw_norm : ‖w‖ ≤ (B_re + 1) * (|s.im| + 3) := by
      have hw_re_le : |w.re| ≤ B_re := by
        simp only [w, u, B_re, Complex.add_re, Complex.div_ofNat_re, Complex.sub_re,
          Complex.intCast_re, Complex.one_re, Complex.re_ofNat]
        rw [abs_le]; constructor <;> linarith
      calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
        _ ≤ B_re + |s.im| := by rw [hw_im_eq]; linarith
        _ ≤ (B_re + 1) * (|s.im| + 3) := by nlinarith [abs_nonneg s.im]
    have hw_ge1 : (1 : ℝ) ≤ ‖w‖ := le_trans him (by rw [← hw_im_eq]; exact Complex.abs_im_le_norm w)
    calc ‖Complex.log w‖
        ≤ |(Complex.log w).re| + |(Complex.log w).im| := Complex.norm_le_abs_re_add_abs_im _
      _ = |Real.log ‖w‖| + |w.arg| := by simp [Complex.log_re, Complex.log_im]
      _ ≤ Real.log ((B_re + 1) * (|s.im| + 3)) + π := by
          rw [abs_of_nonneg (Real.log_nonneg hw_ge1)]
          exact add_le_add (Real.log_le_log (by linarith) hw_norm) (Complex.abs_arg_le_pi w)
      _ = Real.log (|s.im| + 3) + Real.log (B_re + 1) + π := by
          rw [Real.log_mul (by positivity) (by positivity)]; ring
  have hdig_w : ‖Complex.digamma w‖ ≤ Real.log (|s.im| + 3) + Real.log (B_re + 1) + π + 4 := by
    have h1 := norm_add_le (Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w)
      (Complex.log w - (1 / 2 : ℂ) / w)
    rw [show (Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w) + (Complex.log w - (1 / 2 : ℂ) / w) =
      Complex.digamma w by ring] at h1
    have h2 := norm_sub_le (Complex.log w) ((1 / 2 : ℂ) / w)
    have hinv_w : ‖(1 / 2 : ℂ) / w‖ ≤ 1 := by
      rw [norm_div, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      exact (div_le_self (by norm_num) (le_trans him (by rw [← hw_im_eq]; exact Complex.abs_im_le_norm w))).trans (by norm_num)
    have h3s : 3 / w.im ^ 2 ≤ 3 := by
      rw [hw_im_eq, ← sq_abs]; exact div_le_self (by norm_num) (one_le_pow₀ him)
    linarith [hst, h1, h2]
  have hu_inv : ‖u⁻¹‖ ≤ 1 := by
    rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_trans him (by rw [← hu_im]; exact Complex.abs_im_le_norm u))
  have hu1_inv : ‖(u + 1)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    refine inv_le_one_of_one_le₀ (le_trans him ?_)
    have hu1_im : (u + 1).im = s.im := by simp [hu_im]
    rw [← hu1_im]; exact Complex.abs_im_le_norm (u + 1)
  have hlog_base : ‖Complex.log (((Real.sqrt q / (2 * π) : ℝ) : ℂ))‖ = c_base := by
    rw [← Complex.ofReal_log hbase.le, Complex.norm_real, Real.norm_eq_abs]
  have hlog4 : Real.log 4 ≤ Real.log (|s.im| + 3) := Real.log_le_log (by norm_num) (by linarith)
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have htot : ‖logDeriv (gl2GammaFactor q k) s‖ ≤
      Real.log (|s.im| + 3) + (c_base + 12 + Real.log (B_re + 1) + π) := by
    rw [hld_eq, hdig_shift]
    have ha := norm_add_le (Complex.log (((Real.sqrt q / (2 * π) : ℝ) : ℂ))) (Complex.digamma w - u⁻¹ - (u + 1)⁻¹)
    have hb := norm_sub_le (Complex.digamma w - u⁻¹) (u + 1)⁻¹
    have hc := norm_sub_le (Complex.digamma w) u⁻¹
    rw [hlog_base] at ha; linarith
  have hscale : c_base + 12 + Real.log (B_re + 1) + π ≤
      ((c_base + 12 + Real.log (B_re + 1) + π) / Real.log 4) * Real.log (|s.im| + 3) := by
    calc c_base + 12 + Real.log (B_re + 1) + π
        = ((c_base + 12 + Real.log (B_re + 1) + π) / Real.log 4) * Real.log 4 := by field_simp [hlog4_pos.ne']
      _ ≤ ((c_base + 12 + Real.log (B_re + 1) + π) / Real.log 4) * Real.log (|s.im| + 3) := by gcongr
  nlinarith [Real.log_pos (show (1 : ℝ) < |s.im| + 3 by linarith)]

/-- Concrete non-vacuity witness: `gl2LShifted` agrees with `gl2LFunction` on `Δ` at `s = 2`,
and `norm_logDeriv_gl2GammaFactor_le` instantiates at level `1`, weight `12`. -/
example :
    gl2LShifted 1 (by decide : (0 : ℤ) < 12) discriminantGamma0 2 =
      gl2LFunction 1 (by decide : (0 : ℤ) < 12) discriminantGamma0 2 ∧
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖logDeriv (gl2GammaFactor 1 12) s‖ ≤ C * Real.log (|s.im| + 3) :=
  ⟨gl2LShifted_eq_gl2LFunction (by decide) discriminantGamma0 (Or.inr (by simp)),
    norm_logDeriv_gl2GammaFactor_le (q := 1) (k := 12) (by decide)⟩

end Foundations.LibGL2
