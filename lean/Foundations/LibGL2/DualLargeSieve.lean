/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-GL2` :
Finite horizontal horocycle Bessel inequality, finite-matrix `ℓ²`-duality principle, and the
dual holomorphic large sieve (`k ≥ 2` universal + `k ≥ 9` `k`-aspect sharpening) on
`nebentypusSubmodule q k χ` and `CuspForm (Gamma0 q) k`.
-/
import Foundations.LibGL2.StripMultiplicity
import Foundations.LibGL2.PeterssonTrace
import Mathlib.Analysis.MeanInequalities

set_option autoImplicit false

namespace Foundations.LibGL2

open MeasureTheory Complex UpperHalfPlane ModularForm ModularGroup CongruenceSubgroup
open Matrix.SpecialLinearGroup Filter Set FormalMath.ModularForms
open scoped MatrixGroups Modular ModularForm Topology ENNReal NNReal Real ComplexConjugate
open scoped BigOperators Pointwise

/-! ## 1. DI Constants & Finite-Matrix `ℓ²`-Duality Principle -/

/-- Universal Holomorphic Deshouillers–Iwaniec Theorem 2 constant (valid for ALL `k ≥ 2`):
`Δ_DI(q, N) = e · (1 + ⌊4π N / q⌋ + (4π N / q) · H_{⌊4π N / q⌋})`. -/
noncomputable def diConstant (q N : ℕ) : ℝ :=
  Real.exp 1 * stripMultBound q (1 / (4 * π * (N : ℝ)))

/-- Large-weight `k`-aspect Deshouillers–Iwaniec Theorem 2 constant (valid for ALL `k ≥ 9`):
`Δ_DI^{k}(q, k, N) = 2 · (1 + ⌊8π N / (q (k - 1))⌋ + (8π N / (q (k - 1))) · H_{⌊8π N / (q (k - 1))⌋})`. -/
noncomputable def diConstantLargeK (q k N : ℕ) : ℝ :=
  2 * stripMultBound q (((k - 1 : ℕ) : ℝ) / (8 * π * (N : ℝ)))

lemma diConstant_pos {q N : ℕ} (hN : 1 ≤ N) : 0 < diConstant q N := by
  unfold diConstant
  have hY : 0 < 1 / (4 * π * (N : ℝ)) := by
    have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have h1 := one_le_stripMultBound q hY
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1
  nlinarith

lemma diConstantLargeK_pos {q k N : ℕ} (hk : 2 ≤ k) (hN : 1 ≤ N) : 0 < diConstantLargeK q k N := by
  unfold diConstantLargeK
  have hY : 0 < ((k - 1 : ℕ) : ℝ) / (8 * π * (N : ℝ)) := by
    have h1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  linarith [one_le_stripMultBound q hY]

/-- **Finite-Matrix `ℓ²`-Duality Principle:**
If `∑_n ‖∑_i c_i M_{i, n}‖^2 ≤ Δ ∑_i ‖c_i‖^2` for all `c`,
then `∑_i ‖∑_n M_{i, n} a_n‖^2 ≤ Δ ∑_n ‖a_n‖^2` for all `a`. -/
theorem matrix_l2_duality {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : ι → κ → ℂ) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hdual : ∀ c : ι → ℂ, ∑ n : κ, ‖∑ i : ι, c i * M i n‖ ^ 2 ≤ Δ * ∑ i : ι, ‖c i‖ ^ 2)
    (a : κ → ℂ) :
    ∑ i : ι, ‖∑ n : κ, M i n * a n‖ ^ 2 ≤ Δ * ∑ n : κ, ‖a n‖ ^ 2 := by
  let S : ℝ := ∑ i : ι, ‖∑ n : κ, M i n * a n‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hS0 : S = 0
  · change S ≤ Δ * ∑ n : κ, ‖a n‖ ^ 2
    rw [hS0]
    exact mul_nonneg hΔ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    let c : ι → ℂ := fun i => conj (∑ n : κ, M i n * a n)
    have hc_norm : ∑ i : ι, ‖c i‖ ^ 2 = S :=
      Finset.sum_congr rfl fun i _ => by simp only [c, Complex.norm_conj]
    have hS_eq : S = (∑ n : κ, a n * ∑ i : ι, c i * M i n).re := by
      have h1 : (S : ℂ) = ∑ i : ι, c i * ∑ n : κ, M i n * a n := by
        simp only [S, c, Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [Complex.ofReal_pow]; exact (Complex.conj_mul' _).symm
      have h2 : ∑ i : ι, c i * ∑ n : κ, M i n * a n = ∑ n : κ, a n * ∑ i : ι, c i * M i n := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      simpa using congrArg Complex.re (h1.trans h2)
    have hS_le : S ≤ ∑ n : κ, ‖a n‖ * ‖∑ i : ι, c i * M i n‖ := by
      rw [hS_eq, Complex.re_sum]
      refine Finset.sum_le_sum fun n _ => ?_
      calc (a n * ∑ i : ι, c i * M i n).re ≤ ‖a n * ∑ i : ι, c i * M i n‖ := Complex.re_le_norm _
        _ = ‖a n‖ * ‖∑ i : ι, c i * M i n‖ := norm_mul _ _
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun n : κ => ‖a n‖) (fun n : κ => ‖∑ i : ι, c i * M i n‖)
    have hS_sq : S ^ 2 ≤ (∑ n : κ, ‖a n‖ ^ 2) * (Δ * S) := by
      have h1 := pow_le_pow_left₀ hS_nn hS_le 2
      have h2 : ∑ n : κ, ‖∑ i : ι, c i * M i n‖ ^ 2 ≤ Δ * S := by rw [← hc_norm]; exact hdual c
      calc S ^ 2 ≤ (∑ n : κ, ‖a n‖ ^ 2) * (∑ n : κ, ‖∑ i : ι, c i * M i n‖ ^ 2) := h1.trans hcs
        _ ≤ (∑ n : κ, ‖a n‖ ^ 2) * (Δ * S) :=
          mul_le_mul_of_nonneg_left h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact le_of_mul_le_mul_right (by nlinarith : S * S ≤ (Δ * ∑ n : κ, ‖a n‖ ^ 2) * S) hS_pos

/-! ## 2. Finite Horizontal Horocycle Bessel Inequality -/

private lemma integral_Ico_exp_sub (m n : ℕ) :
    ∫ x in Ico (0 : ℝ) 1,
        Complex.exp (2 * π * Complex.I * (m : ℂ) * (x : ℂ)) *
          Complex.exp (-2 * π * Complex.I * (n : ℂ) * (x : ℂ)) =
      if m = n then (1 : ℂ) else 0 := by
  by_cases hmn : m = n
  · subst hmn; simp only [↓reduceIte]
    have h1 : ∀ x : ℝ, Complex.exp (2 * π * Complex.I * (m : ℂ) * (x : ℂ)) *
        Complex.exp (-2 * π * Complex.I * (m : ℂ) * (x : ℂ)) = 1 := fun x => by
      rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
    simp_rw [h1]; simp
  · simp only [hmn, ↓reduceIte]
    have hne : ((m : ℤ) - (n : ℤ) : ℂ) ≠ 0 := by
      have : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
      exact_mod_cast this
    have hc_ne : (2 * π * Complex.I * ((m : ℤ) - (n : ℤ) : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero) hne
    rw [MeasureTheory.integral_Ico_eq_integral_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hcongr : (fun x : ℝ => Complex.exp (2 * π * Complex.I * (m : ℂ) * (x : ℂ)) *
        Complex.exp (-2 * π * Complex.I * (n : ℂ) * (x : ℂ))) =
        fun x : ℝ => Complex.exp ((2 * π * Complex.I * ((m : ℤ) - (n : ℤ) : ℂ)) * (x : ℂ)) := by
      ext x; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hcongr]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => Complex.exp ((2 * π * Complex.I * ((m : ℤ) - (n : ℤ) : ℂ)) * (t : ℂ)) /
            (2 * π * Complex.I * ((m : ℤ) - (n : ℤ) : ℂ)))
          (Complex.exp ((2 * π * Complex.I * ((m : ℤ) - (n : ℤ) : ℂ)) * (x : ℂ))) x := fun x _ => by
      have h1 : HasDerivAt (fun t : ℝ => (2 * π * Complex.I * ((m : ℤ) - (n : ℤ) : ℂ)) * (t : ℂ))
          (2 * π * Complex.I * ((m : ℤ) - (n : ℤ) : ℂ)) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul _
      exact ((h1.cexp).div_const _).congr_deriv (mul_div_cancel_right₀ _ hc_ne)
    have hcont_exp : Continuous (fun x : ℝ =>
        Complex.exp ((2 * π * Complex.I * ((m : ℤ) - (n : ℤ) : ℂ)) * (x : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_exp.intervalIntegrable 0 1)]
    have h1 : Complex.exp (2 * π * Complex.I * ((m : ℤ) - (n : ℤ) : ℂ) * (1 : ℂ)) = 1 := by
      rw [mul_one, show 2 * π * Complex.I * ((m : ℤ) - (n : ℤ) : ℂ) =
        (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I ((m : ℤ) - (n : ℤ))
    rw [Complex.ofReal_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, h1, sub_self]

private lemma integrableOn_finset_sum_complex {α : Type*} (s : Finset α) {f : α → ℝ → ℂ} {t : Set ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) t volume) :
    IntegrableOn (fun x => ∑ i ∈ s, f i x) t volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_finset_sum_complex {α : Type*} (s : Finset α) (f : α → ℝ → ℂ) {t : Set ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) t volume) :
    ∫ x in t, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in t, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, IntegrableOn (f i) t volume := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a s)) (integrableOn_finset_sum_complex s hs),
      Finset.sum_insert ha, ih hs]

/-- **Finite Horizontal Horocycle Bessel Inequality (`CuspForm (Gamma1 q) k`):**
For every `f : CuspForm (Gamma1 q) k`, `y > 0`, and `N : ℕ`:
`∑ n ∈ Icc 1 N, ‖a_n(f)‖^2 * exp(-4π n y) ≤ ∫ x in Ico 0 1, ‖f(x + i y)‖^2`. -/
theorem cuspForm_horocycle_bessel_ineq {q : ℕ} [NeZero q] {k : ℤ}
    (f : CuspForm (Gamma1 q) k) {y : ℝ} (hy : 0 < y) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ‖RamanujanPeterssonNebentypus.coeff f n‖ ^ 2 *
        Real.exp (-(4 * π * (n : ℝ) * y)) ≤
      ∫ x in Ico (0 : ℝ) 1, ‖f ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simpa using hy⟩‖ ^ 2 := by
  let F : ℝ → ℂ := fun x => f ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simpa using hy⟩
  have hF_cont : Continuous F :=
    f.holo'.continuous.comp (UpperHalfPlane.isOpenEmbedding_coe.continuous_iff.mpr
      (Complex.continuous_ofReal.add continuous_const))
  let c : ℕ → ℂ := fun n =>
    RamanujanPeterssonNebentypus.coeff f n * Complex.exp (-((2 * π * (n : ℝ) * y : ℝ) : ℂ))
  have hc_int : ∀ n : ℕ, ∫ x in Ico (0 : ℝ) 1,
      F x * Complex.exp (-2 * π * Complex.I * (n : ℂ) * (x : ℂ)) = c n := by
    intro n
    have hcoeff := ModularFormClass.qExpansion_coeff_eq_intervalIntegral (f := f) one_pos
      (one_mem_strictPeriods_gamma1 q) n hy
    rw [Complex.ofReal_one, one_div_one, one_mul, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Ico_eq_integral_Ioo] at hcoeff
    have hpt : ∀ x ∈ Ico (0 : ℝ) 1,
        F x * Complex.exp (-2 * π * Complex.I * (n : ℂ) * (x : ℂ)) =
          Complex.exp (-((2 * π * (n : ℝ) * y : ℝ) : ℂ)) *
            (1 / Function.Periodic.qParam 1 ((x : ℂ) + (y : ℂ) * Complex.I) ^ n * F x) := fun x _ => by
      simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul,
        one_div, ← Complex.exp_neg]
      rw [mul_comm (F x), ← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast
      linear_combination (2 * π * (n : ℂ) * (y : ℂ)) * Complex.I_sq
    rw [setIntegral_congr_fun measurableSet_Ico hpt, integral_const_mul]
    change Complex.exp (-((2 * π * (n : ℝ) * y : ℝ) : ℂ)) *
        (∫ x in Ico (0 : ℝ) 1, 1 / Function.Periodic.qParam 1 ((x : ℂ) + (y : ℂ) * Complex.I) ^ n *
          f ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simpa using hy⟩) = c n
    rw [← hcoeff, mul_comm]; rfl
  let P : ℝ → ℂ := fun x => ∑ n ∈ Finset.Icc 1 N, c n * Complex.exp (2 * π * Complex.I * (n : ℂ) * (x : ℂ))
  have hP_cont : Continuous P := by
    have hterm : ∀ n : ℕ, Continuous (fun x : ℝ => c n * Complex.exp (2 * π * Complex.I * (n : ℂ) * (x : ℂ))) :=
      fun n => continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    have hsum : ∀ s : Finset ℕ, Continuous (fun x : ℝ => ∑ n ∈ s,
        c n * Complex.exp (2 * π * Complex.I * (n : ℂ) * (x : ℂ))) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp [continuous_const]
      | insert a s ha ih => exact ((hterm a).add ih).congr fun x => (Finset.sum_insert ha).symm
    exact hsum (Finset.Icc 1 N)
  have hnonneg : (0 : ℝ) ≤ ∫ x in Ico (0 : ℝ) 1, ‖F x - P x‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Ico fun _ _ => sq_nonneg _
  have hnorm_expand : ∀ x : ℝ, (‖F x - P x‖ ^ 2 : ℝ) =
      ‖F x‖ ^ 2 - 2 * (F x * conj (P x)).re + ‖P x‖ ^ 2 := fun x => by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_sub]
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hint_Ico : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : ℝ → E},
      Continuous φ → IntegrableOn φ (Ico (0 : ℝ) 1) volume := fun hφ =>
    hφ.integrableOn_Icc.mono_set Ico_subset_Icc_self
  have hint_F2 : IntegrableOn (fun x : ℝ => ‖F x‖ ^ 2) (Ico (0 : ℝ) 1) volume :=
    hint_Ico (hF_cont.norm.pow 2)
  have hint_cross : IntegrableOn (fun x : ℝ => 2 * (F x * conj (P x)).re) (Ico (0 : ℝ) 1) volume :=
    hint_Ico ((Complex.continuous_re.comp (hF_cont.mul (Complex.continuous_conj.comp hP_cont))).const_mul 2)
  have hint_P2 : IntegrableOn (fun x : ℝ => ‖P x‖ ^ 2) (Ico (0 : ℝ) 1) volume :=
    hint_Ico (hP_cont.norm.pow 2)
  have hcexp : ∀ (n : ℕ) (x : ℝ), conj (Complex.exp (2 * π * Complex.I * (n : ℂ) * (x : ℂ))) =
      Complex.exp (-2 * π * Complex.I * (n : ℂ) * (x : ℂ)) := fun n x => by
    rw [← Complex.exp_conj]; congr 1
    simp only [map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal, Complex.conj_natCast]; ring
  have hcross_val : ∫ x in Ico (0 : ℝ) 1, (F x * conj (P x)).re = ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 := by
    have hC : ∫ x in Ico (0 : ℝ) 1, F x * conj (P x) = ((∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 : ℝ) : ℂ) := by
      have hterm : ∀ x : ℝ, F x * conj (P x) =
          ∑ n ∈ Finset.Icc 1 N, conj (c n) * (F x * Complex.exp (-2 * π * Complex.I * (n : ℂ) * (x : ℂ))) := fun x => by
        simp only [P, map_sum, map_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by rw [hcexp n x]; ring
      simp_rw [hterm]
      rw [setIntegral_finset_sum_complex (Finset.Icc 1 N)
        (fun n x => conj (c n) * (F x * Complex.exp (-2 * π * Complex.I * (n : ℂ) * (x : ℂ))))
        fun n _ => hint_Ico (continuous_const.mul (hF_cont.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))))]
      simp_rw [integral_const_mul, hc_int, Complex.conj_mul', Complex.ofReal_sum, Complex.ofReal_pow]
    have hre := congrArg Complex.re hC
    rw [Complex.ofReal_re] at hre
    have hcomm := Complex.reCLM.integral_comp_comm
      (hint_Ico (hF_cont.mul (Complex.continuous_conj.comp hP_cont)))
    simpa [Complex.reCLM_apply] using hcomm.trans hre
  have hP2_val : ∫ x in Ico (0 : ℝ) 1, ‖P x‖ ^ 2 = ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 := by
    have hC : ∫ x in Ico (0 : ℝ) 1, P x * conj (P x) = ((∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 : ℝ) : ℂ) := by
      have hterm : ∀ x : ℝ, P x * conj (P x) =
          ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (c m * conj (c n)) *
            (Complex.exp (2 * π * Complex.I * (m : ℂ) * (x : ℂ)) *
              Complex.exp (-2 * π * Complex.I * (n : ℂ) * (x : ℂ))) := fun x => by
        simp only [P, map_sum, map_mul]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by rw [hcexp n x]; ring
      simp_rw [hterm]
      have hcont_mn : ∀ m n : ℕ, Continuous (fun x : ℝ => (c m * conj (c n)) *
          (Complex.exp (2 * π * Complex.I * (m : ℂ) * (x : ℂ)) *
            Complex.exp (-2 * π * Complex.I * (n : ℂ) * (x : ℂ)))) := fun m n =>
        continuous_const.mul ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
      have hint_m : ∀ m : ℕ, IntegrableOn (fun x : ℝ => ∑ n ∈ Finset.Icc 1 N, (c m * conj (c n)) *
          (Complex.exp (2 * π * Complex.I * (m : ℂ) * (x : ℂ)) *
            Complex.exp (-2 * π * Complex.I * (n : ℂ) * (x : ℂ)))) (Ico (0 : ℝ) 1) volume := fun m =>
        integrableOn_finset_sum_complex (Finset.Icc 1 N) fun n _ => hint_Ico (hcont_mn m n)
      rw [setIntegral_finset_sum_complex (Finset.Icc 1 N)
        (fun m x => ∑ n ∈ Finset.Icc 1 N, (c m * conj (c n)) *
          (Complex.exp (2 * π * Complex.I * (m : ℂ) * (x : ℂ)) *
            Complex.exp (-2 * π * Complex.I * (n : ℂ) * (x : ℂ))))
        fun m _ => hint_m m, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [setIntegral_finset_sum_complex (Finset.Icc 1 N)
        (fun n x => (c m * conj (c n)) *
          (Complex.exp (2 * π * Complex.I * (m : ℂ) * (x : ℂ)) *
            Complex.exp (-2 * π * Complex.I * (n : ℂ) * (x : ℂ))))
        fun n _ => hint_Ico (hcont_mn m n)]
      simp_rw [integral_const_mul, integral_Ico_exp_sub]
      rw [Finset.sum_eq_single m (fun n _ hne => by simp [Ne.symm hne]) (fun h => absurd hm h)]
      simp [Complex.mul_conj']
    have hre := congrArg Complex.re hC
    rw [Complex.ofReal_re] at hre
    have hcomm := Complex.reCLM.integral_comp_comm
      (hint_Ico (hP_cont.mul (Complex.continuous_conj.comp hP_cont)))
    have hreal : ∀ x : ℝ, (P x * conj (P x)).re = ‖P x‖ ^ 2 := fun x => by
      rw [Complex.mul_conj']; norm_cast
    simpa [Complex.reCLM_apply, hreal] using hcomm.trans hre
  have hexp_int : ∫ x in Ico (0 : ℝ) 1, ‖F x - P x‖ ^ 2 =
      (∫ x in Ico (0 : ℝ) 1, ‖F x‖ ^ 2) - ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 := by
    simp_rw [hnorm_expand]
    have hint_sub : IntegrableOn (fun x : ℝ => ‖F x‖ ^ 2 - 2 * (F x * conj (P x)).re)
        (Ico (0 : ℝ) 1) volume :=
      hint_Ico ((hF_cont.norm.pow 2).sub
        ((Complex.continuous_re.comp (hF_cont.mul (Complex.continuous_conj.comp hP_cont))).const_mul 2))
    have hadd := MeasureTheory.integral_add
      (f := fun x : ℝ => ‖F x‖ ^ 2 - 2 * (F x * conj (P x)).re)
      (g := fun x : ℝ => ‖P x‖ ^ 2) hint_sub hint_P2
    have hsub := MeasureTheory.integral_sub
      (f := fun x : ℝ => ‖F x‖ ^ 2) (g := fun x : ℝ => 2 * (F x * conj (P x)).re)
      hint_F2 hint_cross
    rw [hadd, hsub, integral_const_mul, hcross_val, hP2_val]; ring
  have hc_norm : ∀ n : ℕ, ‖c n‖ ^ 2 =
      ‖RamanujanPeterssonNebentypus.coeff f n‖ ^ 2 * Real.exp (-(4 * π * (n : ℝ) * y)) := fun n => by
    simp only [c, norm_mul, mul_pow, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re,
      ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  simp_rw [← hc_norm]
  linarith

/-! ## 3. Dual Holomorphic Large Sieve (`k ≥ 2` Universal & `k ≥ 9` `k`-Aspect) -/

private lemma setLIntegral_stripY_eq_iterated {Y : ℝ} (hY : 0 < Y)
    {G : ℍ → ℝ≥0∞} (hG_meas : Measurable G) :
    ∫⁻ z in stripY Y, G z =
      ∫⁻ y in Ioi Y, ∫⁻ x in Ico (0 : ℝ) 1,
        ENNReal.ofReal ((y ^ 2)⁻¹) * G (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * Complex.I)) := by
  let ρ : ℍ → ℝ≥0 := fun z => (1 / NNReal.mk z.im z.im_pos.le) ^ 2
  have hρ_meas : Measurable (fun z : ℍ => (ρ z : ℝ≥0∞)) := by
    have him_cont : Continuous (fun z : ℍ => NNReal.mk z.im z.im_pos.le) :=
      Continuous.subtype_mk UpperHalfPlane.continuous_im _
    have him_ne : ∀ z : ℍ, NNReal.mk z.im z.im_pos.le ≠ 0 := fun z h =>
      z.im_pos.ne' (congrArg Subtype.val h)
    exact ENNReal.continuous_coe.measurable.comp ((continuous_const.div him_cont him_ne).pow 2).measurable
  have h1 : ∫⁻ z in stripY Y, G z =
      ∫⁻ z in stripY Y, (ρ z : ℝ≥0∞) * G z ∂(volume.comap UpperHalfPlane.coe) := by
    rw [UpperHalfPlane.volume_def, MeasureTheory.restrict_withDensity (measurableSet_stripY Y),
      MeasureTheory.lintegral_withDensity_eq_lintegral_mul _ hρ_meas hG_meas]
    rfl
  have hcoe_img : UpperHalfPlane.coe '' stripY Y =
      Complex.measurableEquivRealProd.symm '' (Ico (0 : ℝ) 1 ×ˢ Ioi Y) := by
    ext w; constructor
    · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩; exact ⟨(z.re, z.im), ⟨hz1, hz2⟩, Complex.ext rfl rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      exact ⟨⟨Complex.measurableEquivRealProd.symm (x, y), lt_trans hY hy⟩, ⟨hx, hy⟩, rfl⟩
  have hmp_uhp : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
      (volume.restrict (.range UpperHalfPlane.coe)) :=
    ⟨UpperHalfPlane.measurable_coe, by rw [UpperHalfPlane.measurableEmbedding_coe.map_comap]⟩
  have h2 : ∫⁻ z in stripY Y, (ρ z : ℝ≥0∞) * G z ∂(volume.comap UpperHalfPlane.coe) =
      ∫⁻ w in UpperHalfPlane.coe '' stripY Y,
        ENNReal.ofReal ((w.im ^ 2)⁻¹) * G (UpperHalfPlane.ofComplex w) := by
    have hstep := hmp_uhp.setLIntegral_comp_preimage_emb UpperHalfPlane.measurableEmbedding_coe
      (fun w : ℂ => ENNReal.ofReal ((w.im ^ 2)⁻¹) * G (UpperHalfPlane.ofComplex w))
      (UpperHalfPlane.coe '' stripY Y)
    rw [Set.preimage_image_eq _ UpperHalfPlane.coe_injective,
      Measure.restrict_restrict_of_subset (Set.image_subset_range _ _)] at hstep
    rw [← hstep]
    refine setLIntegral_congr_fun (measurableSet_stripY Y) fun z _ => ?_
    simp only [UpperHalfPlane.ofComplex_apply_of_im_pos z.im_pos, ρ]
    congr 1
    rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]
    congr 1; apply NNReal.coe_injective; simp [one_div]
  have hmp_prod : MeasurePreserving Complex.measurableEquivRealProd.symm volume volume :=
    Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd
  have h3 : ∫⁻ w in UpperHalfPlane.coe '' stripY Y,
        ENNReal.ofReal ((w.im ^ 2)⁻¹) * G (UpperHalfPlane.ofComplex w) =
      ∫⁻ p in (Ico (0 : ℝ) 1 ×ˢ Ioi Y),
        ENNReal.ofReal ((p.2 ^ 2)⁻¹) * G (UpperHalfPlane.ofComplex ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) := by
    rw [hcoe_img]
    have hstep := hmp_prod.setLIntegral_comp_preimage_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding
      (fun w : ℂ => ENNReal.ofReal ((w.im ^ 2)⁻¹) * G (UpperHalfPlane.ofComplex w))
      (Complex.measurableEquivRealProd.symm '' (Ico (0 : ℝ) 1 ×ˢ Ioi Y))
    rw [Set.preimage_image_eq _ Complex.measurableEquivRealProd.symm.injective] at hstep
    rw [← hstep]
    refine setLIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioi) fun p _ => ?_
    have hsymm : Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I :=
      Complex.ext (by simp) (by simp)
    simp only [hsymm, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
  have hvol : (volume : Measure (ℝ × ℝ)).restrict (Ico (0 : ℝ) 1 ×ˢ Ioi Y) =
      (volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Ioi Y)) := by
    rw [Measure.prod_restrict]; rfl
  have hmeas_prod : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal ((p.2 ^ 2)⁻¹) * G (UpperHalfPlane.ofComplex ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))) := by
    have h1 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal ((p.2 ^ 2)⁻¹)) :=
      ENNReal.measurable_ofReal.comp ((measurable_snd.pow_const 2).inv)
    have hof_meas : Measurable UpperHalfPlane.ofComplex := by
      rw [← UpperHalfPlane.measurableEmbedding_coe.measurable_comp_iff]
      have hcomp_eq : UpperHalfPlane.coe ∘ UpperHalfPlane.ofComplex =
          fun z : ℂ => if 0 < z.im then z else (UpperHalfPlane.ofComplex 0 : ℂ) := by
        ext z; simp only [Function.comp_apply]
        by_cases hz : 0 < z.im
        · simp [hz, UpperHalfPlane.ofComplex_apply_of_im_pos hz]
        · simp [hz, UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hz),
            UpperHalfPlane.ofComplex_apply_of_im_nonpos (show (0 : ℂ).im ≤ 0 by simp)]
      rw [hcomp_eq]
      exact Measurable.ite (measurableSet_lt measurable_const Complex.continuous_im.measurable)
        measurable_id measurable_const
    have h2 : Measurable (fun p : ℝ × ℝ => UpperHalfPlane.ofComplex ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) :=
      hof_meas.comp
        ((Complex.continuous_ofReal.measurable.comp measurable_fst).add
          ((Complex.continuous_ofReal.measurable.comp measurable_snd).mul measurable_const))
    exact h1.mul (hG_meas.comp h2)
  rw [h1, h2, h3, hvol, MeasureTheory.lintegral_prod_symm _ hmeas_prod.aemeasurable]

/-- **Core Dual Holomorphic Large Sieve** for any cusp form `f ∈ S_k(Γ₀(q), χ)` (`k ≥ 2`). -/
theorem dual_holomorphic_large_sieve_core {q : ℕ} [NeZero q] {k : ℕ} (hk : 2 ≤ k)
    {χ : DirichletCharacter ℂ q} (f : nebentypusSubmodule q (k : ℤ) χ)
    {N : ℕ} {Y c_γ : ℝ} (hY : 0 < Y) (hcγ : 0 < c_γ)
    (htail : ∀ n ∈ Finset.Icc 1 N,
      c_γ * ((k - 2).factorial : ℝ) ≤
        ∫ t in Ioi (4 * π * (n : ℝ) * Y), t ^ (k - 2) * Real.exp (-t)) :
    ∑ n ∈ Finset.Icc 1 N,
        (((k - 2).factorial : ℝ) / (4 * π * (n : ℝ)) ^ (k - 1)) *
          ‖RamanujanPeterssonNebentypus.coeff f.1 n‖ ^ 2 ≤
      (c_γ⁻¹ * stripMultBound q Y) *
        (((Gamma0 q).index : ℝ) * (peterssonInnerNorm (Gamma1 q) (k : ℤ) f.1 f.1).re) := by
  let g : ℍ → ℝ≥0∞ := fun z => ENNReal.ofReal (‖f.1 z‖ ^ 2 * z.im ^ k)
  have hg_cont : Continuous (fun z : ℍ => ‖f.1 z‖ ^ 2 * z.im ^ k) :=
    (f.1.holo'.continuous.norm.pow 2).mul (UpperHalfPlane.continuous_im.pow k)
  have hg_meas : Measurable g := ENNReal.measurable_ofReal.comp hg_cont.measurable
  have hpet_eq : ∀ z : ℍ, UpperHalfPlane.petersson (k : ℤ) f.1 f.1 z =
      ((‖f.1 z‖ ^ 2 * z.im ^ k : ℝ) : ℂ) := fun z => by
    simp only [UpperHalfPlane.petersson, Complex.conj_mul', zpow_natCast,
      Complex.ofReal_mul, Complex.ofReal_pow]
  have hg_inv : ∀ γ ∈ Gamma0 q, ∀ τ : ℍ, g (γ • τ) = g τ := fun γ hγ τ => by
    have h := petersson_gamma0_inv_of_nebentypus f f γ hγ τ
    rw [hpet_eq, hpet_eq] at h
    simp only [g, Complex.ofReal_injective h]
  have hRHS_eq : ∫⁻ τ in subgroupFD (pslSubgroup (Gamma0 q)), g τ =
      ENNReal.ofReal (((Gamma0 q).index : ℝ) * (peterssonInnerNorm (Gamma1 q) (k : ℤ) f.1 f.1).re) := by
    have hpet_int : ((Gamma0 q).index : ℂ) * peterssonInnerNorm (Gamma1 q) (k : ℤ) f.1 f.1 =
        ∫ τ in subgroupFD (pslSubgroup (Gamma0 q)), UpperHalfPlane.petersson (k : ℤ) f.1 f.1 τ := by
      have havg : peterssonInnerNorm (Gamma1 q) (k : ℤ) f.1 f.1 =
          ∫ τ in 𝒟, avgSL (Gamma0 q) (UpperHalfPlane.petersson (k : ℤ) f.1 f.1)
            (petersson_gamma0_inv_of_nebentypus f f) τ := by
        unfold peterssonInnerNorm
        exact setIntegral_congr_fun measurableSet_fd fun τ _ =>
          avgSL_eq_of_le (Gamma1_in_Gamma0 q) (petersson_gamma0_inv_of_nebentypus f f) τ
      rw [havg, ← pslIndex_gamma0 q]
      exact (setIntegral_subgroupFD_eq_pslIndex_mul_avgSL
        (UpperHalfPlane.petersson_continuous (k : ℤ) f.1.holo'.continuous f.1.holo'.continuous)
        (CuspFormClass.petersson_bounded_left (k : ℤ) (Gamma1 q : Subgroup (GL (Fin 2) ℝ)) f.1 f.1)
        (petersson_gamma0_inv_of_nebentypus f f)).symm
    have hint_real : IntegrableOn (fun τ : ℍ => ‖f.1 τ‖ ^ 2 * τ.im ^ k)
        (subgroupFD (pslSubgroup (Gamma0 q))) volume := by
      obtain ⟨C, hC⟩ := CuspFormClass.petersson_bounded_left (k : ℤ)
        (Gamma1 q : Subgroup (GL (Fin 2) ℝ)) f.1 f.1
      have hfin : volume (subgroupFD (pslSubgroup (Gamma0 q))) < ⊤ := by
        rw [volume_subgroupFD]; exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) volume_fd_lt_top
      have : IsFiniteMeasure (volume.restrict (subgroupFD (pslSubgroup (Gamma0 q)))) := ⟨by simpa using hfin⟩
      refine Integrable.of_bound hg_cont.aestronglyMeasurable (max C 0) (Eventually.of_forall fun τ => ?_)
      have h1 := hC τ; rw [hpet_eq, Complex.norm_real] at h1; exact h1.trans (le_max_left _ _)
    have hre : ((Gamma0 q).index : ℝ) * (peterssonInnerNorm (Gamma1 q) (k : ℤ) f.1 f.1).re =
        ∫ τ in subgroupFD (pslSubgroup (Gamma0 q)), ‖f.1 τ‖ ^ 2 * τ.im ^ k := by
      have h1 := congrArg Complex.re hpet_int
      have hreal_int : ∫ τ in subgroupFD (pslSubgroup (Gamma0 q)), UpperHalfPlane.petersson (k : ℤ) f.1 f.1 τ =
          ((∫ τ in subgroupFD (pslSubgroup (Gamma0 q)), ‖f.1 τ‖ ^ 2 * τ.im ^ k : ℝ) : ℂ) := by
        rw [setIntegral_congr_fun (measurableSet_subgroupFD _) fun τ _ => hpet_eq τ]
        simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hint_real
      rw [hreal_int, Complex.ofReal_re] at h1; simpa using h1
    rw [hre, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_real
      (Eventually.of_forall fun τ => mul_nonneg (sq_nonneg _) (pow_nonneg τ.im_pos.le k))]
  have hLHS_le : ENNReal.ofReal (c_γ * ∑ n ∈ Finset.Icc 1 N,
        (((k - 2).factorial : ℝ) / (4 * π * (n : ℝ)) ^ (k - 1)) *
          ‖RamanujanPeterssonNebentypus.coeff f.1 n‖ ^ 2) ≤
      ∫⁻ z in stripY Y, g z := by
    rw [setLIntegral_stripY_eq_iterated hY hg_meas]
    have hinner_le : ∀ y ∈ Ioi Y,
        ENNReal.ofReal ((∑ n ∈ Finset.Icc 1 N, ‖RamanujanPeterssonNebentypus.coeff f.1 n‖ ^ 2 *
            Real.exp (-(4 * π * (n : ℝ) * y))) * y ^ (k - 2)) ≤
        ∫⁻ x in Ico (0 : ℝ) 1,
          ENNReal.ofReal ((y ^ 2)⁻¹) * g (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * Complex.I)) := by
      intro y hy
      have hy0 : 0 < y := lt_trans hY hy
      have hmul := mul_le_mul_of_nonneg_right (cuspForm_horocycle_bessel_ineq f.1 hy0 N) (pow_nonneg hy0.le (k - 2))
      rw [← integral_mul_const] at hmul
      have hcont_x : Continuous (fun x : ℝ =>
          ‖f.1 ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simpa using hy0⟩‖ ^ 2 * y ^ (k - 2)) :=
        ((f.1.holo'.continuous.comp (UpperHalfPlane.isOpenEmbedding_coe.continuous_iff.mpr
          (Complex.continuous_ofReal.add continuous_const))).norm.pow 2).mul continuous_const
      refine (ENNReal.ofReal_le_ofReal hmul).trans ?_
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        (hcont_x.integrableOn_Icc.mono_set Ico_subset_Icc_self) (Eventually.of_forall fun _ => by positivity)]
      refine le_of_eq (setLIntegral_congr_fun measurableSet_Ico fun x _ => ?_)
      let w : ℍ := ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simpa using hy0⟩
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using hy0)]
      simp only [g, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (y ^ 2)⁻¹)]
      congr 1
      have hwim : w.im = y := by simp [w]
      have hpow : (y ^ 2)⁻¹ * y ^ k = y ^ (k - 2) := by
        have hk2 : k = (k - 2) + 2 := by omega
        conv_lhs => rw [hk2, pow_add]
        field_simp [hy0.ne']
      rw [hwim, ← hpow]; ring
    have hstep1 : ∫⁻ y in Ioi Y, ENNReal.ofReal ((∑ n ∈ Finset.Icc 1 N,
          ‖RamanujanPeterssonNebentypus.coeff f.1 n‖ ^ 2 *
            Real.exp (-(4 * π * (n : ℝ) * y))) * y ^ (k - 2)) ≤
        ∫⁻ y in Ioi Y, ∫⁻ x in Ico (0 : ℝ) 1,
          ENNReal.ofReal ((y ^ 2)⁻¹) * g (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * Complex.I)) :=
      MeasureTheory.lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi hinner_le)
    refine le_trans ?_ hstep1
    have hsum_push : ∀ y ∈ Ioi Y,
        ENNReal.ofReal ((∑ n ∈ Finset.Icc 1 N, ‖RamanujanPeterssonNebentypus.coeff f.1 n‖ ^ 2 *
            Real.exp (-(4 * π * (n : ℝ) * y))) * y ^ (k - 2)) =
        ∑ n ∈ Finset.Icc 1 N, ENNReal.ofReal (‖RamanujanPeterssonNebentypus.coeff f.1 n‖ ^ 2 *
          (Real.exp (-(4 * π * (n : ℝ) * y)) * y ^ (k - 2))) := fun y hy => by
      have hy0 : 0 < y := lt_trans hY hy
      rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun n _ => by positivity]
      exact Finset.sum_congr rfl fun _ _ => by congr 1; ring
    have hmeas_term : ∀ n : ℕ, Measurable (fun y : ℝ =>
        ENNReal.ofReal (‖RamanujanPeterssonNebentypus.coeff f.1 n‖ ^ 2 *
          (Real.exp (-(4 * π * (n : ℝ) * y)) * y ^ (k - 2)))) := fun n =>
      ENNReal.measurable_ofReal.comp
        ((continuous_const.mul ((Real.continuous_exp.comp
          ((continuous_const.mul continuous_id).neg)).mul (continuous_id.pow (k - 2)))).measurable)
    have hlint_sum : ∀ s : Finset ℕ,
        ∫⁻ y in Ioi Y, ∑ n ∈ s, ENNReal.ofReal (‖RamanujanPeterssonNebentypus.coeff f.1 n‖ ^ 2 *
          (Real.exp (-(4 * π * (n : ℝ) * y)) * y ^ (k - 2))) =
        ∑ n ∈ s, ∫⁻ y in Ioi Y, ENNReal.ofReal (‖RamanujanPeterssonNebentypus.coeff f.1 n‖ ^ 2 *
          (Real.exp (-(4 * π * (n : ℝ) * y)) * y ^ (k - 2))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        rw [MeasureTheory.lintegral_add_left (hmeas_term a), ih]
    rw [setLIntegral_congr_fun measurableSet_Ioi hsum_push, hlint_sum,
      Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun n _ => by positivity]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
    have ha : (0 : ℝ) < 4 * π * (n : ℝ) := by positivity
    have hsub_int : ∫ y in Ioi Y, Real.exp (-(4 * π * (n : ℝ) * y)) * y ^ (k - 2) =
        ((4 * π * (n : ℝ)) ^ (k - 1))⁻¹ *
          ∫ t in Ioi (4 * π * (n : ℝ) * Y), t ^ (k - 2) * Real.exp (-t) := by
      have hsc := MeasureTheory.integral_comp_mul_left_Ioi
        (g := fun t : ℝ => t ^ (k - 2) * Real.exp (-t)) (a := Y) (b := 4 * π * (n : ℝ)) ha
      have hLHS_congr : ∫ y in Ioi Y, (4 * π * (n : ℝ) * y) ^ (k - 2) * Real.exp (-(4 * π * (n : ℝ) * y)) =
          (4 * π * (n : ℝ)) ^ (k - 2) * ∫ y in Ioi Y, Real.exp (-(4 * π * (n : ℝ) * y)) * y ^ (k - 2) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by rw [mul_pow]; ring
      rw [hLHS_congr] at hsc
      have ha_pow : (4 * π * (n : ℝ)) ^ (k - 2) ≠ 0 := pow_ne_zero _ ha.ne'
      have hmul := congrArg (fun z => ((4 * π * (n : ℝ)) ^ (k - 2))⁻¹ * z) hsc
      simp only [← mul_assoc, inv_mul_cancel₀ ha_pow, one_mul, smul_eq_mul] at hmul
      rw [hmul, ← mul_inv, ← pow_succ, show (k - 2) + 1 = k - 1 by omega]
    have hint_y : IntegrableOn (fun y : ℝ =>
        ‖RamanujanPeterssonNebentypus.coeff f.1 n‖ ^ 2 *
          (Real.exp (-(4 * π * (n : ℝ) * y)) * y ^ (k - 2))) (Ioi Y) volume := by
      have hG := Real.GammaIntegral_convergent (s := ((k - 2 : ℕ) : ℝ) + 1) (by positivity)
      have hG' : IntegrableOn (fun t : ℝ => t ^ (k - 2) * Real.exp (-t)) (Ioi (0 : ℝ)) volume :=
        hG.congr_fun (fun _ _ => by simp only [add_sub_cancel_right, Real.rpow_natCast, mul_comm]) measurableSet_Ioi
      have hcomp : IntegrableOn (fun y : ℝ => (4 * π * (n : ℝ) * y) ^ (k - 2) *
          Real.exp (-(4 * π * (n : ℝ) * y))) (Ioi Y) volume :=
        (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
          (f := fun t : ℝ => t ^ (k - 2) * Real.exp (-t)) (c := Y) (a := 4 * π * (n : ℝ)) ha).mpr
          (hG'.mono_set (Ioi_subset_Ioi (by positivity)))
      have hcomp_mul : IntegrableOn (fun y : ℝ =>
          (‖RamanujanPeterssonNebentypus.coeff f.1 n‖ ^ 2 * ((4 * π * (n : ℝ)) ^ (k - 2))⁻¹) *
            ((4 * π * (n : ℝ) * y) ^ (k - 2) * Real.exp (-(4 * π * (n : ℝ) * y)))) (Ioi Y) volume :=
        hcomp.const_mul _
      refine hcomp_mul.congr_fun (fun y _ => ?_) measurableSet_Ioi
      have hpow_ne : (4 * π * (n : ℝ)) ^ (k - 2) ≠ 0 := pow_ne_zero (k - 2) ha.ne'
      dsimp only
      rw [mul_pow (4 * π * (n : ℝ)) y]
      calc ‖RamanujanPeterssonNebentypus.coeff f.1 n‖ ^ 2 * ((4 * π * (n : ℝ)) ^ (k - 2))⁻¹ *
              ((4 * π * (n : ℝ)) ^ (k - 2) * y ^ (k - 2) * Real.exp (-(4 * π * (n : ℝ) * y)))
          = ‖RamanujanPeterssonNebentypus.coeff f.1 n‖ ^ 2 *
              (((4 * π * (n : ℝ)) ^ (k - 2))⁻¹ * (4 * π * (n : ℝ)) ^ (k - 2)) *
              (Real.exp (-(4 * π * (n : ℝ) * y)) * y ^ (k - 2)) := by ring
        _ = ‖RamanujanPeterssonNebentypus.coeff f.1 n‖ ^ 2 *
              (Real.exp (-(4 * π * (n : ℝ) * y)) * y ^ (k - 2)) := by rw [inv_mul_cancel₀ hpow_ne, mul_one]
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_y
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => by have := lt_trans hY hy; positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [integral_const_mul, hsub_int]
    have hdiv : c_γ * (((k - 2).factorial : ℝ) / (4 * π * (n : ℝ)) ^ (k - 1)) ≤
        ((4 * π * (n : ℝ)) ^ (k - 1))⁻¹ *
          ∫ t in Ioi (4 * π * (n : ℝ) * Y), t ^ (k - 2) * Real.exp (-t) := by
      rw [show c_γ * (((k - 2).factorial : ℝ) / (4 * π * (n : ℝ)) ^ (k - 1)) =
        ((4 * π * (n : ℝ)) ^ (k - 1))⁻¹ * (c_γ * ((k - 2).factorial : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_left (htail n hn) (by positivity)
    calc c_γ * ((((k - 2).factorial : ℝ) / (4 * π * (n : ℝ)) ^ (k - 1)) *
            ‖RamanujanPeterssonNebentypus.coeff f.1 n‖ ^ 2)
        = ‖RamanujanPeterssonNebentypus.coeff f.1 n‖ ^ 2 *
            (c_γ * (((k - 2).factorial : ℝ) / (4 * π * (n : ℝ)) ^ (k - 1))) := by ring
      _ ≤ ‖RamanujanPeterssonNebentypus.coeff f.1 n‖ ^ 2 *
            (((4 * π * (n : ℝ)) ^ (k - 1))⁻¹ *
              ∫ t in Ioi (4 * π * (n : ℝ) * Y), t ^ (k - 2) * Real.exp (-t)) :=
          mul_le_mul_of_nonneg_left hdiv (sq_nonneg _)
  have hcomb : ENNReal.ofReal (c_γ * ∑ n ∈ Finset.Icc 1 N,
        (((k - 2).factorial : ℝ) / (4 * π * (n : ℝ)) ^ (k - 1)) *
          ‖RamanujanPeterssonNebentypus.coeff f.1 n‖ ^ 2) ≤
      ENNReal.ofReal (stripMultBound q Y *
        (((Gamma0 q).index : ℝ) * (peterssonInnerNorm (Gamma1 q) (k : ℤ) f.1 f.1).re)) := by
    calc _ ≤ ∫⁻ z in stripY Y, g z := hLHS_le
      _ ≤ ENNReal.ofReal (stripMultBound q Y) * ∫⁻ τ in subgroupFD (pslSubgroup (Gamma0 q)), g τ :=
          lintegral_stripY_le_mul_subgroupFD hY hg_meas hg_inv
      _ = ENNReal.ofReal (stripMultBound q Y *
            (((Gamma0 q).index : ℝ) * (peterssonInnerNorm (Gamma1 q) (k : ℤ) f.1 f.1).re)) := by
          rw [hRHS_eq, ← ENNReal.ofReal_mul (by linarith [one_le_stripMultBound q hY])]
  have hRHS_nn : 0 ≤ stripMultBound q Y *
      (((Gamma0 q).index : ℝ) * (peterssonInnerNorm (Gamma1 q) (k : ℤ) f.1 f.1).re) :=
    mul_nonneg (by linarith [one_le_stripMultBound q hY])
      (mul_nonneg (Nat.cast_nonneg _) (peterssonInnerNorm_self_re_nonneg f.1))
  have hmul := mul_le_mul_of_nonneg_left ((ENNReal.ofReal_le_ofReal_iff hRHS_nn).mp hcomb) (inv_nonneg.mpr hcγ.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hcγ.ne', one_mul, ← mul_assoc] at hmul

/-- **Dual Holomorphic Large Sieve (`CuspForm (Gamma0 q) k`, ALL `k ≥ 2`):** -/
theorem dual_holomorphic_large_sieve_gamma0 {q : ℕ} [NeZero q] {k : ℕ} (hk : 2 ≤ k)
    (f : CuspForm (Gamma0 q) (k : ℤ)) {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N,
        (((k - 2).factorial : ℝ) / (4 * π * (n : ℝ)) ^ (k - 1)) *
          ‖RamanujanPeterssonGeneral.coeff f n‖ ^ 2 ≤
      diConstant q N * (peterssonInner (Gamma0 q) (k : ℤ) f f).re := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcore := dual_holomorphic_large_sieve_core hk (gamma0EquivNebentypusOne q (k : ℤ) f)
    (N := N) (by positivity : 0 < 1 / (4 * π * (N : ℝ))) (Real.exp_pos (-1)) fun n hn => by
      have hn1 : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2
      have harg_le : 4 * π * (n : ℝ) * (1 / (4 * π * (N : ℝ))) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]; gcongr
      exact incompleteGamma_tail_ge_exp_neg_one (k - 2) (by positivity) harg_le
  have hinv_exp : (Real.exp (-1))⁻¹ = Real.exp 1 := by rw [Real.exp_neg, inv_inv]
  have hpet : ((Gamma0 q).index : ℝ) *
        (peterssonInnerNorm (Gamma1 q) (k : ℤ) (gamma0EquivNebentypusOne q (k : ℤ) f).1
          (gamma0EquivNebentypusOne q (k : ℤ) f).1).re =
      (peterssonInner (Gamma0 q) (k : ℤ) f f).re := by
    rw [peterssonInner_gamma0_eq_index_mul]
    have hnorm : peterssonInnerNorm (Gamma1 q) (k : ℤ) (gamma0EquivNebentypusOne q (k : ℤ) f).1
          (gamma0EquivNebentypusOne q (k : ℤ) f).1 = peterssonInnerNorm (Gamma0 q) (k : ℤ) f f := by
      rw [← peterssonInnerNorm_restrict (Gamma1_in_Gamma0 q)]
      exact peterssonInnerNorm_congr (fun _ => rfl) (fun _ => rfl)
    rw [hnorm]; simp
  rw [hinv_exp, hpet] at hcore; exact hcore

/-- **Dual Holomorphic Large Sieve with `k`-Aspect Saving (`CuspForm (Gamma0 q) k`, `k ≥ 9`):** -/
theorem dual_holomorphic_large_sieve_gamma0_largeK {q : ℕ} [NeZero q] {k : ℕ} (hk : 9 ≤ k)
    (f : CuspForm (Gamma0 q) (k : ℤ)) {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N,
        (((k - 2).factorial : ℝ) / (4 * π * (n : ℝ)) ^ (k - 1)) *
          ‖RamanujanPeterssonGeneral.coeff f n‖ ^ 2 ≤
      diConstantLargeK q k N * (peterssonInner (Gamma0 q) (k : ℤ) f f).re := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcore := dual_holomorphic_large_sieve_core (by omega : 2 ≤ k)
    (gamma0EquivNebentypusOne q (k : ℤ) f) (N := N)
    (by positivity : 0 < ((k - 1 : ℕ) : ℝ) / (8 * π * (N : ℝ))) (by norm_num : (0 : ℝ) < 1 / 2)
    fun n hn => by
      have hn1 : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2
      have harg_le : 4 * π * (n : ℝ) * (((k - 1 : ℕ) : ℝ) / (8 * π * (N : ℝ))) ≤
          (((k - 2) + 1 : ℕ) : ℝ) / 2 := by
        rw [show (k - 2) + 1 = k - 1 by omega, mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
        have h1 : 4 * π * (n : ℝ) * ((k - 1 : ℕ) : ℝ) * 2 = ((k - 1 : ℕ) : ℝ) * (8 * π * (n : ℝ)) := by ring
        rw [h1]; gcongr
      exact incompleteGamma_tail_ge_half_of_large (by omega : 7 ≤ k - 2) (by positivity) harg_le
  have hinv2 : ((1 / 2 : ℝ))⁻¹ = 2 := by norm_num
  have hpet : ((Gamma0 q).index : ℝ) *
        (peterssonInnerNorm (Gamma1 q) (k : ℤ) (gamma0EquivNebentypusOne q (k : ℤ) f).1
          (gamma0EquivNebentypusOne q (k : ℤ) f).1).re =
      (peterssonInner (Gamma0 q) (k : ℤ) f f).re := by
    rw [peterssonInner_gamma0_eq_index_mul]
    have hnorm : peterssonInnerNorm (Gamma1 q) (k : ℤ) (gamma0EquivNebentypusOne q (k : ℤ) f).1
          (gamma0EquivNebentypusOne q (k : ℤ) f).1 = peterssonInnerNorm (Gamma0 q) (k : ℤ) f f := by
      rw [← peterssonInnerNorm_restrict (Gamma1_in_Gamma0 q)]
      exact peterssonInnerNorm_congr (fun _ => rfl) (fun _ => rfl)
    rw [hnorm]; simp
  rw [hinv2, hpet] at hcore; exact hcore

/-! ## 4. Concrete Non-Vacuity Witness (`non-vacuity witness check`) -/

/-- Witness: dual holomorphic large sieve (both universal and `k`-aspect) instantiated concretely
on Ramanujan's `Δ ∈ S₁₂(Γ₀(1))` at `N = 1`. -/
example :
    (((10 : ℕ).factorial : ℝ) / (4 * π * 1) ^ 11) *
        ‖RamanujanPeterssonGeneral.coeff discriminantGamma0 1‖ ^ 2 ≤
      diConstant 1 1 * (peterssonInner (Gamma0 1) 12 discriminantGamma0 discriminantGamma0).re ∧
    (((10 : ℕ).factorial : ℝ) / (4 * π * 1) ^ 11) *
        ‖RamanujanPeterssonGeneral.coeff discriminantGamma0 1‖ ^ 2 ≤
      diConstantLargeK 1 12 1 * (peterssonInner (Gamma0 1) 12 discriminantGamma0 discriminantGamma0).re :=
  ⟨by simpa using dual_holomorphic_large_sieve_gamma0 (q := 1) (k := 12) (by omega) discriminantGamma0 (N := 1) le_rfl,
   by simpa using dual_holomorphic_large_sieve_gamma0_largeK (q := 1) (k := 12) (by omega) discriminantGamma0 (N := 1) le_rfl⟩

end Foundations.LibGL2
