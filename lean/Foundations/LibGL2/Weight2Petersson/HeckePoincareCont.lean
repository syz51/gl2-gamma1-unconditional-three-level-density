/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Foundations.LibGL2.Weight2Petersson.BruhatIntegralBounds
import Foundations.LibGL2.Weight2Petersson.HeckePoincareFourier
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Hecke `s`-Analytic Continuation of Weight-`2` Poincaré Series Past `Re(s) > -1/4`

Constructs the holomorphic continuation `poincareWeight2CuspCont q χ α m z s` of
`(poincareWeight2Fun q χ m · s ∣[2] α) z` from `Re(s) > 0` across `s = 0` to the entire
half-plane `{s : ℂ | -1/4 < s.re}` via its cusp-`α` Bruhat Fourier expansion:

* `poincareWeight2CuspCoeff`, `poincareWeight2CuspCont`, `poincareWeight2Cont`.
* `differentiableOn_poincareWeight2CuspCont`: holomorphicity in `s` on `{s : ℂ | -1/4 < s.re}`.
* `poincareWeight2CuspCont_eq_slash_of_re_pos`: exact agreement with `poincareWeight2Fun ∣[2] α` on `0 < s.re`.
* `poincareWeight2CuspCont_eq_slash_cont` & `poincareWeight2Cont_slash_gamma0`: full slash
  and `Γ₀(q)` nebentypus invariance on `{s : ℂ | -1/4 < s.re}` by the Identity Theorem.
* `norm_poincareWeight2CuspCont_le_const_on_half`: uniform `O_{q,m}(1)` bound on `{z | 1/2 ≤ z.im}`
  for all real `s ∈ [0, 1]`.
-/

set_option autoImplicit false

namespace Foundations.LibGL2.Weight2Petersson

open Complex Real MeasureTheory Set Filter Topology Finset
open UpperHalfPlane ModularForm ModularGroup CongruenceSubgroup Matrix.SpecialLinearGroup
open Foundations.LibGL2
open scoped MatrixGroups Modular ModularForm Real BigOperators ComplexConjugate

/-! ## 1. Definitions & Uniform Quantitative Coefficient Bounds on `{s | -1/4 < s.re}` -/

open Classical in
/-- The `n`-th cusp-`α` Fourier coefficient of the Hecke `s`-continued weight-`2` Poincaré series. -/
noncomputable def poincareWeight2CuspCoeff (q : ℕ) (χ : DirichletCharacter ℂ q) (α : SL(2, ℤ))
    (m : ℕ) (y : ℝ) (s : ℂ) (n : ℤ) : ℂ :=
  (if α ∈ Gamma0 q ∧ n = (q * m : ℤ) then
    conj (χ ((α 0 0 : ℤ) : ZMod q)) * ((y : ℂ) ^ s) * Complex.exp (-2 * π * (m : ℂ) * (y : ℂ))
  else 0) +
  (q : ℂ)⁻¹ * ((y : ℂ) ^ s) *
    ∑' c : ℕ+, (cuspedKloostermanSum q χ α (m : ℤ) n c.1 / ((c.1 : ℂ) ^ (2 + 2 * s))) *
      bruhatIntegralS y s ((m : ℝ) / (c.1 : ℝ) ^ 2) ((n : ℝ) / (q : ℝ))

/-- Hecke `s`-analytic continuation of `(poincareWeight2Fun q χ m · s ∣[2] α) z` to `Re(s) > -1/4`. -/
noncomputable def poincareWeight2CuspCont (q : ℕ) (χ : DirichletCharacter ℂ q) (α : SL(2, ℤ))
    (m : ℕ) (z : ℍ) (s : ℂ) : ℂ :=
  ∑' n : ℤ, poincareWeight2CuspCoeff q χ α m z.im s n *
    Complex.exp (2 * π * Complex.I * ((n : ℂ) / (q : ℂ)) * (z.re : ℂ))

/-- Hecke `s`-analytic continuation of `poincareWeight2Fun q χ m z s` to `Re(s) > -1/4`. -/
noncomputable def poincareWeight2Cont (q : ℕ) (χ : DirichletCharacter ℂ q)
    (m : ℕ) (z : ℍ) (s : ℂ) : ℂ :=
  poincareWeight2CuspCont q χ 1 m z s

private noncomputable def ibpConst1 (R : ℝ) : ℝ :=
  4 * (6 + 10 * R + 4 * R * (R + 1))

private noncomputable def ibpConst2 (R Amax y : ℝ) : ℝ :=
  4 * (2 * π * (6 + 10 * R + 4 * R * (R + 1)) + 4 * π * (2 + 2 * R) +
    (4 * π + 4 * π ^ 2 * Amax / y))

private lemma ibpConst1_nonneg {R : ℝ} (hR : 0 ≤ R) : 0 ≤ ibpConst1 R := by
  unfold ibpConst1; positivity

private lemma ibpConst2_nonneg {R Amax y : ℝ} (hR : 0 ≤ R) (hA : 0 ≤ Amax) (hy : 0 < y) :
    0 ≤ ibpConst2 R Amax y := by
  unfold ibpConst2; positivity

/-- Combined `A = 0` + remainder bound on `bruhatIntegralS y s A B` for `-1/4 ≤ s.re`
(uniform in `Im(s)`). -/
lemma norm_bruhatIntegralS_le_of_re_ge {y A Amax : ℝ} (hy : 0 < y) (hA0 : 0 ≤ A) (hA : A ≤ Amax)
    {s : ℂ} (hs : -(1 / 4 : ℝ) ≤ s.re) (B : ℝ) :
    ‖bruhatIntegralS y s A B‖ ≤
      6 * y ^ (-(1 + 2 * s.re)) + 8 * π * Amax * y ^ (-(2 + 2 * s.re)) := by
  have htri : ‖bruhatIntegralS y s A B‖ ≤
      ‖bruhatIntegralS y s 0 B‖ + ‖bruhatIntegralS y s A B - bruhatIntegralS y s 0 B‖ := by
    have := norm_add_le (bruhatIntegralS y s 0 B) (bruhatIntegralS y s A B - bruhatIntegralS y s 0 B)
    simpa [add_sub_cancel] using this
  have h1 := norm_bruhatIntegralS_zero_A_le hy hs B
  have h2 := norm_bruhatIntegralS_rem_le hy hA0 hs B
  calc ‖bruhatIntegralS y s A B‖
      ≤ 6 * y ^ (-(1 + 2 * s.re)) + 8 * π * A * y ^ (-(2 + 2 * s.re)) := htri.trans (add_le_add h1 h2)
    _ ≤ 6 * y ^ (-(1 + 2 * s.re)) + 8 * π * Amax * y ^ (-(2 + 2 * s.re)) := by
        gcongr

/-- Combined twice-IBP `O(B^{-2})` bound on `bruhatIntegralS y s A B` for `B ≠ 0`, `-1/4 ≤ s.re`, `‖s‖ ≤ R`. -/
lemma norm_bruhatIntegralS_ibp_le_of_re_ge {y R A Amax : ℝ} (hy : 0 < y) (hA0 : 0 ≤ A) (hA : A ≤ Amax)
    {s : ℂ} (hs : -(1 / 4 : ℝ) ≤ s.re) (hsR : ‖s‖ ≤ R) {B : ℝ} (hB : B ≠ 0) :
    ‖bruhatIntegralS y s A B‖ ≤
      (4 * π ^ 2 * B ^ 2)⁻¹ *
        (ibpConst1 R * y ^ (-(3 + 2 * s.re)) + Amax * ibpConst2 R Amax y * y ^ (-(4 + 2 * s.re))) := by
  have hR0 : 0 ≤ R := le_trans (norm_nonneg s) hsR
  have hAmax0 : 0 ≤ Amax := le_trans hA0 hA
  have htri : ‖bruhatIntegralS y s A B‖ ≤
      ‖bruhatIntegralS y s 0 B‖ + ‖bruhatIntegralS y s A B - bruhatIntegralS y s 0 B‖ := by
    have := norm_add_le (bruhatIntegralS y s 0 B) (bruhatIntegralS y s A B - bruhatIntegralS y s 0 B)
    simpa [add_sub_cancel] using this
  have h1 := norm_bruhatIntegralS_zero_A_ibp_le hy hs hsR hB
  have h2 := norm_bruhatIntegralS_rem_ibp_le hy hA0 hA hs hsR hB
  refine htri.trans ((add_le_add h1 h2).trans ?_)
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
  have hC2 : 0 ≤ ibpConst2 R Amax y := ibpConst2_nonneg hR0 hAmax0 hy
  have hrew : 4 * A * (2 * π * (6 + 10 * R + 4 * R * (R + 1)) + 4 * π * (2 + 2 * R) +
      (4 * π + 4 * π ^ 2 * Amax / y)) * y ^ (-(4 + 2 * s.re)) =
      A * ibpConst2 R Amax y * y ^ (-(4 + 2 * s.re)) := by unfold ibpConst2; ring
  rw [hrew]; gcongr

/-- Summability of `n ↦ (1 / n^2)` on `ℤ` (with `0 ↦ 1`). -/
private lemma summable_int_inv_sq :
    Summable fun n : ℤ => if n = 0 then (1 : ℝ) else ((n : ℝ) ^ 2)⁻¹ := by
  have hnat : Summable fun k : ℕ => ((k : ℝ) ^ 2)⁻¹ :=
    (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)
  have hfin : ∀ᶠ k : ℕ in cofinite, k ≠ 0 := by
    rw [Filter.eventually_cofinite]; exact (Set.finite_singleton 0).subset fun k hk => by simpa using hk
  refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
  · refine Summable.congr_cofinite hnat ?_
    filter_upwards [hfin] with k hk; simp [hk]
  · refine Summable.congr_cofinite hnat ?_
    filter_upwards [hfin] with k hk; simp [hk]

/-- Uniform `c`-term bound for `poincareWeight2CuspCoeff` on `{s | σ ≤ s.re ∧ ‖s‖ ≤ R}` (`-1/4 < σ`). -/
private lemma norm_cusp_c_term_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (α : SL(2, ℤ))
    {m : ℕ} (hm : 1 ≤ m) {y σ R : ℝ} (hy : 0 < y) (hσ : -(1 / 4 : ℝ) < σ)
    {s : ℂ} (hsσ : σ ≤ s.re) (hsR : ‖s‖ ≤ R) (n : ℤ) (c : ℕ+) :
    let factor : ℝ :=
      if n = 0 then 6 * y ^ (-(1 + 2 * s.re)) + 8 * π * (m : ℝ) * y ^ (-(2 + 2 * s.re))
      else (4 * π ^ 2 * ((n : ℝ) / (q : ℝ)) ^ 2)⁻¹ *
        (ibpConst1 R * y ^ (-(3 + 2 * s.re)) + (m : ℝ) * ibpConst2 R (m : ℝ) y * y ^ (-(4 + 2 * s.re)))
    ‖(cuspedKloostermanSum q χ α (m : ℤ) n c.1 / ((c.1 : ℂ) ^ (2 + 2 * s))) *
        bruhatIntegralS y s ((m : ℝ) / (c.1 : ℝ) ^ 2) ((n : ℝ) / (q : ℝ))‖ ≤
      ((q : ℝ) ^ 3 * (m : ℝ) ^ 2 * factor) *
        (((Nat.divisors c.1).card : ℝ) * (c.1 : ℝ) ^ (-(3 / 2 + 2 * σ))) := by
  intro factor
  have hc_pos : (0 : ℝ) < (c.1 : ℝ) := Nat.cast_pos.mpr c.2
  have hc1 : (1 : ℝ) ≤ (c.1 : ℝ) := by exact_mod_cast c.2
  have hA0 : (0 : ℝ) ≤ (m : ℝ) / (c.1 : ℝ) ^ 2 := by positivity
  have hAm : (m : ℝ) / (c.1 : ℝ) ^ 2 ≤ (m : ℝ) :=
    div_le_self (Nat.cast_nonneg m) (by nlinarith)
  have hW := cuspedKloostermanSum_weil_bound χ α hm n c.2.ne'
  have hpow_c : Real.sqrt (c.1 : ℝ) / (c.1 : ℝ) ^ (2 + 2 * s.re) ≤ (c.1 : ℝ) ^ (-(3 / 2 + 2 * σ)) := by
    rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hc_pos.le, ← Real.rpow_add hc_pos]
    refine Real.rpow_le_rpow_of_exponent_le hc1 ?_; linarith
  have hS_bd : ‖cuspedKloostermanSum q χ α (m : ℤ) n c.1 / ((c.1 : ℂ) ^ (2 + 2 * s))‖ ≤
      (q : ℝ) ^ 3 * (m : ℝ) ^ 2 * (((Nat.divisors c.1).card : ℝ) * (c.1 : ℝ) ^ (-(3 / 2 + 2 * σ))) := by
    rw [norm_div, show (c.1 : ℂ) = ((c.1 : ℝ) : ℂ) by norm_cast,
      Complex.norm_cpow_eq_rpow_re_of_pos hc_pos, show (2 + 2 * s).re = 2 + 2 * s.re by simp]
    calc ‖cuspedKloostermanSum q χ α (m : ℤ) n c.1‖ / (c.1 : ℝ) ^ (2 + 2 * s.re)
        ≤ ((q : ℝ) ^ 3 * (m : ℝ) ^ 2 * ((Nat.divisors c.1).card : ℝ) * Real.sqrt (c.1 : ℝ)) /
            (c.1 : ℝ) ^ (2 + 2 * s.re) := div_le_div_of_nonneg_right hW (by positivity)
      _ = (q : ℝ) ^ 3 * (m : ℝ) ^ 2 * (((Nat.divisors c.1).card : ℝ) *
            (Real.sqrt (c.1 : ℝ) / (c.1 : ℝ) ^ (2 + 2 * s.re))) := by ring
      _ ≤ _ := by gcongr
  have hI_bd : ‖bruhatIntegralS y s ((m : ℝ) / (c.1 : ℝ) ^ 2) ((n : ℝ) / (q : ℝ))‖ ≤ factor := by
    by_cases hn : n = 0
    · simp only [factor, hn, ↓reduceIte]
      exact norm_bruhatIntegralS_le_of_re_ge hy hA0 hAm (by linarith) _
    · simp only [factor, hn, ↓reduceIte]
      have hB : (n : ℝ) / (q : ℝ) ≠ 0 :=
        div_ne_zero (Int.cast_ne_zero.mpr hn) (Nat.cast_ne_zero.mpr (NeZero.ne q))
      exact norm_bruhatIntegralS_ibp_le_of_re_ge hy hA0 hAm (by linarith) hsR hB
  rw [norm_mul]
  calc ‖cuspedKloostermanSum q χ α (m : ℤ) n c.1 / ((c.1 : ℂ) ^ (2 + 2 * s))‖ *
        ‖bruhatIntegralS y s ((m : ℝ) / (c.1 : ℝ) ^ 2) ((n : ℝ) / (q : ℝ))‖
      ≤ ((q : ℝ) ^ 3 * (m : ℝ) ^ 2 * (((Nat.divisors c.1).card : ℝ) * (c.1 : ℝ) ^ (-(3 / 2 + 2 * σ)))) * factor :=
        mul_le_mul hS_bd hI_bd (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Uniform bound on `y^a` for `a ∈ [a_min, a_max]` (`y > 0`): `y^a ≤ max (y^a_min) (y^a_max)`. -/
private lemma rpow_le_max_endpoints {y a a_min a_max : ℝ} (hy : 0 < y) (h1 : a_min ≤ a) (h2 : a ≤ a_max) :
    y ^ a ≤ max (y ^ a_min) (y ^ a_max) := by
  rcases le_or_gt 1 y with hy1 | hy1
  · exact (Real.rpow_le_rpow_of_exponent_le hy1 h2).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_exponent_ge hy hy1.le h1).trans (le_max_left _ _)

/-! ## 2. Holomorphicity on `{s : ℂ | -1/4 < s.re}` & Uniform Bounds -/

private lemma differentiableOn_cpow_const {a : ℝ} (ha : 0 < a) (k : ℂ → ℂ)
    (hk : DifferentiableOn ℂ k {s : ℂ | -(1 / 4 : ℝ) < s.re}) :
    DifferentiableOn ℂ (fun s => (a : ℂ) ^ k s) {s : ℂ | -(1 / 4 : ℝ) < s.re} := by
  have heq : (fun s => (a : ℂ) ^ k s) = fun s => Complex.exp (Complex.log (a : ℂ) * k s) := by
    ext s; exact Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') (k s)
  rw [heq]; exact ((differentiableOn_const _).mul hk).cexp

/-- **Holomorphicity of each cusp-`α` Fourier coefficient `s ↦ poincareWeight2CuspCoeff q χ α m y s n`
on `{s : ℂ | -1/4 < s.re}`:** -/
theorem differentiableOn_poincareWeight2CuspCoeff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (α : SL(2, ℤ)) {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y) (n : ℤ) :
    DifferentiableOn ℂ (fun s => poincareWeight2CuspCoeff q χ α m y s n)
      {s : ℂ | -(1 / 4 : ℝ) < s.re} := by
  have hopen : IsOpen {s : ℂ | -(1 / 4 : ℝ) < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hys : DifferentiableOn ℂ (fun s : ℂ => (y : ℂ) ^ s) {s : ℂ | -(1 / 4 : ℝ) < s.re} :=
    differentiableOn_cpow_const hy _ differentiableOn_id
  -- Holomorphicity of the `c`-series via local uniform convergence on compacta `K ⊆ {s | -1/4 < s.re}`.
  have hsum_diff : DifferentiableOn ℂ (fun s : ℂ =>
      ∑' c : ℕ+, (cuspedKloostermanSum q χ α (m : ℤ) n c.1 / ((c.1 : ℂ) ^ (2 + 2 * s))) *
        bruhatIntegralS y s ((m : ℝ) / (c.1 : ℝ) ^ 2) ((n : ℝ) / (q : ℝ)))
      {s : ℂ | -(1 / 4 : ℝ) < s.re} := by
    have htlu : TendstoLocallyUniformlyOn
        (fun (F : Finset ℕ+) (s : ℂ) =>
          ∑ c ∈ F, (cuspedKloostermanSum q χ α (m : ℤ) n c.1 / ((c.1 : ℂ) ^ (2 + 2 * s))) *
            bruhatIntegralS y s ((m : ℝ) / (c.1 : ℝ) ^ 2) ((n : ℝ) / (q : ℝ)))
        (fun s : ℂ =>
          ∑' c : ℕ+, (cuspedKloostermanSum q χ α (m : ℤ) n c.1 / ((c.1 : ℂ) ^ (2 + 2 * s))) *
            bruhatIntegralS y s ((m : ℝ) / (c.1 : ℝ) ^ 2) ((n : ℝ) / (q : ℝ)))
        atTop {s : ℂ | -(1 / 4 : ℝ) < s.re} := by
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hopen]
      intro K hKsub hK
      by_cases hKne : K.Nonempty
      · obtain ⟨smin, hsminK, hsmin⟩ := hK.exists_isMinOn hKne Complex.continuous_re.continuousOn
        obtain ⟨smax, _, hsmax⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
        let σ : ℝ := smin.re
        let R : ℝ := ‖smax‖
        have hσ : -(1 / 4 : ℝ) < σ := hKsub hsminK
        have hR0 : 0 ≤ R := norm_nonneg _
        let Y1 : ℝ := max (y ^ (-(1 + 2 * R))) (y ^ (-(1 + 2 * σ)))
        let Y2 : ℝ := max (y ^ (-(2 + 2 * R))) (y ^ (-(2 + 2 * σ)))
        let M : ℝ := (q : ℝ) ^ 3 * (m : ℝ) ^ 2 * (6 * Y1 + 8 * π * (m : ℝ) * Y2)
        have hdom : Summable fun c : ℕ+ =>
            M * (((Nat.divisors c.1).card : ℝ) * (c.1 : ℝ) ^ (-(3 / 2 + 2 * σ))) :=
          (summable_divisors_rpow (by linarith : (1 : ℝ) < 3 / 2 + 2 * σ)).mul_left M
        refine tendstoUniformlyOn_tsum hdom fun c s hsK => ?_
        have hsσ : σ ≤ s.re := hsmin hsK
        have hsR : ‖s‖ ≤ R := hsmax hsK
        have hsre_le : s.re ≤ R := (Complex.re_le_norm s).trans hsR
        have hS_bd : ‖cuspedKloostermanSum q χ α (m : ℤ) n c.1 / ((c.1 : ℂ) ^ (2 + 2 * s))‖ ≤
            (q : ℝ) ^ 3 * (m : ℝ) ^ 2 * (((Nat.divisors c.1).card : ℝ) * (c.1 : ℝ) ^ (-(3 / 2 + 2 * σ))) := by
          have hc_pos : (0 : ℝ) < (c.1 : ℝ) := Nat.cast_pos.mpr c.2
          have hW := cuspedKloostermanSum_weil_bound χ α hm n c.2.ne'
          rw [norm_div, show (c.1 : ℂ) = ((c.1 : ℝ) : ℂ) by norm_cast,
            Complex.norm_cpow_eq_rpow_re_of_pos hc_pos, show (2 + 2 * s).re = 2 + 2 * s.re by simp]
          have hpow_c : Real.sqrt (c.1 : ℝ) / (c.1 : ℝ) ^ (2 + 2 * s.re) ≤ (c.1 : ℝ) ^ (-(3 / 2 + 2 * σ)) := by
            rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hc_pos.le, ← Real.rpow_add hc_pos]
            refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast c.2) ?_; linarith
          calc ‖cuspedKloostermanSum q χ α (m : ℤ) n c.1‖ / (c.1 : ℝ) ^ (2 + 2 * s.re)
              ≤ ((q : ℝ) ^ 3 * (m : ℝ) ^ 2 * ((Nat.divisors c.1).card : ℝ) * Real.sqrt (c.1 : ℝ)) /
                  (c.1 : ℝ) ^ (2 + 2 * s.re) := div_le_div_of_nonneg_right hW (by positivity)
            _ = (q : ℝ) ^ 3 * (m : ℝ) ^ 2 * (((Nat.divisors c.1).card : ℝ) *
                  (Real.sqrt (c.1 : ℝ) / (c.1 : ℝ) ^ (2 + 2 * s.re))) := by ring
            _ ≤ _ := by gcongr
        have hI_bd : ‖bruhatIntegralS y s ((m : ℝ) / (c.1 : ℝ) ^ 2) ((n : ℝ) / (q : ℝ))‖ ≤
            6 * Y1 + 8 * π * (m : ℝ) * Y2 := by
          have hAm : (m : ℝ) / (c.1 : ℝ) ^ 2 ≤ (m : ℝ) := by
            have hc1 : (1 : ℝ) ≤ (c.1 : ℝ) := by exact_mod_cast c.2
            exact div_le_self (Nat.cast_nonneg m) (by nlinarith)
          refine (norm_bruhatIntegralS_le_of_re_ge hy (by positivity) hAm (by linarith) _).trans ?_
          have hy1 := rpow_le_max_endpoints hy (a := -(1 + 2 * s.re)) (a_min := -(1 + 2 * R))
            (a_max := -(1 + 2 * σ)) (by linarith) (by linarith)
          have hy2 := rpow_le_max_endpoints hy (a := -(2 + 2 * s.re)) (a_min := -(2 + 2 * R))
            (a_max := -(2 + 2 * σ)) (by linarith) (by linarith)
          gcongr
        rw [norm_mul]
        calc _ ≤ ((q : ℝ) ^ 3 * (m : ℝ) ^ 2 * (((Nat.divisors c.1).card : ℝ) * (c.1 : ℝ) ^ (-(3 / 2 + 2 * σ)))) *
              (6 * Y1 + 8 * π * (m : ℝ) * Y2) := mul_le_mul hS_bd hI_bd (norm_nonneg _) (by positivity)
          _ = _ := by simp only [M]; ring
      · rw [Set.not_nonempty_iff_eq_empty] at hKne; subst hKne
        exact tendstoUniformlyOn_empty
    refine htlu.differentiableOn (Filter.Eventually.of_forall fun F => ?_) hopen
    refine DifferentiableOn.fun_sum fun c _ => ?_
    have hc_pos : (0 : ℝ) < (c.1 : ℝ) := Nat.cast_pos.mpr c.2
    have hc_diff : DifferentiableOn ℂ (fun s : ℂ => ((c.1 : ℂ) ^ (2 + 2 * s))) {s : ℂ | -(1 / 4 : ℝ) < s.re} := by
      simpa using differentiableOn_cpow_const hc_pos (fun s => 2 + 2 * s)
        ((differentiableOn_const _).add ((differentiableOn_const _).mul differentiableOn_id))
    have hc_ne : ∀ s ∈ {s : ℂ | -(1 / 4 : ℝ) < s.re}, (c.1 : ℂ) ^ (2 + 2 * s) ≠ 0 := fun s _ => by
      rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr c.2.ne')]; exact Complex.exp_ne_zero _
    have hI_diff : DifferentiableOn ℂ (fun s => bruhatIntegralS y s ((m : ℝ) / (c.1 : ℝ) ^ 2) ((n : ℝ) / (q : ℝ)))
        {s : ℂ | -(1 / 4 : ℝ) < s.re} :=
      (differentiableOn_bruhatIntegralS hy (by positivity) _).mono fun s hs => by
        simp only [Set.mem_ofPred_eq] at hs ⊢; linarith
    exact ((differentiableOn_const _).div hc_diff hc_ne).mul hI_diff
  unfold poincareWeight2CuspCoeff
  refine DifferentiableOn.add ?_ (((differentiableOn_const _).mul hys).mul hsum_diff)
  classical
  split_ifs
  · exact ((differentiableOn_const _).mul hys).mul (differentiableOn_const _)
  · exact differentiableOn_const 0

/-- Uniform-in-`s` `O((1 + n²)^{-1})` bound on `poincareWeight2CuspCoeff q χ α m y s n` for
`σ ≤ s.re` (`-1/4 < σ`) and `‖s‖ ≤ R`. -/
lemma norm_poincareWeight2CuspCoeff_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (α : SL(2, ℤ)) {m : ℕ} (hm : 1 ≤ m) {y σ R : ℝ} (hy : 0 < y) (hσ : -(1 / 4 : ℝ) < σ)
    {s : ℂ} (hsσ : σ ≤ s.re) (hsR : ‖s‖ ≤ R) (n : ℤ) :
    let Dσ : ℝ := ∑' c : ℕ+, ((Nat.divisors c.1).card : ℝ) * (c.1 : ℝ) ^ (-(3 / 2 + 2 * σ))
    let Y0 : ℝ := y ^ s.re * (6 * y ^ (-(1 + 2 * s.re)) + 8 * π * (m : ℝ) * y ^ (-(2 + 2 * s.re)))
    let Y1 : ℝ := y ^ s.re * (ibpConst1 R * y ^ (-(3 + 2 * s.re)) +
        (m : ℝ) * ibpConst2 R (m : ℝ) y * y ^ (-(4 + 2 * s.re)))
    ‖poincareWeight2CuspCoeff q χ α m y s n‖ ≤
      (if n = (q * m : ℤ) then y ^ s.re * Real.exp (-2 * π * (m : ℝ) * y) else 0) +
      ((q : ℝ) ^ 2 * (m : ℝ) ^ 2 * Dσ) *
        (if n = 0 then Y0 else (q : ℝ) ^ 2 / (4 * π ^ 2) * Y1 * ((n : ℝ) ^ 2)⁻¹) := by
  intro Dσ Y0 Y1
  have hR0 : 0 ≤ R := le_trans (norm_nonneg s) hsR
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hdiv_sum : Summable fun c : ℕ+ => ((Nat.divisors c.1).card : ℝ) * (c.1 : ℝ) ^ (-(3 / 2 + 2 * σ)) :=
    summable_divisors_rpow (by linarith : (1 : ℝ) < 3 / 2 + 2 * σ)
  have hDσ_nn : 0 ≤ Dσ := tsum_nonneg fun c => by positivity
  unfold poincareWeight2CuspCoeff
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · classical
    split_ifs with h1 h2 h2
    · rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_cpow_eq_rpow_re_of_pos hy, Complex.norm_exp]
      have hre : (-2 * π * (m : ℂ) * (y : ℂ)).re = -2 * π * (m : ℝ) * y := by simp
      rw [hre]
      have hχ := χ.norm_le_one ((α 0 0 : ℤ) : ZMod q)
      calc ‖χ ((α 0 0 : ℤ) : ZMod q)‖ * y ^ s.re * Real.exp (-2 * π * (m : ℝ) * y)
          ≤ 1 * y ^ s.re * Real.exp (-2 * π * (m : ℝ) * y) := by gcongr
        _ = _ := by ring
    · exact absurd h1.2 h2
    · rw [norm_zero]; exact mul_nonneg (Real.rpow_nonneg hy.le _) (Real.exp_pos _).le
    · simp
  · rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hy]
    let factor : ℝ :=
      if n = 0 then 6 * y ^ (-(1 + 2 * s.re)) + 8 * π * (m : ℝ) * y ^ (-(2 + 2 * s.re))
      else (4 * π ^ 2 * ((n : ℝ) / (q : ℝ)) ^ 2)⁻¹ *
        (ibpConst1 R * y ^ (-(3 + 2 * s.re)) + (m : ℝ) * ibpConst2 R (m : ℝ) y * y ^ (-(4 + 2 * s.re)))
    have hfac_nn : 0 ≤ factor := by
      by_cases hn : n = 0
      · simp only [factor, hn, ↓reduceIte]; positivity
      · simp only [factor, hn, ↓reduceIte]
        have := ibpConst1_nonneg hR0; have := ibpConst2_nonneg hR0 (Nat.cast_nonneg m) hy; positivity
    have htsum_bd : ‖∑' c : ℕ+, (cuspedKloostermanSum q χ α (m : ℤ) n c.1 / ((c.1 : ℂ) ^ (2 + 2 * s))) *
          bruhatIntegralS y s ((m : ℝ) / (c.1 : ℝ) ^ 2) ((n : ℝ) / (q : ℝ))‖ ≤
        ((q : ℝ) ^ 3 * (m : ℝ) ^ 2 * factor) * Dσ := by
      have hdom := hdiv_sum.mul_left ((q : ℝ) ^ 3 * (m : ℝ) ^ 2 * factor)
      calc _ ≤ ∑' c : ℕ+, ‖(cuspedKloostermanSum q χ α (m : ℤ) n c.1 / ((c.1 : ℂ) ^ (2 + 2 * s))) *
              bruhatIntegralS y s ((m : ℝ) / (c.1 : ℝ) ^ 2) ((n : ℝ) / (q : ℝ))‖ := norm_tsum_le_tsum_norm
              (Summable.of_norm_bounded hdom fun c => norm_cusp_c_term_le χ α hm hy hσ hsσ hsR n c).norm
        _ ≤ ∑' c : ℕ+, ((q : ℝ) ^ 3 * (m : ℝ) ^ 2 * factor) *
              (((Nat.divisors c.1).card : ℝ) * (c.1 : ℝ) ^ (-(3 / 2 + 2 * σ))) :=
            (Summable.of_norm_bounded hdom fun c => norm_cusp_c_term_le χ α hm hy hσ hsσ hsR n c).norm.tsum_le_tsum
              (fun c => norm_cusp_c_term_le χ α hm hy hσ hsσ hsR n c) hdom
        _ = ((q : ℝ) ^ 3 * (m : ℝ) ^ 2 * factor) * Dσ := tsum_mul_left
    calc (q : ℝ)⁻¹ * y ^ s.re * ‖∑' c : ℕ+, _‖
        ≤ (q : ℝ)⁻¹ * y ^ s.re * (((q : ℝ) ^ 3 * (m : ℝ) ^ 2 * factor) * Dσ) := by gcongr
      _ = ((q : ℝ) ^ 2 * (m : ℝ) ^ 2 * Dσ) * (y ^ s.re * factor) := by field_simp [hq_pos.ne']
      _ = ((q : ℝ) ^ 2 * (m : ℝ) ^ 2 * Dσ) *
            (if n = 0 then Y0 else (q : ℝ) ^ 2 / (4 * π ^ 2) * Y1 * ((n : ℝ) ^ 2)⁻¹) := by
          congr 1
          by_cases hn : n = 0
          · simp only [factor, Y0, hn, ↓reduceIte]
          · simp only [factor, Y1, hn, ↓reduceIte]
            have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
            field_simp [hq_pos.ne', hnR, Real.pi_ne_zero]

lemma summable_poincareWeight2CuspCoeff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (α : SL(2, ℤ)) {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y) {s : ℂ} (hs : -(1 / 4 : ℝ) < s.re) :
    Summable fun n : ℤ => poincareWeight2CuspCoeff q χ α m y s n := by
  let σ : ℝ := s.re
  let R : ℝ := ‖s‖
  let Dσ : ℝ := ∑' c : ℕ+, ((Nat.divisors c.1).card : ℝ) * (c.1 : ℝ) ^ (-(3 / 2 + 2 * σ))
  let Y0 : ℝ := y ^ s.re * (6 * y ^ (-(1 + 2 * s.re)) + 8 * π * (m : ℝ) * y ^ (-(2 + 2 * s.re)))
  let Y1 : ℝ := y ^ s.re * (ibpConst1 R * y ^ (-(3 + 2 * s.re)) +
      (m : ℝ) * ibpConst2 R (m : ℝ) y * y ^ (-(4 + 2 * s.re)))
  let C : ℝ := ((q : ℝ) ^ 2 * (m : ℝ) ^ 2 * Dσ) * max Y0 ((q : ℝ) ^ 2 / (4 * π ^ 2) * Y1)
  have hdom1 : Summable fun n : ℤ => if n = (q * m : ℤ) then y ^ s.re * Real.exp (-2 * π * (m : ℝ) * y) else 0 :=
    summable_of_ne_finset_zero (s := {(q * m : ℤ)}) fun n hn => by simp [Finset.mem_singleton.not.mp hn]
  have hdom2 : Summable fun n : ℤ => C * (if n = 0 then (1 : ℝ) else ((n : ℝ) ^ 2)⁻¹) :=
    summable_int_inv_sq.mul_left C
  refine Summable.of_norm_bounded (hdom1.add hdom2) fun n => ?_
  refine (norm_poincareWeight2CuspCoeff_le χ α hm hy hs le_rfl le_rfl n).trans (add_le_add le_rfl ?_)
  have hDσ_nn : 0 ≤ Dσ := tsum_nonneg fun c => by positivity
  by_cases hn : n = 0
  · simp only [hn, ↓reduceIte, mul_one, C]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  · simp only [hn, ↓reduceIte, C]
    have hle : (q : ℝ) ^ 2 / (4 * π ^ 2) * Y1 ≤ max Y0 ((q : ℝ) ^ 2 / (4 * π ^ 2) * Y1) := le_max_right _ _
    have hnn : 0 ≤ ((q : ℝ) ^ 2 * (m : ℝ) ^ 2 * Dσ) * ((n : ℝ) ^ 2)⁻¹ := by positivity
    calc ((q : ℝ) ^ 2 * (m : ℝ) ^ 2 * Dσ) * ((q : ℝ) ^ 2 / (4 * π ^ 2) * Y1 * ((n : ℝ) ^ 2)⁻¹)
        = (((q : ℝ) ^ 2 * (m : ℝ) ^ 2 * Dσ) * ((n : ℝ) ^ 2)⁻¹) * ((q : ℝ) ^ 2 / (4 * π ^ 2) * Y1) := by ring
      _ ≤ (((q : ℝ) ^ 2 * (m : ℝ) ^ 2 * Dσ) * ((n : ℝ) ^ 2)⁻¹) * max Y0 ((q : ℝ) ^ 2 / (4 * π ^ 2) * Y1) :=
          mul_le_mul_of_nonneg_left hle hnn
      _ = _ := by ring

/-- **Holomorphicity of `s ↦ poincareWeight2CuspCont q χ α m z s` on `{s : ℂ | -1/4 < s.re}`:** -/
theorem differentiableOn_poincareWeight2CuspCont {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (α : SL(2, ℤ)) {m : ℕ} (hm : 1 ≤ m) (z : ℍ) :
    DifferentiableOn ℂ (fun s => poincareWeight2CuspCont q χ α m z s)
      {s : ℂ | -(1 / 4 : ℝ) < s.re} := by
  have hopen : IsOpen {s : ℂ | -(1 / 4 : ℝ) < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have htlu : TendstoLocallyUniformlyOn
      (fun (F : Finset ℤ) (s : ℂ) =>
        ∑ n ∈ F, poincareWeight2CuspCoeff q χ α m z.im s n *
          Complex.exp (2 * π * Complex.I * ((n : ℂ) / (q : ℂ)) * (z.re : ℂ)))
      (fun s : ℂ => poincareWeight2CuspCont q χ α m z s) atTop {s : ℂ | -(1 / 4 : ℝ) < s.re} := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hopen]
    intro K hKsub hK
    by_cases hKne : K.Nonempty
    · obtain ⟨smin, hsminK, hsmin⟩ := hK.exists_isMinOn hKne Complex.continuous_re.continuousOn
      obtain ⟨smax, _, hsmax⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
      let σ : ℝ := smin.re
      let R : ℝ := ‖smax‖
      have hσ : -(1 / 4 : ℝ) < σ := hKsub hsminK
      have hR0 : 0 ≤ R := norm_nonneg _
      have hy : 0 < z.im := z.im_pos
      let Dσ : ℝ := ∑' c : ℕ+, ((Nat.divisors c.1).card : ℝ) * (c.1 : ℝ) ^ (-(3 / 2 + 2 * σ))
      have hDσ_nn : 0 ≤ Dσ := tsum_nonneg fun c => by positivity
      let Ys : ℝ := max (z.im ^ σ) (z.im ^ R)
      let Y0m : ℝ := Ys * (6 * max (z.im ^ (-(1 + 2 * R))) (z.im ^ (-(1 + 2 * σ))) +
          8 * π * (m : ℝ) * max (z.im ^ (-(2 + 2 * R))) (z.im ^ (-(2 + 2 * σ))))
      let Y1m : ℝ := Ys * (ibpConst1 R * max (z.im ^ (-(3 + 2 * R))) (z.im ^ (-(3 + 2 * σ))) +
          (m : ℝ) * ibpConst2 R (m : ℝ) z.im * max (z.im ^ (-(4 + 2 * R))) (z.im ^ (-(4 + 2 * σ))))
      let C : ℝ := ((q : ℝ) ^ 2 * (m : ℝ) ^ 2 * Dσ) * max Y0m ((q : ℝ) ^ 2 / (4 * π ^ 2) * Y1m)
      have hdom1 : Summable fun n : ℤ => if n = (q * m : ℤ) then Ys * Real.exp (-2 * π * (m : ℝ) * z.im) else 0 :=
        summable_of_ne_finset_zero (s := {(q * m : ℤ)}) fun n hn => by simp [Finset.mem_singleton.not.mp hn]
      have hdom2 : Summable fun n : ℤ => C * (if n = 0 then (1 : ℝ) else ((n : ℝ) ^ 2)⁻¹) :=
        summable_int_inv_sq.mul_left C
      refine tendstoUniformlyOn_tsum (hdom1.add hdom2) fun n s hsK => ?_
      have hsσ : σ ≤ s.re := hsmin hsK
      have hsR : ‖s‖ ≤ R := hsmax hsK
      have hsre_le : s.re ≤ R := (Complex.re_le_norm s).trans hsR
      have hnorm_e : ‖Complex.exp (2 * π * Complex.I * ((n : ℂ) / (q : ℂ)) * (z.re : ℂ))‖ = 1 := by
        rw [show 2 * π * Complex.I * ((n : ℂ) / (q : ℂ)) * (z.re : ℂ) =
          (((2 * π * ((n : ℝ) / (q : ℝ)) * z.re : ℝ) : ℂ) * Complex.I) by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hnorm_e, mul_one]
      have hys_le : z.im ^ s.re ≤ Ys := rpow_le_max_endpoints hy hsσ hsre_le
      have hY0_le : z.im ^ s.re * (6 * z.im ^ (-(1 + 2 * s.re)) + 8 * π * (m : ℝ) * z.im ^ (-(2 + 2 * s.re))) ≤ Y0m := by
        have h1 := rpow_le_max_endpoints hy (a := -(1 + 2 * s.re)) (a_min := -(1 + 2 * R)) (a_max := -(1 + 2 * σ)) (by linarith) (by linarith)
        have h2 := rpow_le_max_endpoints hy (a := -(2 + 2 * s.re)) (a_min := -(2 + 2 * R)) (a_max := -(2 + 2 * σ)) (by linarith) (by linarith)
        dsimp only [Y0m]; gcongr
      have hY1_le : z.im ^ s.re * (ibpConst1 R * z.im ^ (-(3 + 2 * s.re)) +
          (m : ℝ) * ibpConst2 R (m : ℝ) z.im * z.im ^ (-(4 + 2 * s.re))) ≤ Y1m := by
        have h3 := rpow_le_max_endpoints hy (a := -(3 + 2 * s.re)) (a_min := -(3 + 2 * R)) (a_max := -(3 + 2 * σ)) (by linarith) (by linarith)
        have h4 := rpow_le_max_endpoints hy (a := -(4 + 2 * s.re)) (a_min := -(4 + 2 * R)) (a_max := -(4 + 2 * σ)) (by linarith) (by linarith)
        have := ibpConst1_nonneg hR0; have := ibpConst2_nonneg hR0 (Nat.cast_nonneg m) hy
        dsimp only [Y1m]; gcongr
      refine (norm_poincareWeight2CuspCoeff_le χ α hm hy hσ hsσ hsR n).trans (add_le_add ?_ ?_)
      · split_ifs; gcongr; exact le_rfl
      · by_cases hn : n = 0
        · simp only [hn, ↓reduceIte, mul_one, C]
          exact mul_le_mul_of_nonneg_left (hY0_le.trans (le_max_left _ _)) (by positivity)
        · simp only [hn, ↓reduceIte, C]
          have hle : (q : ℝ) ^ 2 / (4 * π ^ 2) * (z.im ^ s.re * (ibpConst1 R * z.im ^ (-(3 + 2 * s.re)) +
              (m : ℝ) * ibpConst2 R (m : ℝ) z.im * z.im ^ (-(4 + 2 * s.re)))) ≤
              max Y0m ((q : ℝ) ^ 2 / (4 * π ^ 2) * Y1m) :=
            (mul_le_mul_of_nonneg_left hY1_le (by positivity)).trans (le_max_right _ _)
          have hnn : 0 ≤ ((q : ℝ) ^ 2 * (m : ℝ) ^ 2 * Dσ) * ((n : ℝ) ^ 2)⁻¹ := by positivity
          calc ((q : ℝ) ^ 2 * (m : ℝ) ^ 2 * Dσ) * ((q : ℝ) ^ 2 / (4 * π ^ 2) * _ * ((n : ℝ) ^ 2)⁻¹)
              = (((q : ℝ) ^ 2 * (m : ℝ) ^ 2 * Dσ) * ((n : ℝ) ^ 2)⁻¹) * ((q : ℝ) ^ 2 / (4 * π ^ 2) * _) := by ring
            _ ≤ (((q : ℝ) ^ 2 * (m : ℝ) ^ 2 * Dσ) * ((n : ℝ) ^ 2)⁻¹) * max Y0m ((q : ℝ) ^ 2 / (4 * π ^ 2) * Y1m) :=
                mul_le_mul_of_nonneg_left hle hnn
            _ = _ := by ring
    · rw [Set.not_nonempty_iff_eq_empty] at hKne; subst hKne; exact tendstoUniformlyOn_empty
  refine htlu.differentiableOn (Filter.Eventually.of_forall fun F => ?_) hopen
  exact DifferentiableOn.fun_sum fun n _ =>
    (differentiableOn_poincareWeight2CuspCoeff χ α hm z.im_pos n).mul (differentiableOn_const _)

/-! ## 3. Agreement on `Re(s) > 0`, Identity Theorem Slash Invariance & Uniform Bound on `Im(z) ≥ 1/2` -/

/-- **Fourier Inversion Agreement on `0 < s.re`:**
For every `q ≥ 1`, even `χ`, `m ≥ 1`, `α ∈ SL(2, ℤ)`, `z : ℍ`, and `0 < s.re`:
`poincareWeight2CuspCont q χ α m z s = ((fun w => poincareWeight2Fun q χ m w s) ∣[2] α) z`. -/
theorem poincareWeight2CuspCont_eq_slash_of_re_pos {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ (-1) = 1) {m : ℕ} (hm : 1 ≤ m) (α : SL(2, ℤ)) (z : ℍ) {s : ℂ} (hs : 0 < s.re) :
    poincareWeight2CuspCont q χ α m z s =
      ((fun w => poincareWeight2Fun q χ m w s) ∣[(2 : ℤ)] α) z := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have : Fact ((0 : ℝ) < (q : ℝ)) := ⟨hq_pos⟩
  let zf : ℝ → ℍ := fun x => ⟨(x : ℂ) + (z.im : ℂ) * Complex.I, by simp [z.im_pos]⟩
  have hzf_cont : Continuous zf :=
    continuous_induced_rng.mpr (Complex.continuous_ofReal.add continuous_const)
  let g : ℝ → ℂ := fun x => ((fun w => poincareWeight2Fun q χ m w s) ∣[(2 : ℤ)] α) (zf x)
  have hg_cont : Continuous g := (continuous_poincareWeight2Fun_slash q χ m α hs).comp hzf_cont
  have hg_per : Function.Periodic g (q : ℝ) := poincareWeight2Fun_cusp_periodic hχ m α z.im_pos hs
  let f : C(AddCircle (q : ℝ), ℂ) := ⟨hg_per.lift, hg_cont.quotient_liftOn' _⟩
  have hf_coeff : ∀ n : ℤ, fourierCoeff f n = poincareWeight2CuspCoeff q χ α m z.im s n := fun n => by
    rw [fourierCoeff_eq_intervalIntegral f n 0, zero_add, intervalIntegral.integral_of_le hq_pos.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Ico_eq_integral_Ioo,
      one_div, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
    have hfun : ∀ x : ℝ, fourier (-n) (x : AddCircle (q : ℝ)) • f (x : AddCircle (q : ℝ)) =
        Complex.exp (-2 * π * Complex.I * ((n : ℂ) / (q : ℂ)) * (x : ℂ)) * g x := fun x => by
      rw [smul_eq_mul, fourier_coe_apply]
      have hlift : f (x : AddCircle (q : ℝ)) = g x := hg_per.lift_coe x
      rw [hlift]; congr 2; push_cast; ring
    simp_rw [hfun]
    exact poincareWeight2Fun_cusp_fourierCoeff hχ m α n z.im_pos hs
  have hsum : Summable (fourierCoeff f) :=
    (summable_poincareWeight2CuspCoeff χ α hm z.im_pos (by linarith)).congr fun n => (hf_coeff n).symm
  have hpt := has_pointwise_sum_fourier_series_of_summable hsum (z.re : AddCircle (q : ℝ))
  have heval : f (z.re : AddCircle (q : ℝ)) = ((fun w => poincareWeight2Fun q χ m w s) ∣[(2 : ℤ)] α) z := by
    rw [show f (z.re : AddCircle (q : ℝ)) = g z.re from hg_per.lift_coe z.re]
    have hz_eq : zf z.re = z := UpperHalfPlane.ext (Complex.ext (by simp [zf]) (by simp [zf]))
    simp [g, hz_eq]
  rw [← heval, ← hpt.tsum_eq]
  refine tsum_congr fun n => ?_
  rw [smul_eq_mul, hf_coeff n, fourier_coe_apply]
  congr 2; push_cast; ring

/-- **Global Cusp-`α` Slash Identity on `{s : ℂ | -1/4 < s.re}` (via the Identity Theorem):** -/
theorem poincareWeight2CuspCont_eq_slash_cont {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ (-1) = 1) {m : ℕ} (hm : 1 ≤ m) (α : SL(2, ℤ)) (z : ℍ)
    {s : ℂ} (hs : -(1 / 4 : ℝ) < s.re) :
    ((fun w => poincareWeight2Cont q χ m w s) ∣[(2 : ℤ)] α) z =
      poincareWeight2CuspCont q χ α m z s := by
  let U : Set ℂ := {w : ℂ | -(1 / 4 : ℝ) < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt (-(1 / 4 : ℝ))).isPreconnected
  let F : ℂ → ℂ := fun w => ((fun τ => poincareWeight2Cont q χ m τ w) ∣[(2 : ℤ)] α) z
  let G : ℂ → ℂ := fun w => poincareWeight2CuspCont q χ α m z w
  have hF_an : AnalyticOnNhd ℂ F U := by
    have hF_eq : F = fun w => poincareWeight2CuspCont q χ 1 m (α • z) w *
        (UpperHalfPlane.denom (α : GL (Fin 2) ℝ) z) ^ (-(2 : ℤ)) :=
      funext fun w => ModularForm.SL_slash_apply _ _ _
    rw [hF_eq]
    exact ((differentiableOn_poincareWeight2CuspCont χ 1 hm (α • z)).mul
      (differentiableOn_const _)).analyticOnNhd hU_open
  have hG_an : AnalyticOnNhd ℂ G U := (differentiableOn_poincareWeight2CuspCont χ α hm z).analyticOnNhd hU_open
  have hev : F =ᶠ[𝓝 (1 : ℂ)] G := by
    have hmem : {w : ℂ | (0 : ℝ) < w.re} ∈ 𝓝 (1 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [hmem] with w hw
    dsimp only [F, G]
    rw [ModularForm.SL_slash_apply, poincareWeight2Cont,
      poincareWeight2CuspCont_eq_slash_of_re_pos hχ hm 1 (α • z) hw,
      poincareWeight2CuspCont_eq_slash_of_re_pos hχ hm α z hw]
    simp [ModularForm.SL_slash_apply]
  exact hF_an.eqOn_of_preconnected_of_eventuallyEq hG_an hU_conn (by simp [U]; norm_num) hev hs

/-- **Global `Γ₀(q)` Nebentypus-`χ` Slash Invariance on `{s : ℂ | -1/4 < s.re}`:** -/
theorem poincareWeight2Cont_slash_gamma0 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ (-1) = 1) {m : ℕ} (hm : 1 ≤ m) {σ : SL(2, ℤ)} (hσ : σ ∈ Gamma0 q) (z : ℍ)
    {s : ℂ} (hs : -(1 / 4 : ℝ) < s.re) :
    ((fun w => poincareWeight2Cont q χ m w s) ∣[(2 : ℤ)] σ) z =
      χ ((σ 1 1 : ℤ) : ZMod q) * poincareWeight2Cont q χ m z s := by
  let U : Set ℂ := {w : ℂ | -(1 / 4 : ℝ) < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt (-(1 / 4 : ℝ))).isPreconnected
  let F : ℂ → ℂ := fun w => ((fun τ => poincareWeight2Cont q χ m τ w) ∣[(2 : ℤ)] σ) z
  let G : ℂ → ℂ := fun w => χ ((σ 1 1 : ℤ) : ZMod q) * poincareWeight2Cont q χ m z w
  have hF_an : AnalyticOnNhd ℂ F U := by
    have hF_eq : F = fun w => poincareWeight2CuspCont q χ 1 m (σ • z) w *
        (UpperHalfPlane.denom (σ : GL (Fin 2) ℝ) z) ^ (-(2 : ℤ)) :=
      funext fun w => ModularForm.SL_slash_apply _ _ _
    rw [hF_eq]
    exact ((differentiableOn_poincareWeight2CuspCont χ 1 hm (σ • z)).mul
      (differentiableOn_const _)).analyticOnNhd hU_open
  have hG_an : AnalyticOnNhd ℂ G U :=
    ((differentiableOn_const _).mul (differentiableOn_poincareWeight2CuspCont χ 1 hm z)).analyticOnNhd hU_open
  have hev : F =ᶠ[𝓝 (1 : ℂ)] G := by
    have hmem : {w : ℂ | (0 : ℝ) < w.re} ∈ 𝓝 (1 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [hmem] with w hw
    dsimp only [F, G]
    rw [ModularForm.SL_slash_apply]
    simp_rw [poincareWeight2Cont]
    rw [poincareWeight2CuspCont_eq_slash_of_re_pos hχ hm 1 (σ • z) hw,
      poincareWeight2CuspCont_eq_slash_of_re_pos hχ hm 1 z hw]
    have h1 := poincareWeight2Fun_slash_gamma0 hχ m hσ z hw
    simpa [ModularForm.SL_slash_apply] using h1
  exact hF_an.eqOn_of_preconnected_of_eventuallyEq hG_an hU_conn (by simp [U]; norm_num) hev hs

/-- Continuity of `s ↦ poincareWeight2CuspCont q χ α m z (s : ℂ)` at `s = 0` (along `ℝ`). -/
theorem tendsto_poincareWeight2CuspCont_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (α : SL(2, ℤ)) {m : ℕ} (hm : 1 ≤ m) (z : ℍ) :
    Tendsto (fun s : ℝ => poincareWeight2CuspCont q χ α m z (s : ℂ)) (𝓝 (0 : ℝ))
      (𝓝 (poincareWeight2CuspCont q χ α m z 0)) := by
  have hopen : IsOpen {w : ℂ | -(1 / 4 : ℝ) < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hcont : ContinuousAt (fun w : ℂ => poincareWeight2CuspCont q χ α m z w) 0 :=
    ((differentiableOn_poincareWeight2CuspCont χ α hm z).differentiableAt
      (hopen.mem_nhds (by simp))).continuousAt
  have hcomp := hcont.tendsto.comp (Complex.continuous_ofReal.tendsto (0 : ℝ))
  simpa only [Function.comp_def, Complex.ofReal_zero] using hcomp

/-- **Uniform Constant Bound on `{z : ℍ | 1/2 ≤ z.im}` for ALL Real `s ∈ [0, 1]`:**
Every `z.im`-exponent in `z.im^s * bruhatIntegralS` is `≤ -1` for `s ∈ [0, 1]`, yielding a
`z`- and `s`-independent bound `M(q, m)` for Dominated Convergence as `s → 0⁺` on `𝒟`. -/
theorem norm_poincareWeight2CuspCont_le_const_on_half {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (α : SL(2, ℤ)) {m : ℕ} (hm : 1 ≤ m) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (z : ℍ), (1 / 2 : ℝ) ≤ z.im → ∀ (s : ℝ), 0 ≤ s → s ≤ 1 →
      ‖poincareWeight2CuspCont q χ α m z (s : ℂ)‖ ≤ M := by
  let D0 : ℝ := ∑' c : ℕ+, ((Nat.divisors c.1).card : ℝ) * (c.1 : ℝ) ^ (-(3 / 2 : ℝ))
  let S2 : ℝ := ∑' n : ℤ, if n = 0 then (1 : ℝ) else ((n : ℝ) ^ 2)⁻¹
  let K0 : ℝ := 6 * 2 ^ (3 : ℝ) + 8 * π * (m : ℝ) * 2 ^ (4 : ℝ)
  let K1 : ℝ := ibpConst1 1 * 2 ^ (5 : ℝ) + (m : ℝ) * ibpConst2 1 (m : ℝ) (1 / 2) * 2 ^ (6 : ℝ)
  let C : ℝ := ((q : ℝ) ^ 2 * (m : ℝ) ^ 2 * D0) * max K0 ((q : ℝ) ^ 2 / (4 * π ^ 2) * K1)
  have hD0_nn : 0 ≤ D0 := tsum_nonneg fun c => by positivity
  have hS2_nn : 0 ≤ S2 := tsum_nonneg fun n => by split_ifs <;> positivity
  have hK1_nn : 0 ≤ K1 := by
    have := ibpConst1_nonneg zero_le_one
    have := ibpConst2_nonneg zero_le_one (Nat.cast_nonneg m) (by norm_num : (0 : ℝ) < 1 / 2)
    positivity
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨1 + C * S2, by positivity, fun z hz s hs0 hs1 => ?_⟩
  have hy : 0 < z.im := z.im_pos
  have hsr : ((s : ℂ).re) = s := Complex.ofReal_re s
  have hsn : ‖(s : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hs0]; exact hs1
  have hpow_le : ∀ {a : ℝ}, -6 ≤ a → a ≤ 0 → z.im ^ a ≤ 2 ^ (-a) := fun {a} ha1 ha2 => by
    have h1 : z.im ^ a ≤ (1 / 2 : ℝ) ^ a := Real.rpow_le_rpow_of_nonpos (by norm_num) hz ha2
    have h2 : (1 / 2 : ℝ) ^ a = 2 ^ (-a) := by
      rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [h1, h2]
  have hpow_mono : ∀ {a b : ℝ}, a ≤ b → (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b := fun h =>
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h
  have hc0_bd : z.im ^ s * Real.exp (-2 * π * (m : ℝ) * z.im) ≤ 1 := by
    have h1 : z.im ^ s ≤ max 1 z.im := by
      rcases le_or_gt 1 z.im with h | h
      · exact (Real.rpow_le_rpow_of_exponent_le h hs1).trans (by rw [Real.rpow_one]; exact le_max_right _ _)
      · exact (Real.rpow_le_one hy.le h.le hs0).trans (le_max_left _ _)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hexp_le : Real.exp (-2 * π * (m : ℝ) * z.im) ≤ (1 + 2 * π * (m : ℝ) * z.im)⁻¹ := by
      rw [show -2 * π * (m : ℝ) * z.im = -(2 * π * (m : ℝ) * z.im) by ring, Real.exp_neg]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (2 * π * (m : ℝ) * z.im)])
    have hden_ge : max 1 z.im ≤ 1 + 2 * π * (m : ℝ) * z.im := by
      have h2pi : (1 : ℝ) ≤ 2 * π * (m : ℝ) := by nlinarith [Real.two_le_pi]
      exact max_le (by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * π * (m : ℝ)) hy.le]) (by nlinarith)
    calc z.im ^ s * Real.exp (-2 * π * (m : ℝ) * z.im)
        ≤ max 1 z.im * (1 + 2 * π * (m : ℝ) * z.im)⁻¹ :=
          mul_le_mul h1 hexp_le (Real.exp_pos _).le (le_trans zero_le_one (le_max_left _ _))
      _ ≤ (1 + 2 * π * (m : ℝ) * z.im) * (1 + 2 * π * (m : ℝ) * z.im)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have hY0_le : z.im ^ s * (6 * z.im ^ (-(1 + 2 * s)) + 8 * π * (m : ℝ) * z.im ^ (-(2 + 2 * s))) ≤ K0 := by
    rw [mul_add, ← mul_assoc, mul_comm (z.im ^ s) 6, mul_assoc, ← Real.rpow_add hy,
      ← mul_assoc, mul_comm (z.im ^ s) (8 * π * (m : ℝ)), mul_assoc, ← Real.rpow_add hy]
    have e1 : z.im ^ (s + -(1 + 2 * s)) ≤ 2 ^ (3 : ℝ) :=
      (hpow_le (by linarith) (by linarith)).trans (hpow_mono (by linarith))
    have e2 : z.im ^ (s + -(2 + 2 * s)) ≤ 2 ^ (4 : ℝ) :=
      (hpow_le (by linarith) (by linarith)).trans (hpow_mono (by linarith))
    simp only [K0]; gcongr
  have hY1_le : z.im ^ s * (ibpConst1 1 * z.im ^ (-(3 + 2 * s)) +
      (m : ℝ) * ibpConst2 1 (m : ℝ) z.im * z.im ^ (-(4 + 2 * s))) ≤ K1 := by
    rw [mul_add, ← mul_assoc, mul_comm (z.im ^ s) (ibpConst1 1), mul_assoc, ← Real.rpow_add hy,
      ← mul_assoc, mul_comm (z.im ^ s) ((m : ℝ) * ibpConst2 1 (m : ℝ) z.im), mul_assoc, ← Real.rpow_add hy]
    have e3 : z.im ^ (s + -(3 + 2 * s)) ≤ 2 ^ (5 : ℝ) :=
      (hpow_le (by linarith) (by linarith)).trans (hpow_mono (by linarith))
    have e4 : z.im ^ (s + -(4 + 2 * s)) ≤ 2 ^ (6 : ℝ) :=
      (hpow_le (by linarith) (by linarith)).trans (hpow_mono (by linarith))
    have hc2 : ibpConst2 1 (m : ℝ) z.im ≤ ibpConst2 1 (m : ℝ) (1 / 2) := by
      unfold ibpConst2; gcongr
    have := ibpConst1_nonneg zero_le_one
    have := ibpConst2_nonneg zero_le_one (Nat.cast_nonneg m) hy
    have := ibpConst2_nonneg zero_le_one (Nat.cast_nonneg m) (by norm_num : (0 : ℝ) < 1 / 2)
    simp only [K1]; gcongr
  have hterm : ∀ n : ℤ,
      ‖poincareWeight2CuspCoeff q χ α m z.im (s : ℂ) n *
          Complex.exp (2 * π * Complex.I * ((n : ℂ) / (q : ℂ)) * (z.re : ℂ))‖ ≤
        (if n = (q * m : ℤ) then (1 : ℝ) else 0) +
          C * (if n = 0 then (1 : ℝ) else ((n : ℝ) ^ 2)⁻¹) := fun n => by
    have hnorm_e : ‖Complex.exp (2 * π * Complex.I * ((n : ℂ) / (q : ℂ)) * (z.re : ℂ))‖ = 1 := by
      rw [show 2 * π * Complex.I * ((n : ℂ) / (q : ℂ)) * (z.re : ℂ) =
        (((2 * π * ((n : ℝ) / (q : ℝ)) * z.re : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hnorm_e, mul_one]
    have hbd := norm_poincareWeight2CuspCoeff_le χ α hm hy (σ := 0) (R := 1)
      (by norm_num) (by linarith [hsr]) hsn n
    simp only [hsr, mul_zero, add_zero] at hbd
    refine hbd.trans (add_le_add ?_ ?_)
    · split_ifs; exact hc0_bd; exact le_rfl
    · by_cases hn : n = 0
      · simp only [hn, ↓reduceIte, mul_one, C]
        exact mul_le_mul_of_nonneg_left (hY0_le.trans (le_max_left _ _)) (by positivity)
      · simp only [hn, ↓reduceIte, C]
        have hle := (mul_le_mul_of_nonneg_left hY1_le (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 2 / (4 * π ^ 2))).trans
          (le_max_right K0 _)
        have hnn : 0 ≤ ((q : ℝ) ^ 2 * (m : ℝ) ^ 2 * D0) * ((n : ℝ) ^ 2)⁻¹ := by positivity
        calc ((q : ℝ) ^ 2 * (m : ℝ) ^ 2 * D0) * ((q : ℝ) ^ 2 / (4 * π ^ 2) * _ * ((n : ℝ) ^ 2)⁻¹)
            = (((q : ℝ) ^ 2 * (m : ℝ) ^ 2 * D0) * ((n : ℝ) ^ 2)⁻¹) * ((q : ℝ) ^ 2 / (4 * π ^ 2) * _) := by ring
          _ ≤ (((q : ℝ) ^ 2 * (m : ℝ) ^ 2 * D0) * ((n : ℝ) ^ 2)⁻¹) * max K0 ((q : ℝ) ^ 2 / (4 * π ^ 2) * K1) :=
              mul_le_mul_of_nonneg_left hle hnn
          _ = _ := by ring
  have hdom1 : Summable fun n : ℤ => if n = (q * m : ℤ) then (1 : ℝ) else 0 :=
    summable_of_ne_finset_zero (s := {(q * m : ℤ)}) fun n hn => by simp [Finset.mem_singleton.not.mp hn]
  have hdom2 : Summable fun n : ℤ => C * (if n = 0 then (1 : ℝ) else ((n : ℝ) ^ 2)⁻¹) :=
    summable_int_inv_sq.mul_left C
  have hsum_term := Summable.of_norm_bounded (hdom1.add hdom2) hterm
  unfold poincareWeight2CuspCont
  calc ‖∑' n : ℤ, _‖
      ≤ ∑' n : ℤ, ‖poincareWeight2CuspCoeff q χ α m z.im (s : ℂ) n *
          Complex.exp (2 * π * Complex.I * ((n : ℂ) / (q : ℂ)) * (z.re : ℂ))‖ :=
        norm_tsum_le_tsum_norm hsum_term.norm
    _ ≤ ∑' n : ℤ, ((if n = (q * m : ℤ) then (1 : ℝ) else 0) +
          C * (if n = 0 then (1 : ℝ) else ((n : ℝ) ^ 2)⁻¹)) :=
        hsum_term.norm.tsum_le_tsum hterm (hdom1.add hdom2)
    _ = (∑' n : ℤ, if n = (q * m : ℤ) then (1 : ℝ) else 0) +
          (∑' n : ℤ, C * (if n = 0 then (1 : ℝ) else ((n : ℝ) ^ 2)⁻¹)) := hdom1.tsum_add hdom2
    _ = 1 + C * S2 := by rw [tsum_ite_eq, tsum_mul_left]

/-! ## 4. Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: holomorphicity at `s = 0` and exact `Γ₀(5)` nebentypus slash invariance
at `s = 0` for `poincareWeight2Cont 5 χ 1`, for every even character `χ` mod `5`. -/
example (χ : DirichletCharacter ℂ 5) (hχ : χ (-1) = 1) (z : ℍ) {σ : SL(2, ℤ)} (hσ : σ ∈ Gamma0 5) :
    DifferentiableAt ℂ (fun s => poincareWeight2Cont 5 χ 1 z s) 0 ∧
    ((fun w => poincareWeight2Cont 5 χ 1 w 0) ∣[(2 : ℤ)] σ) z =
      χ ((σ 1 1 : ℤ) : ZMod 5) * poincareWeight2Cont 5 χ 1 z 0 :=
  ⟨(differentiableOn_poincareWeight2CuspCont χ 1 le_rfl z).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)),
   poincareWeight2Cont_slash_gamma0 hχ le_rfl hσ z (by simp)⟩

end Foundations.LibGL2.Weight2Petersson
