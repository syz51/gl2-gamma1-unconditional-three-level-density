/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Foundations.LibGL2.PeterssonSlash
import Foundations.LibGL2.Weight2Petersson.HeckePoincareZero

/-!
# Weight-`2` Hecke-Continued Poincaré Cusp Forms & Uniform `𝒟` Domination

Packages the `s = 0` analytic continuation `poincareWeight2Cont q χ m · 0` into genuine Mathlib
cusp forms on BOTH spaces (`nebentypusSubmodule q (2 : ℤ) χ` and `CuspForm (Gamma0 q) (2 : ℤ)`),
evaluates their exact Fourier coefficients `poincareWeight2Coeff`, and establishes the uniform
`s ∈ [0, 1]` domination bound needed for `s → 0⁺` Petersson unfolding on `𝒟`:

* `poincareSeriesWeight2Chi`: `P_{2,m,χ} ∈ nebentypusSubmodule q (2 : ℤ) χ`.
* `poincareSeriesWeight2Gamma0`: `P_{2,m} ∈ CuspForm (Gamma0 q) (2 : ℤ)`.
* `coeff_poincareSeriesWeight2Chi` & `coeff_poincareSeriesWeight2Gamma0`.
* `petersson_poincareCont_gamma0_inv` & `petersson_poincareCont_uniform_bound`.
-/

set_option autoImplicit false

namespace Foundations.LibGL2.Weight2Petersson

open MeasureTheory Complex UpperHalfPlane ModularForm ModularGroup CongruenceSubgroup
open Matrix.SpecialLinearGroup Filter Set FormalMath.ModularForms
open Foundations.LibGL2
open scoped MatrixGroups Modular ModularForm Topology ENNReal NNReal Real ComplexConjugate
open scoped BigOperators Pointwise

/-! ## 1. Packaged Weight-`2` Poincaré Cusp Forms & Exact Fourier Coefficients -/

/-- Hecke `s = 0` weight-`2` Poincaré cusp form `P_{2,m,χ} ∈ nebentypusSubmodule q (2 : ℤ) χ`
for any `q ≥ 1`, even Dirichlet character `χ` (`χ(-1) = 1`), and `m ≥ 1`. -/
noncomputable def poincareSeriesWeight2Chi (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ (-1) = 1) (m : ℕ) (hm : 1 ≤ m) :
    nebentypusSubmodule q (2 : ℤ) χ :=
  ⟨{ toFun := fun z => poincareWeight2Cont q χ m z 0
     slash_action_eq' := fun g hg => by
       rcases hg with ⟨σ, hσ, rfl⟩
       have hσ0 : σ ∈ Gamma0 q := Gamma1_in_Gamma0 q hσ
       have h11 : ((σ 1 1 : ℤ) : ZMod q) = 1 := ((Gamma1_mem q σ).mp hσ).2.1
       funext z
       have htr := poincareWeight2Cont_slash_gamma0 hχ hm hσ0 z (s := 0) (by norm_num)
       change ((fun w => poincareWeight2Cont q χ m w 0) ∣[(2 : ℤ)] σ) z = _
       rw [htr, h11, map_one, one_mul]
     holo' := mdifferentiable_poincareWeight2Cont_zero χ hm
     zero_at_cusps' := fun {c} hc => by
       have hcSL : IsCusp c 𝒮ℒ := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc
       exact (OnePoint.isZeroAt_iff_forall_SL2Z hcSL).mpr fun α _ =>
         isZeroAtImInfty_poincareWeight2Cont_zero_slash hχ hm α },
   fun σ hσ => funext fun z => by
     have htr := poincareWeight2Cont_slash_gamma0 hχ hm hσ z (s := 0) (by norm_num)
     change ((fun w => poincareWeight2Cont q χ m w 0) ∣[(2 : ℤ)] σ) z =
       χ ((σ 1 1 : ℤ) : ZMod q) * poincareWeight2Cont q χ m z 0
     exact htr⟩

@[simp]
lemma poincareSeriesWeight2Chi_apply (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ (-1) = 1) (m : ℕ) (hm : 1 ≤ m) (z : ℍ) :
    (poincareSeriesWeight2Chi q χ hχ m hm).1 z = poincareWeight2Cont q χ m z 0 := rfl

/-- Hecke `s = 0` weight-`2` Poincaré cusp form `P_{2,m} ∈ CuspForm (Gamma0 q) (2 : ℤ)`. -/
noncomputable def poincareSeriesWeight2Gamma0 (q : ℕ) [NeZero q] (m : ℕ) (hm : 1 ≤ m) :
    CuspForm (Gamma0 q) (2 : ℤ) :=
  (gamma0EquivNebentypusOne q (2 : ℤ)).symm
    (poincareSeriesWeight2Chi q 1 (MulChar.one_apply isUnit_one.neg) m hm)

@[simp]
lemma poincareSeriesWeight2Gamma0_apply (q : ℕ) [NeZero q] (m : ℕ) (hm : 1 ≤ m) (z : ℍ) :
    poincareSeriesWeight2Gamma0 q m hm z = poincareWeight2Cont q 1 m z 0 := rfl

private lemma integral_Ico_exp_two_pi_I_int (l : ℤ) :
    ∫ x in Ico (0 : ℝ) 1, Complex.exp (2 * π * Complex.I * (l : ℂ) * (x : ℂ)) =
      if l = 0 then (1 : ℂ) else 0 := by
  rw [MeasureTheory.integral_Ico_eq_integral_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  by_cases hl : l = 0
  · subst hl; simp
  · simp only [hl, ↓reduceIte]
    have hc_ne : (2 * π * Complex.I * (l : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero) (Int.cast_ne_zero.mpr hl)
    rw [integral_exp_mul_complex hc_ne]
    simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [show 2 * π * Complex.I * (l : ℂ) = (l : ℂ) * (2 * π * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, sub_self, zero_div]

/-- Exact `n`-th Fourier coefficient (`n ≥ 1`) of `poincareSeriesWeight2Chi`. -/
theorem coeff_poincareSeriesWeight2Chi (q : ℕ) [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ (-1) = 1) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    RamanujanPeterssonNebentypus.coeff (poincareSeriesWeight2Chi q χ hχ m hm).1 n =
      poincareWeight2Coeff q χ m n := by
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hcoeff := ModularFormClass.qExpansion_coeff_eq_intervalIntegral
    (f := (poincareSeriesWeight2Chi q χ hχ m hm).1) one_pos (one_mem_strictPeriods_gamma1 q) n one_pos
  have h1c : (1 : ℂ) / ((1 : ℝ) : ℂ) = 1 := by simp
  rw [h1c, one_mul, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Ico_eq_integral_Ioo] at hcoeff
  change (qExpansion 1 (poincareSeriesWeight2Chi q χ hχ m hm).1).coeff n = _
  rw [hcoeff]
  let term : ℕ+ → ℝ → ℂ := fun k x =>
    poincareWeight2Coeff q χ m k.1 *
      Complex.exp (-((2 * π * (((k.1 : ℤ) - (n : ℤ) : ℤ) : ℝ) : ℝ) : ℂ)) *
      Complex.exp (2 * π * Complex.I * (((k.1 : ℤ) - (n : ℤ) : ℤ) : ℂ) * (x : ℂ))
  have hpt : ∀ x ∈ Ico (0 : ℝ) 1,
      1 / Function.Periodic.qParam 1 ((x : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) ^ n *
          (poincareSeriesWeight2Chi q χ hχ m hm).1 ⟨(x : ℂ) + ((1 : ℝ) : ℂ) * Complex.I, by simp⟩ =
        ∑' k : ℕ+, term k x := fun x _ => by
    rw [poincareSeriesWeight2Chi_apply, poincareWeight2Cont_zero_eq_qseries χ hm, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    simp only [term, Function.Periodic.qParam, Complex.ofReal_one, div_one, one_mul, one_div,
      ← Complex.exp_nat_mul, ← Complex.exp_neg, ← mul_assoc]
    rw [mul_right_comm (Complex.exp _), ← Complex.exp_add, mul_comm (Complex.exp _),
      mul_assoc (poincareWeight2Coeff q χ m k.1), ← Complex.exp_add]
    congr 2; push_cast
    linear_combination (2 * π * ((k.1 : ℂ) - (n : ℂ))) * Complex.I_sq
  let D0 : ℝ := ∑' c : ℕ+, ((Nat.divisors c.1).card : ℝ) * (c.1 : ℝ) ^ (-(3 / 2 : ℝ))
  let C₀ : ℝ := 1 + 4 * π ^ 2 * (q : ℝ) * (m : ℝ) ^ 2 * D0
  have hD0_nn : 0 ≤ D0 := tsum_nonneg fun _ => by positivity
  have hC₀_nn : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hC₀_bd := norm_poincareWeight2CuspZeroCoeff_le χ 1 hm
  have hbound_k : ∀ k : ℕ+, ‖poincareWeight2Coeff q χ m k.1‖ ≤ C₀ * ((q : ℝ) * (k.1 : ℝ)) := fun k => by
    rw [← poincareWeight2CuspZeroCoeff_one_mul χ hm k]
    simpa [C₀, D0, Nat.cast_mul] using hC₀_bd ⟨q * k.1, mul_pos hq_pos k.2⟩
  have hnorm_term : ∀ (k : ℕ+) (x : ℝ),
      ‖term k x‖ ≤ (C₀ * (q : ℝ) * Real.exp (2 * π * (n : ℝ))) *
        ((k.1 : ℝ) * Real.exp (-(2 * π * (k.1 : ℝ)))) := fun k x => by
    simp only [term, norm_mul, Complex.norm_exp]
    have hre1 : (-((2 * π * (((k.1 : ℤ) - (n : ℤ) : ℤ) : ℝ) : ℝ) : ℂ)).re =
        2 * π * (n : ℝ) - 2 * π * (k.1 : ℝ) := by simp; ring
    have hre2 : (2 * π * Complex.I * (((k.1 : ℤ) - (n : ℤ) : ℤ) : ℂ) * (x : ℂ)).re = 0 := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre1, hre2, Real.exp_zero, mul_one, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
    calc ‖poincareWeight2Coeff q χ m k.1‖ * (Real.exp (2 * π * (n : ℝ)) * Real.exp (-(2 * π * (k.1 : ℝ))))
        ≤ (C₀ * ((q : ℝ) * (k.1 : ℝ))) * (Real.exp (2 * π * (n : ℝ)) * Real.exp (-(2 * π * (k.1 : ℝ)))) :=
          mul_le_mul_of_nonneg_right (hbound_k k) (by positivity)
      _ = _ := by ring
  have hsum_maj : Summable fun k : ℕ+ =>
      (C₀ * (q : ℝ) * Real.exp (2 * π * (n : ℝ))) *
        ((k.1 : ℝ) * Real.exp (-(2 * π * (k.1 : ℝ)))) := by
    have h2 := (summable_pnat_mul_exp_neg (a := 2 * π) (by positivity)).mul_left
      (C₀ * (q : ℝ) * Real.exp (2 * π * (n : ℝ)))
    exact h2.congr fun k => by congr 2; rw [neg_mul]
  have hmeas : ∀ k : ℕ+, AEStronglyMeasurable (term k) (volume.restrict (Ico (0 : ℝ) 1)) := fun k => by
    have hc : Continuous (term k) := by unfold term; fun_prop
    exact hc.aestronglyMeasurable
  have hlint : (∑' k : ℕ+, ∫⁻ x in Ico (0 : ℝ) 1, ‖term k x‖ₑ) ≠ ⊤ := by
    have hle : ∀ k : ℕ+, ∫⁻ x in Ico (0 : ℝ) 1, ‖term k x‖ₑ ≤
        ENNReal.ofReal ((C₀ * (q : ℝ) * Real.exp (2 * π * (n : ℝ))) *
          ((k.1 : ℝ) * Real.exp (-(2 * π * (k.1 : ℝ))))) := fun k => by
      calc ∫⁻ x in Ico (0 : ℝ) 1, ‖term k x‖ₑ
          ≤ ∫⁻ _ in Ico (0 : ℝ) 1, ENNReal.ofReal ((C₀ * (q : ℝ) * Real.exp (2 * π * (n : ℝ))) *
              ((k.1 : ℝ) * Real.exp (-(2 * π * (k.1 : ℝ))))) :=
            lintegral_mono fun x => by
              rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hnorm_term k x)
        _ = ENNReal.ofReal _ := by simp [Real.volume_Ico]
    exact ne_top_of_le_ne_top
      (by rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum_maj]; exact ENNReal.ofReal_ne_top)
      (tsum_le_tsum hle)
  rw [setIntegral_congr_fun measurableSet_Ico hpt, MeasureTheory.integral_tsum hmeas hlint]
  let nP : ℕ+ := ⟨n, by omega⟩
  have heval : ∀ k : ℕ+, (∫ x in Ico (0 : ℝ) 1, term k x) =
      if k = nP then poincareWeight2Coeff q χ m n else 0 := fun k => by
    simp only [term, integral_const_mul, integral_Ico_exp_two_pi_I_int]
    by_cases hkn : k = nP
    · rw [hkn, ite_eq_left rfl]; simp [nP]
    · have hne : ((k.1 : ℤ) - (n : ℤ)) ≠ 0 := fun h => hkn (Subtype.ext (by change k.1 = n; omega))
      simp [hkn, hne]
  simp_rw [heval]
  rw [tsum_ite_eq]

/-- Exact `n`-th Fourier coefficient (`n ≥ 1`) of `poincareSeriesWeight2Gamma0` (in terms of
classical untwisted `kloostermanSum`). -/
theorem coeff_poincareSeriesWeight2Gamma0 (q : ℕ) [NeZero q] {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    RamanujanPeterssonGeneral.coeff (poincareSeriesWeight2Gamma0 q m hm) n =
      ((((n : ℝ) / (m : ℝ)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        ((if m = n then (1 : ℂ) else 0) +
          2 * π * Complex.I ^ (-(2 : ℤ)) *
            ∑' c : PosMult q, (kloostermanSum (m : ℤ) (n : ℤ) c.1 / (c.1 : ℂ)) *
              Complex.besselJ ((1 : ℕ) : ℂ)
                ((4 * π * Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ) : ℝ) : ℂ)) := by
  have h1 := coeff_poincareSeriesWeight2Chi q (χ := (1 : DirichletCharacter ℂ q))
    (MulChar.one_apply isUnit_one.neg) hm hn
  have hcoeff_eq : ∀ (P : nebentypusSubmodule q (2 : ℤ) 1),
      RamanujanPeterssonGeneral.coeff ((gamma0EquivNebentypusOne q (2 : ℤ)).symm P) n =
        RamanujanPeterssonNebentypus.coeff P.1 n := fun _ => rfl
  rw [poincareSeriesWeight2Gamma0, hcoeff_eq, h1, poincareWeight2Coeff]
  have htsum : (∑' c : PosMult q, (kloostermanSumChi q 1 (m : ℤ) (n : ℤ) c.1 / (c.1 : ℂ)) *
        Complex.besselJ ((1 : ℕ) : ℂ) ((4 * π * Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ) : ℝ) : ℂ)) =
      ∑' c : PosMult q, (kloostermanSum (m : ℤ) (n : ℤ) c.1 / (c.1 : ℂ)) *
        Complex.besselJ ((1 : ℕ) : ℂ) ((4 * π * Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ) : ℝ) : ℂ) := by
    refine tsum_congr fun c => ?_
    have : NeZero c.1 := ⟨c.2.1.ne'⟩
    rw [kloostermanSumChi_one c.2.2]
  rw [htsum]

/-! ## 2. Uniform `s ∈ [0, 1]` Petersson Integrand Domination on `𝒟` and `ℍ` -/

lemma half_le_im_of_mem_fd {τ : ℍ} (hτ : τ ∈ 𝒟) : (1 / 2 : ℝ) ≤ τ.im := by
  have h3 : (3 : ℝ) ≤ 4 * τ.im ^ 2 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
  nlinarith [τ.im_pos]

/-- Uniform bound `‖(f ∣[2] α) τ‖ * τ.im² ≤ K` on `𝒟` for any weight-`2` cusp form `f` and
`α ∈ SL(2, ℤ)` (combining exponential decay at `∞` with `CuspFormClass.petersson_bounded_left`). -/
lemma norm_cuspForm_slash_mul_im_sq_bounded_on_fd {q : ℕ} [NeZero q]
    (f : CuspForm (Gamma1 q) (2 : ℤ)) (α : SL(2, ℤ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ τ ∈ 𝒟,
      ‖((f : ℍ → ℂ) ∣[(2 : ℤ)] (α : GL (Fin 2) ℝ)) τ‖ * τ.im ^ 2 ≤ K := by
  let αℚ : GL (Fin 2) ℚ := Matrix.SpecialLinearGroup.mapGL ℚ α
  have hαℝ : αℚ.map (Rat.castHom ℝ) = (α : GL (Fin 2) ℝ) := by
    apply Units.ext; ext i j; simp [αℚ, Matrix.SpecialLinearGroup.mapGL]
  let g := cuspFormSlashConjGL αℚ f
  obtain ⟨C, hCpos, hCO⟩ := ModularFormClass.exp_decay_sub_atImInfty' g
  have hO : (fun z : ℍ => g z) =O[UpperHalfPlane.atImInfty] fun z : ℍ => Real.exp (-C * z.im) := by
    simpa [(CuspFormClass.zero_at_infty g).valueAtInfty_eq_zero] using hCO
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨A, hA⟩ := hO
  rw [UpperHalfPlane.atImInfty, Filter.eventually_comap, Filter.eventually_atTop] at hA
  obtain ⟨Y₁, hY₁⟩ := hA
  obtain ⟨B_pet, hB_pet⟩ := CuspFormClass.petersson_bounded_left (2 : ℤ) _ g g
  let Y₀ : ℝ := max Y₁ 1
  let B₀ : ℝ := max B_pet 0
  let A₀ : ℝ := max A 0
  refine ⟨max (Real.sqrt B₀ * Y₀) (A₀ * (2 / C ^ 2)), by positivity, fun τ hτ => ?_⟩
  have hg_eq : ((f : ℍ → ℂ) ∣[(2 : ℤ)] (α : GL (Fin 2) ℝ)) τ = g τ := by
    rw [← hαℝ]; rfl
  rw [hg_eq]
  by_cases hle : τ.im ≤ Y₀
  · have hpet : ‖g τ‖ ^ 2 * τ.im ^ 2 ≤ B₀ := by
      have h' := hB_pet τ
      rw [petersson_self_eq_ofReal, Complex.norm_real, Real.norm_of_nonneg
        (mul_nonneg (sq_nonneg _) (zpow_nonneg τ.im_pos.le _))] at h'
      have h2 : τ.im ^ (2 : ℤ) = τ.im ^ 2 := zpow_ofNat _ 2
      rw [h2] at h'
      exact h'.trans (le_max_left _ _)
    have hmul : ‖g τ‖ * τ.im ≤ Real.sqrt B₀ := by
      rw [← Real.sqrt_sq (mul_nonneg (norm_nonneg _) τ.im_pos.le), mul_pow]
      exact Real.sqrt_le_sqrt hpet
    calc ‖g τ‖ * τ.im ^ 2 = (‖g τ‖ * τ.im) * τ.im := by ring
      _ ≤ Real.sqrt B₀ * Y₀ := mul_le_mul hmul hle τ.im_pos.le (Real.sqrt_nonneg _)
      _ ≤ max _ _ := le_max_left _ _
  · push Not at hle
    have hgeY1 : Y₁ ≤ τ.im := (le_max_left Y₁ 1).trans hle.le
    have hdec : ‖g τ‖ ≤ A₀ * Real.exp (-C * τ.im) := by
      have h := hY₁ τ.im hgeY1 τ rfl
      rw [Real.norm_of_nonneg (Real.exp_pos _).le] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_left A 0) (Real.exp_pos _).le)
    have hexp_sq : (C * τ.im) ^ 2 / 2 ≤ Real.exp (C * τ.im) := by
      have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hCpos.le τ.im_pos.le) 3
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      nlinarith [mul_nonneg hCpos.le τ.im_pos.le]
    have hexp_mul : Real.exp (-C * τ.im) * τ.im ^ 2 ≤ 2 / C ^ 2 := by
      rw [neg_mul, Real.exp_neg, ← div_eq_inv_mul, div_le_div_iff₀ (Real.exp_pos _) (sq_pos_of_pos hCpos)]
      have : (C * τ.im) ^ 2 ≤ 2 * Real.exp (C * τ.im) := by linarith
      nlinarith
    calc ‖g τ‖ * τ.im ^ 2
        ≤ (A₀ * Real.exp (-C * τ.im)) * τ.im ^ 2 := mul_le_mul_of_nonneg_right hdec (sq_nonneg _)
      _ = A₀ * (Real.exp (-C * τ.im) * τ.im ^ 2) := by ring
      _ ≤ A₀ * (2 / C ^ 2) := mul_le_mul_of_nonneg_left hexp_mul (le_max_right A 0)
      _ ≤ max _ _ := le_max_right _ _

private lemma petersson_slash_sl2z (F G : ℍ → ℂ) (α : SL(2, ℤ)) (τ : ℍ) :
    UpperHalfPlane.petersson (2 : ℤ) F G (α • τ) =
      UpperHalfPlane.petersson (2 : ℤ) (F ∣[(2 : ℤ)] (α : GL (Fin 2) ℝ))
        (G ∣[(2 : ℤ)] (α : GL (Fin 2) ℝ)) τ := by
  have hdet_val : ((α : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det = 1 :=
    Matrix.SpecialLinearGroup.det_coe (α.map (Int.castRingHom ℝ))
  have hdet_eq : ((α : GL (Fin 2) ℝ).det : ℝ) = 1 := by simp
  have hσ : UpperHalfPlane.σ (α : GL (Fin 2) ℝ) = ContinuousAlgEquiv.refl ℝ ℂ := by
    unfold UpperHalfPlane.σ
    exact ite_eq_left_iff.mpr fun h => by
      have hpos : (0 : ℝ) < ((α : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
        rw [hdet_val]; exact zero_lt_one
      exact absurd hpos h
  have hps := UpperHalfPlane.petersson_slash (2 : ℤ) F G (α : GL (Fin 2) ℝ) τ
  rw [hdet_eq, abs_one, Complex.ofReal_one, one_zpow, one_mul, hσ, ContinuousAlgEquiv.refl_apply] at hps
  exact hps.symm

/-- `Γ₀(q)`-invariance of `τ ↦ UpperHalfPlane.petersson 2 (P_{2,m,χ}(·, s)) f τ` for `Re(s) > -1/4`. -/
lemma petersson_poincareCont_gamma0_inv {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ (-1) = 1) {m : ℕ} (hm : 1 ≤ m) (f : nebentypusSubmodule q (2 : ℤ) χ)
    {s : ℂ} (hs : -(1 / 4 : ℝ) < s.re) :
    ∀ γ ∈ Gamma0 q, ∀ τ : ℍ,
      UpperHalfPlane.petersson (2 : ℤ) (fun w => poincareWeight2Cont q χ m w s) f.1 (γ • τ) =
        UpperHalfPlane.petersson (2 : ℤ) (fun w => poincareWeight2Cont q χ m w s) f.1 τ := by
  intro γ hγ τ
  rw [petersson_slash_sl2z]
  simp only [UpperHalfPlane.petersson]
  have hP := poincareWeight2Cont_slash_gamma0 hχ hm hγ τ hs
  have hf := congrFun (f.2 γ hγ) τ
  change conj (((fun w => poincareWeight2Cont q χ m w s) ∣[(2 : ℤ)] γ) τ) *
      ((f.1 : ℍ → ℂ) ∣[(2 : ℤ)] γ) τ * ((τ.im : ℝ) : ℂ) ^ (2 : ℤ) = _
  rw [hP, hf, Pi.smul_apply, smul_eq_mul, map_mul]
  have hunit : IsUnit ((γ 1 1 : ℤ) : ZMod q) := by
    have hdet := γ.2; rw [Matrix.det_fin_two] at hdet
    have hcast := congrArg (Int.cast (R := ZMod q)) hdet
    have hc0 : ((γ 1 0 : ℤ) : ZMod q) = 0 := Gamma0_mem.mp hγ
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_one, hc0, mul_zero, sub_zero] at hcast
    exact isUnit_iff_exists_inv.mpr ⟨((γ 0 0 : ℤ) : ZMod q), by rw [mul_comm]; exact hcast⟩
  have hchi_sq : conj (χ ((γ 1 1 : ℤ) : ZMod q)) * χ ((γ 1 1 : ℤ) : ZMod q) = 1 := by
    rw [Complex.conj_mul', show ‖χ ((γ 1 1 : ℤ) : ZMod q)‖ = 1 from by
      simpa using χ.unit_norm_eq_one hunit.unit]; norm_num
  set c := χ ((γ 1 1 : ℤ) : ZMod q)
  calc conj c * conj (poincareWeight2Cont q χ m τ s) * (c * f.1 τ) * ((τ.im : ℝ) : ℂ) ^ (2 : ℤ)
      = (conj c * c) * (conj (poincareWeight2Cont q χ m τ s) * f.1 τ * ((τ.im : ℝ) : ℂ) ^ (2 : ℤ)) := by ring
    _ = _ := by rw [hchi_sq, one_mul]

/-- Slash rewriting of the Petersson integrand at cusp `α ∈ SL(2, ℤ)` in terms of
`poincareWeight2CuspCont`. -/
lemma petersson_poincareCont_at_smul {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ (-1) = 1) {m : ℕ} (hm : 1 ≤ m) (f : nebentypusSubmodule q (2 : ℤ) χ)
    (α : SL(2, ℤ)) {s : ℂ} (hs : -(1 / 4 : ℝ) < s.re) (τ : ℍ) :
    UpperHalfPlane.petersson (2 : ℤ) (fun w => poincareWeight2Cont q χ m w s) f.1 (α • τ) =
      conj (poincareWeight2CuspCont q χ α m τ s) *
        ((f.1 : ℍ → ℂ) ∣[(2 : ℤ)] (α : GL (Fin 2) ℝ)) τ * ((τ.im : ℝ) : ℂ) ^ (2 : ℤ) := by
  rw [petersson_slash_sl2z]
  simp only [UpperHalfPlane.petersson]
  have hcusp := poincareWeight2CuspCont_eq_slash_cont hχ hm α τ hs
  change conj (((fun w => poincareWeight2Cont q χ m w s) ∣[(2 : ℤ)] α) τ) * _ * _ = _
  rw [← hcusp]

/-- Uniform bound on `UpperHalfPlane.petersson 2 (P_{2,m,χ}(·, s)) f τ` over ALL `τ ∈ ℍ` and ALL
real `s ∈ [0, 1]`. -/
theorem petersson_poincareCont_uniform_bound {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ (-1) = 1) {m : ℕ} (hm : 1 ≤ m) (f : nebentypusSubmodule q (2 : ℤ) χ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (s : ℝ), 0 ≤ s → s ≤ 1 → ∀ τ : ℍ,
      ‖UpperHalfPlane.petersson (2 : ℤ) (fun w => poincareWeight2Cont q χ m w (s : ℂ)) f.1 τ‖ ≤ B := by
  classical
  let _ : Fintype (SL(2, ℤ) ⧸ Gamma0 q) := Subgroup.fintypeQuotientOfFiniteIndex
  have hcoset_bd : ∀ c : SL(2, ℤ) ⧸ Gamma0 q,
      ∃ Bc : ℝ, 0 ≤ Bc ∧ ∀ (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (τ : ℍ), τ ∈ 𝒟 →
        ‖cosetEval (Gamma0 q)
          (UpperHalfPlane.petersson (2 : ℤ) (fun w => poincareWeight2Cont q χ m w (s : ℂ)) f.1)
          (petersson_poincareCont_gamma0_inv hχ hm f (by simp; linarith)) c τ‖ ≤ Bc := fun c => by
    induction c using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨M, hMnn, hM⟩ := norm_poincareWeight2CuspCont_le_const_on_half χ g⁻¹ hm
      obtain ⟨K, hKnn, hK⟩ := norm_cuspForm_slash_mul_im_sq_bounded_on_fd f.1 g⁻¹
      refine ⟨M * K, mul_nonneg hMnn hKnn, fun s hs0 hs1 τ hτ => ?_⟩
      change ‖UpperHalfPlane.petersson (2 : ℤ) (fun w => poincareWeight2Cont q χ m w (s : ℂ)) f.1 (g⁻¹ • τ)‖ ≤ M * K
      rw [petersson_poincareCont_at_smul hχ hm f g⁻¹ (by simp; linarith) τ,
        norm_mul, norm_mul, Complex.norm_conj, zpow_ofNat, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg τ.im_pos.le, mul_assoc]
      exact mul_le_mul (hM τ (half_le_im_of_mem_fd hτ) s hs0 hs1) (hK τ hτ) (by positivity) hMnn
  choose Bc hBcnn hBc using hcoset_bd
  refine ⟨∑ c : SL(2, ℤ) ⧸ Gamma0 q, Bc c, Finset.sum_nonneg fun c _ => hBcnn c, fun s hs0 hs1 τ => ?_⟩
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd τ
  have hinv := petersson_poincareCont_gamma0_inv hχ hm f (s := (s : ℂ)) (by simp; linarith)
  have hτ_eq : τ = g⁻¹ • (g • τ) := by rw [inv_smul_smul]
  have hval : UpperHalfPlane.petersson (2 : ℤ) (fun w => poincareWeight2Cont q χ m w (s : ℂ)) f.1 τ =
      cosetEval (Gamma0 q)
        (UpperHalfPlane.petersson (2 : ℤ) (fun w => poincareWeight2Cont q χ m w (s : ℂ)) f.1)
        hinv (QuotientGroup.mk g) (g • τ) := by
    conv_lhs => rw [hτ_eq]
    rfl
  rw [hval]
  exact (hBc (QuotientGroup.mk g) s hs0 hs1 (g • τ) hg).trans
    (Finset.single_le_sum (fun c _ => hBcnn c) (Finset.mem_univ _))

/-! ## 3. Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `poincareSeriesWeight2Gamma0 11 1` is a genuine cusp form in `S₂(Γ₀(11))`
with exact `J₁` Kloosterman–Bessel Fourier coefficient at `n = 1`. -/
example :
    RamanujanPeterssonGeneral.coeff (poincareSeriesWeight2Gamma0 11 1 le_rfl) 1 =
      ((((1 : ℝ) / (1 : ℝ)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        ((1 : ℂ) + 2 * π * Complex.I ^ (-(2 : ℤ)) *
          ∑' c : PosMult 11, (kloostermanSum 1 1 c.1 / (c.1 : ℂ)) *
            Complex.besselJ ((1 : ℕ) : ℂ) ((4 * π * Real.sqrt ((1 * 1 : ℕ) : ℝ) / (c.1 : ℝ) : ℝ) : ℂ)) := by
  simpa using coeff_poincareSeriesWeight2Gamma0 11 (m := 1) le_rfl (n := 1) le_rfl

end Foundations.LibGL2.Weight2Petersson
