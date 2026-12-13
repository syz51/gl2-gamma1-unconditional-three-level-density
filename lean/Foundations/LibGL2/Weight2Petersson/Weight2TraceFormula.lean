/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Foundations.LibGL2.PeterssonTrace
import Foundations.LibGL2.Weight2Petersson.Weight2Unfolding
import Foundations.LibGL2Gamma1.Gamma1OneLevelSigmaThree

/-!
# Exact Weight-`2` Petersson Trace Formulas (`Γ₁(q), χ`, `Γ₀(q)`, `Γ₁(q)`) & Unconditional `Weight2Gamma1PeterssonInput` Discharge

Combines the exact weight-`2` Poincaré Fourier expansion (`Weight2CuspForm`) and Hecke `s → 0⁺`
Petersson reproducing formulas (`Weight2Unfolding`) with the unconditional twisted Weil Kloosterman
bound (`CuspedKloostermanWeil.summable_kloostermanChi_besselJ1`) to prove:

* `petersson_trace_weight2_nebentypus` & `petersson_trace_weight2_nebentypus_orthogonal`:
  exact weight-`2` Petersson trace formula on `nebentypusSubmodule q (2 : ℤ) χ`.
* `petersson_offdiag_term_weight2_nebentypus`: harmonic-weighted off-diagonal (`m ≠ n`) Petersson
  identity matching `harmonicWeightNebentypus q 2 χ` and `normHeckeCoeffGamma1`.
* `petersson_trace_weight2_gamma0` & `petersson_trace_weight2_gamma0_orthogonal`:
  exact weight-`2` Petersson trace formula on `CuspForm (Gamma0 q) (2 : ℤ)`.
* `petersson_trace_weight2_gamma1`: exact weight-`2` Petersson trace formula on `CuspForm (Gamma1 q) (2 : ℤ)`.
* `weight2Gamma1PeterssonInput_unconditional`: unconditional zero-hypothesis constructor of
  `LibGL2Gamma1.Weight2Gamma1PeterssonInput Qset B` (ZERO Deligne, ZERO external-hypothesis, ZERO `sorry`).
* `legendreChar5`, `legendreChar5_mem_primParityChars`, and `petersson_trace_level1_weight2`:
  non-vacuous witnesses on `q = 5` (primitive even Legendre symbol `χ₅ ∈ primParityChars 5 2`)
  and `q = 1` (`dim S₂(SL(2, ℤ)) = 0`).
-/

set_option autoImplicit false

namespace Foundations.LibGL2.Weight2Petersson

open MeasureTheory Complex UpperHalfPlane ModularForm ModularGroup CongruenceSubgroup
open Matrix.SpecialLinearGroup Filter Set FormalMath.ModularForms
open Foundations.LibGL2 Foundations.LibGL2Gamma1
open scoped MatrixGroups Modular ModularForm Topology ENNReal NNReal Real ComplexConjugate
open scoped BigOperators InnerProductSpace Classical

/-! ## 1. Abstract Weight-`2` Reproducing-Kernel Trace Core -/

private lemma harmonic_weight_scale_k2 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((((n : ℝ) / (m : ℝ)) ^ (1 / 2 : ℝ) : ℝ) : ℂ)⁻¹ * (4 * π * (m : ℂ))⁻¹ =
      (4 * π * (Real.sqrt ((m * n : ℕ) : ℝ) : ℂ))⁻¹ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hreal : (((n : ℝ) / (m : ℝ)) ^ (1 / 2 : ℝ)) * (4 * π * (m : ℝ)) =
      4 * π * Real.sqrt ((m * n : ℕ) : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div hn_pos.le, Nat.cast_mul, Real.sqrt_mul hm_pos.le]
    have hsm : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
    have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
    field_simp [hsm]
    nlinarith [hsq]
  have hC : ((((n : ℝ) / (m : ℝ)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (4 * π * (m : ℂ)) =
      4 * π * (Real.sqrt ((m * n : ℕ) : ℝ) : ℂ) := by exact_mod_cast hreal
  rw [← mul_inv, hC]

private lemma petersson_trace_weight2_abstract {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E) (a : ℕ → E →ₗ[ℂ] ℂ)
    {m n q_idx : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (P : E) (rhs : ℂ)
    (hrepro : ∀ f : E, ⟪P, f⟫_ℂ = ((q_idx : ℂ)⁻¹ * (1 / (4 * π * (m : ℂ)))) * a m f)
    (hfour : a n P = ((((n : ℝ) / (m : ℝ)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * rhs) :
    (1 / (4 * π * (Real.sqrt ((m * n : ℕ) : ℝ) : ℂ))) * (q_idx : ℂ)⁻¹ *
        (∑ i : ι, conj (a m (b i)) * a n (b i)) = rhs := by
  have hreal : conj ((q_idx : ℂ)⁻¹ * (1 / (4 * π * (m : ℂ)))) =
      (q_idx : ℂ)⁻¹ * (1 / (4 * π * (m : ℂ))) := by
    simp [map_mul, map_inv₀, map_ofNat]
  have hcoeff_P : a n P =
      ((q_idx : ℂ)⁻¹ * (1 / (4 * π * (m : ℂ)))) * ∑ i : ι, conj (a m (b i)) * a n (b i) := by
    conv_lhs => rw [← b.sum_repr' P]
    rw [map_sum]
    calc ∑ i : ι, a n (⟪b i, P⟫_ℂ • b i)
        = ∑ i : ι, (conj ⟪P, b i⟫_ℂ) * a n (b i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul, smul_eq_mul, inner_conj_symm]
      _ = ∑ i : ι, ((q_idx : ℂ)⁻¹ * (1 / (4 * π * (m : ℂ)))) * (conj (a m (b i)) * a n (b i)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hrepro, map_mul, hreal, mul_assoc]
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hnm_ne : ((((n : ℝ) / (m : ℝ)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (div_pos hn_pos hm_pos) _).ne'
  have hmul := congrArg (((((n : ℝ) / (m : ℝ)) ^ (1 / 2 : ℝ) : ℝ) : ℂ)⁻¹ * ·) (hcoeff_P.symm.trans hfour)
  conv_rhs at hmul => rw [← mul_assoc, inv_mul_cancel₀ hnm_ne, one_mul]
  rw [← hmul]
  have hscale := harmonic_weight_scale_k2 hm hn
  calc (1 / (4 * π * (Real.sqrt ((m * n : ℕ) : ℝ) : ℂ))) * (q_idx : ℂ)⁻¹ *
        ∑ i : ι, conj (a m (b i)) * a n (b i)
      = (4 * π * (Real.sqrt ((m * n : ℕ) : ℝ) : ℂ))⁻¹ * (q_idx : ℂ)⁻¹ *
        ∑ i : ι, conj (a m (b i)) * a n (b i) := by rw [one_div]
    _ = (((((n : ℝ) / (m : ℝ)) ^ (1 / 2 : ℝ) : ℝ) : ℂ)⁻¹ * (4 * π * (m : ℂ))⁻¹) *
        (q_idx : ℂ)⁻¹ * ∑ i : ι, conj (a m (b i)) * a n (b i) := by rw [← hscale]
    _ = _ := by rw [one_div]; ring

/-! ## 2. Exact Weight-`2` Petersson Trace on `nebentypusSubmodule`, `Gamma0`, and `Gamma1` -/

/-- **Exact Weight-`2` Petersson Trace Formula on `nebentypusSubmodule q (2 : ℤ) χ`**
(any orthonormal basis `b` wrt `peterssonInnerNorm (Gamma1 q)`). -/
theorem petersson_trace_weight2_nebentypus (q : ℕ) [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ (-1) = 1) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ (nebentypusSubmodule q (2 : ℤ) χ)) :
    (1 / (4 * π * (Real.sqrt ((m * n : ℕ) : ℝ) : ℂ))) * ((Gamma0 q).index : ℂ)⁻¹ *
        (∑ i : ι, conj (RamanujanPeterssonNebentypus.coeff (b i).1 m) *
          RamanujanPeterssonNebentypus.coeff (b i).1 n) =
      (if m = n then (1 : ℂ) else 0) +
        2 * π * Complex.I ^ (-(2 : ℤ)) *
          ∑' c : PosMult q,
            (kloostermanSumChi q χ (m : ℤ) (n : ℤ) c.1 / (c.1 : ℂ)) *
              Complex.besselJ ((1 : ℕ) : ℂ)
                ((4 * π * Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ) : ℝ) : ℂ) :=
  petersson_trace_weight2_abstract b
    (fun r => (coeffGamma1LinearMap q (2 : ℤ) r).comp (nebentypusSubmodule q (2 : ℤ) χ).subtype)
    hm hn (poincareSeriesWeight2Chi q χ hχ m hm) _
    (fun f => peterssonInnerNorm_poincareSeriesWeight2Chi_eq q hχ hm f)
    (coeff_poincareSeriesWeight2Chi q hχ hm hn)

/-- **Orthogonal-Basis Weight-`2` Petersson Trace Formula on `nebentypusSubmodule q (2 : ℤ) χ`:** -/
theorem petersson_trace_weight2_nebentypus_orthogonal (q : ℕ) [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ (-1) = 1) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] (b : ι → nebentypusSubmodule q (2 : ℤ) χ)
    (hne : ∀ i, b i ≠ 0)
    (horth : Pairwise fun i j => ⟪b i, b j⟫_ℂ = 0)
    (hspan : Submodule.span ℂ (Set.range b) = ⊤) :
    (1 / (4 * π * (Real.sqrt ((m * n : ℕ) : ℝ) : ℂ))) * ((Gamma0 q).index : ℂ)⁻¹ *
        (∑ i : ι, conj (RamanujanPeterssonNebentypus.coeff (b i).1 m) *
          RamanujanPeterssonNebentypus.coeff (b i).1 n /
          ((peterssonInnerNorm (Gamma1 q) (2 : ℤ) (b i).1 (b i).1).re : ℂ)) =
      (if m = n then (1 : ℂ) else 0) +
        2 * π * Complex.I ^ (-(2 : ℤ)) *
          ∑' c : PosMult q,
            (kloostermanSumChi q χ (m : ℤ) (n : ℤ) c.1 / (c.1 : ℂ)) *
              Complex.besselJ ((1 : ℕ) : ℂ)
                ((4 * π * Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ) : ℝ) : ℂ) := by
  classical
  have hnorm_pos : ∀ i : ι, 0 < ‖b i‖ := fun i => norm_pos_iff.mpr (hne i)
  let e : ι → nebentypusSubmodule q (2 : ℤ) χ := fun i => ((‖b i‖ : ℂ)⁻¹) • b i
  have hon : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]; intro i j
    change ⟪((‖b i‖ : ℂ)⁻¹) • (b i).1, ((‖b j‖ : ℂ)⁻¹) • (b j).1⟫_ℂ = if i = j then 1 else 0
    rw [inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal]
    by_cases hij : i = j
    · subst hij
      have hsq : ⟪(b i).1, (b i).1⟫_ℂ = (‖b i‖ : ℂ) ^ 2 := by
        change ⟪b i, b i⟫_ℂ = _; rw [inner_self_eq_norm_sq_to_K]; simp
      have hn0 : (‖b i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hnorm_pos i).ne'
      rw [ite_eq_left rfl, hsq]; field_simp [hn0]
    · have h0 : ⟪(b i).1, (b j).1⟫_ℂ = 0 := horth hij
      rw [ite_eq_right hij, h0, mul_zero, mul_zero]
  have hspan_e : ⊤ ≤ Submodule.span ℂ (Set.range e) := by
    rw [← hspan, Submodule.span_le]; rintro _ ⟨i, rfl⟩
    have hb_eq : b i = (‖b i‖ : ℂ) • e i := by
      simp only [e, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hnorm_pos i).ne'), one_smul]
    rw [hb_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let ob : OrthonormalBasis ι ℂ (nebentypusSubmodule q (2 : ℤ) χ) :=
    OrthonormalBasis.mkOfOrthogonalEqBot hon
      ((Submodule.eq_bot_iff _).mpr fun x hx => inner_self_eq_zero.mp (hx x (hspan_e trivial)))
  have htr := petersson_trace_weight2_nebentypus q hχ hm hn ob
  rw [← htr]; congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hob_i : ob i = e i := by simp [ob]
  have hsmul_m := map_smul (coeffGamma1LinearMap q (2 : ℤ) m) ((‖b i‖ : ℂ)⁻¹) (b i).1
  have hsmul_n := map_smul (coeffGamma1LinearMap q (2 : ℤ) n) ((‖b i‖ : ℂ)⁻¹) (b i).1
  have hsq_re : ((peterssonInnerNorm (Gamma1 q) (2 : ℤ) (b i).1 (b i).1).re : ℂ) = (‖b i‖ : ℂ) ^ 2 := by
    have h1 : ⟪b i, b i⟫_ℂ = (‖b i‖ : ℂ) ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; simp
    have h2 : peterssonInnerNorm (Gamma1 q) (2 : ℤ) (b i).1 (b i).1 = ⟪b i, b i⟫_ℂ := rfl
    have hre := congrArg Complex.re (h2.trans h1)
    have hreal : ((‖b i‖ : ℂ) ^ 2).re = ‖b i‖ ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hreal] at hre; rw [hre, Complex.ofReal_pow]
  rw [hsq_re, hob_i]
  change conj (RamanujanPeterssonNebentypus.coeff (b i).1 m) *
      RamanujanPeterssonNebentypus.coeff (b i).1 n / (‖b i‖ : ℂ) ^ 2 =
    conj (coeffGamma1LinearMap q (2 : ℤ) m (((‖b i‖ : ℂ)⁻¹) • (b i).1)) *
      coeffGamma1LinearMap q (2 : ℤ) n (((‖b i‖ : ℂ)⁻¹) • (b i).1)
  rw [hsmul_m, hsmul_n, smul_eq_mul, smul_eq_mul, map_mul, map_inv₀, Complex.conj_ofReal]
  change conj (RamanujanPeterssonNebentypus.coeff (b i).1 m) *
      RamanujanPeterssonNebentypus.coeff (b i).1 n / (‖b i‖ : ℂ) ^ 2 =
    ((‖b i‖ : ℂ)⁻¹ * conj (RamanujanPeterssonNebentypus.coeff (b i).1 m)) *
      ((‖b i‖ : ℂ)⁻¹ * RamanujanPeterssonNebentypus.coeff (b i).1 n)
  rw [div_eq_mul_inv, sq, mul_inv]; ring

/-- **Exact Harmonic-Weighted Off-Diagonal Weight-`2` Petersson Identity on `S₂(Γ₁(q), χ)`**
(matches `LibGL2Gamma1.ReducedFractionPetersson.petersson_offdiag_term_nebentypus` at `k = 2`). -/
theorem petersson_offdiag_term_weight2_nebentypus (q : ℕ) [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ (-1) = 1) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hne_mn : m ≠ n) {ι : Type*} [Fintype ι] (b : ι → nebentypusSubmodule q ((2 : ℕ) : ℤ) χ)
    (hne : ∀ i, b i ≠ 0) (horth : Pairwise fun i j => ⟪b i, b j⟫_ℂ = 0)
    (hspan : Submodule.span ℂ (Set.range b) = ⊤) :
    ∑ i : ι, (harmonicWeightNebentypus q 2 χ (b i) : ℂ) *
        conj (normHeckeCoeffGamma1 (b i).1 m) * normHeckeCoeffGamma1 (b i).1 n =
      2 * π * Complex.I ^ (-(2 : ℤ)) *
        ∑' c : PosMult q,
          (kloostermanSumChi q χ (m : ℤ) (n : ℤ) c.1 / (c.1 : ℂ)) *
            Complex.besselJ ((1 : ℕ) : ℂ)
              ((4 * π * Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ) : ℝ) : ℂ) := by
  have htr := petersson_trace_weight2_nebentypus_orthogonal q hχ hm hn b hne horth hspan
  simp only [hne_mn, ↓reduceIte, zero_add] at htr
  rw [← htr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ne : m ≠ 0 := by omega
  have hn_ne : n ≠ 0 := by omega
  have hsqrt : (Real.sqrt ((m * n : ℕ) : ℝ) : ℂ) =
      (((m : ℝ) ^ ((((2 : ℕ) : ℝ) - 1) / 2) : ℝ) : ℂ) *
        (((n : ℝ) ^ ((((2 : ℕ) : ℝ) - 1) / 2) : ℝ) : ℂ) := by
    have hR : Real.sqrt ((m * n : ℕ) : ℝ) =
        (m : ℝ) ^ ((((2 : ℕ) : ℝ) - 1) / 2) * (n : ℝ) ^ ((((2 : ℕ) : ℝ) - 1) / 2) := by
      rw [Nat.cast_mul, Real.sqrt_mul hm_pos.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
      congr 2 <;> norm_num
    exact_mod_cast hR
  simp only [harmonicWeightNebentypus, normHeckeCoeffGamma1, hm_ne, hn_ne, ↓reduceIte, map_div₀,
    Complex.conj_ofReal, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_one, Nat.sub_self, Nat.factorial_zero,
    Nat.cast_one]
  rw [hsqrt, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]
  have hnorm_eq : (peterssonInnerNorm (Gamma1 q) ((2 : ℕ) : ℤ) (b i).1 (b i).1).re =
      (peterssonInnerNorm (Gamma1 q) (2 : ℤ) (b i).1 (b i).1).re := rfl
  rw [hnorm_eq]
  ring_nf

/-- **Exact Weight-`2` Petersson Trace Formula on `CuspForm (Gamma0 q) (2 : ℤ)`**
(any orthonormal basis `b` wrt `peterssonInnerNorm (Gamma0 q)`, for automorphic family / automorphic trace / automorphic family-Holo`). -/
theorem petersson_trace_weight2_gamma0 (q : ℕ) [NeZero q] {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ (CuspForm (Gamma0 q) (2 : ℤ))) :
    (1 / (4 * π * (Real.sqrt ((m * n : ℕ) : ℝ) : ℂ))) * ((Gamma0 q).index : ℂ)⁻¹ *
        (∑ i : ι, conj (RamanujanPeterssonGeneral.coeff (b i) m) *
          RamanujanPeterssonGeneral.coeff (b i) n) =
      (if m = n then (1 : ℂ) else 0) +
        2 * π * Complex.I ^ (-(2 : ℤ)) *
          ∑' c : PosMult q,
            (kloostermanSum (m : ℤ) (n : ℤ) c.1 / (c.1 : ℂ)) *
              Complex.besselJ ((1 : ℕ) : ℂ)
                ((4 * π * Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ) : ℝ) : ℂ) := by
  have hidx_ne : ((Gamma0 q).index : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Subgroup.FiniteIndex.index_ne_zero
  refine petersson_trace_weight2_abstract b (coeffGamma0LinearMap q (2 : ℤ)) hm hn
    (poincareSeriesWeight2Gamma0 q m hm) _ (fun f => ?_) (coeff_poincareSeriesWeight2Gamma0 q hm hn)
  have h := peterssonInner_poincareSeriesWeight2Gamma0_eq q hm f
  rw [peterssonInner_gamma0_eq_index_mul] at h
  have hmul := congrArg (((Gamma0 q).index : ℂ)⁻¹ * ·) h
  rwa [← mul_assoc, inv_mul_cancel₀ hidx_ne, one_mul, ← mul_assoc] at hmul

/-- **Orthogonal-Basis Weight-`2` Petersson Trace Formula on `CuspForm (Gamma0 q) (2 : ℤ)`**
(explicit harmonic weights `1 / ⟨b_i, b_i⟩_{Γ₀(q)}` for any orthogonal spanning basis `b`,
such as a Hecke eigenbasis normalized with `a_1(b_i) = 1`). -/
theorem petersson_trace_weight2_gamma0_orthogonal (q : ℕ) [NeZero q] {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] (b : ι → CuspForm (Gamma0 q) (2 : ℤ))
    (hne : ∀ i, b i ≠ 0)
    (horth : Pairwise fun i j => peterssonInner (Gamma0 q) (2 : ℤ) (b i) (b j) = 0)
    (hspan : Submodule.span ℂ (Set.range b) = ⊤) :
    (1 / (4 * π * (Real.sqrt ((m * n : ℕ) : ℝ) : ℂ))) *
        (∑ i : ι, conj (RamanujanPeterssonGeneral.coeff (b i) m) *
          RamanujanPeterssonGeneral.coeff (b i) n /
          peterssonInner (Gamma0 q) (2 : ℤ) (b i) (b i)) =
      (if m = n then (1 : ℂ) else 0) +
        2 * π * Complex.I ^ (-(2 : ℤ)) *
          ∑' c : PosMult q,
            (kloostermanSum (m : ℤ) (n : ℤ) c.1 / (c.1 : ℂ)) *
              Complex.besselJ ((1 : ℕ) : ℂ)
                ((4 * π * Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ) : ℝ) : ℂ) := by
  classical
  have hnorm_pos : ∀ i : ι, 0 < ‖b i‖ := fun i => norm_pos_iff.mpr (hne i)
  let e : ι → CuspForm (Gamma0 q) (2 : ℤ) := fun i => ((‖b i‖ : ℂ)⁻¹) • b i
  have hon : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]; intro i j
    simp only [e, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal]
    by_cases hij : i = j
    · subst hij
      have hsq : ⟪b i, b i⟫_ℂ = (‖b i‖ : ℂ) ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; simp
      have hn0 : (‖b i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hnorm_pos i).ne'
      simp only [↓reduceIte, hsq]; field_simp [hn0]
    · simp only [hij, ↓reduceIte]
      have h0 : ⟪b i, b j⟫_ℂ = 0 := by
        have h : peterssonInner (Gamma0 q) (2 : ℤ) (b i) (b j) = 0 := horth hij
        rw [peterssonInner_gamma0_eq_index_mul] at h
        exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr Subgroup.FiniteIndex.index_ne_zero)
      rw [h0, mul_zero, mul_zero]
  have hspan_e : ⊤ ≤ Submodule.span ℂ (Set.range e) := by
    rw [← hspan, Submodule.span_le]; rintro _ ⟨i, rfl⟩
    have hb_eq : b i = (‖b i‖ : ℂ) • e i := by
      simp only [e, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hnorm_pos i).ne'), one_smul]
    rw [hb_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let ob : OrthonormalBasis ι ℂ (CuspForm (Gamma0 q) (2 : ℤ)) :=
    OrthonormalBasis.mkOfOrthogonalEqBot hon
      ((Submodule.eq_bot_iff _).mpr fun x hx => inner_self_eq_zero.mp (hx x (hspan_e trivial)))
  have htr := petersson_trace_weight2_gamma0 q hm hn ob
  rw [← htr, mul_assoc (1 / (4 * π * (Real.sqrt ((m * n : ℕ) : ℝ) : ℂ)))]
  congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hob_i : ob i = e i := by simp [ob]
  have hsmul_m := map_smul (coeffGamma0LinearMap q (2 : ℤ) m) ((‖b i‖ : ℂ)⁻¹) (b i)
  have hsmul_n := map_smul (coeffGamma0LinearMap q (2 : ℤ) n) ((‖b i‖ : ℂ)⁻¹) (b i)
  change conj (RamanujanPeterssonGeneral.coeff (b i) m) * RamanujanPeterssonGeneral.coeff (b i) n /
      peterssonInner (Gamma0 q) (2 : ℤ) (b i) (b i) =
    ((Gamma0 q).index : ℂ)⁻¹ *
      (conj (RamanujanPeterssonGeneral.coeff (ob i) m) * RamanujanPeterssonGeneral.coeff (ob i) n)
  rw [hob_i, show e i = ((‖b i‖ : ℂ)⁻¹) • b i from rfl]
  change _ = ((Gamma0 q).index : ℂ)⁻¹ *
    (conj (coeffGamma0LinearMap q (2 : ℤ) m (((‖b i‖ : ℂ)⁻¹) • b i)) *
      coeffGamma0LinearMap q (2 : ℤ) n (((‖b i‖ : ℂ)⁻¹) • b i))
  rw [hsmul_m, hsmul_n, smul_eq_mul, smul_eq_mul, map_mul, map_inv₀, Complex.conj_ofReal,
    peterssonInner_gamma0_eq_index_mul]
  have hsq : peterssonInnerNorm (Gamma0 q) (2 : ℤ) (b i) (b i) = (‖b i‖ : ℂ) ^ 2 := by
    change ⟪b i, b i⟫_ℂ = _; rw [inner_self_eq_norm_sq_to_K]; simp
  rw [hsq, div_eq_mul_inv, mul_inv]
  change conj (RamanujanPeterssonGeneral.coeff (b i) m) * RamanujanPeterssonGeneral.coeff (b i) n *
      (((Gamma0 q).index : ℂ)⁻¹ * ((‖b i‖ : ℂ) ^ 2)⁻¹) =
    ((Gamma0 q).index : ℂ)⁻¹ * (((‖b i‖ : ℂ)⁻¹ * conj (RamanujanPeterssonGeneral.coeff (b i) m)) *
      ((‖b i‖ : ℂ)⁻¹ * RamanujanPeterssonGeneral.coeff (b i) n))
  ring

/-- Weight-`2` full `Γ₁(q)` Poincaré series summed over even Dirichlet characters mod `q`. -/
noncomputable def poincareSeriesWeight2Gamma1 (q : ℕ) [NeZero q] (m : ℕ) (hm : 1 ≤ m) :
    CuspForm (Gamma1 q) (2 : ℤ) :=
  letI := Classical.decEq ℂ
  ∑ χ : DirichletCharacter ℂ q,
    if hχ : χ (-1) = 1 then (poincareSeriesWeight2Chi q χ hχ m hm).1 else 0

/-- **Exact Weight-`2` Petersson Trace Formula on `CuspForm (Gamma1 q) (2 : ℤ)`:** -/
theorem petersson_trace_weight2_gamma1 (q : ℕ) [NeZero q] {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ (CuspForm (Gamma1 q) (2 : ℤ))) :
    (1 / (4 * π * (Real.sqrt ((m * n : ℕ) : ℝ) : ℂ))) * ((Gamma0 q).index : ℂ)⁻¹ *
        (∑ i : ι, conj (RamanujanPeterssonNebentypus.coeff (b i) m) *
          RamanujanPeterssonNebentypus.coeff (b i) n) =
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ (-1) = 1),
        ((if m = n then (1 : ℂ) else 0) +
          2 * π * Complex.I ^ (-(2 : ℤ)) *
            ∑' c : PosMult q,
              (kloostermanSumChi q χ (m : ℤ) (n : ℤ) c.1 / (c.1 : ℂ)) *
                Complex.besselJ ((1 : ℕ) : ℂ)
                  ((4 * π * Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ) : ℝ) : ℂ)) := by
  classical
  refine petersson_trace_weight2_abstract b (coeffGamma1LinearMap q (2 : ℤ)) hm hn
    (poincareSeriesWeight2Gamma1 q m hm) _ ?_ ?_
  · intro f
    have hf_sum : f = ∑ ψ : DirichletCharacter ℂ q, (nebentypusProj q (2 : ℤ) ψ f).1 :=
      (sum_nebentypusProj_eq f).symm
    rw [poincareSeriesWeight2Gamma1, sum_inner]
    have hterm : ∀ χ : DirichletCharacter ℂ q,
        ⟪(if hχ : χ (-1) = 1 then (poincareSeriesWeight2Chi q χ hχ m hm).1 else 0), f⟫_ℂ =
          (((Gamma0 q).index : ℂ)⁻¹ * (1 / (4 * π * (m : ℂ)))) *
            coeffGamma1LinearMap q (2 : ℤ) m (nebentypusProj q (2 : ℤ) χ f).1 := fun χ => by
      by_cases hχ : χ (-1) = 1
      · simp only [hχ, ↓reduceDIte]
        conv_lhs => rw [hf_sum]
        rw [inner_sum, Finset.sum_eq_single χ
          (fun ψ _ hne => show ⟪(poincareSeriesWeight2Chi q χ hχ m hm).1, (nebentypusProj q (2 : ℤ) ψ f).1⟫_ℂ = 0 from
            peterssonInnerNorm_nebentypus_eq_zero_of_ne (Ne.symm hne) _ _)
          (fun h => absurd (Finset.mem_univ χ) h)]
        exact peterssonInnerNorm_poincareSeriesWeight2Chi_eq q hχ hm (nebentypusProj q (2 : ℤ) χ f)
      · simp only [hχ, ↓reduceDIte, inner_zero_left]
        have hpar : χ (-1) ≠ (-1 : ℂ) ^ (2 : ℕ) := by simpa using hχ
        rw [eq_zero_of_nebentypus_parity_ne hpar (nebentypusProj q (2 : ℤ) χ f), map_zero, mul_zero]
    simp_rw [hterm]
    rw [← Finset.mul_sum, ← map_sum, ← hf_sum]
  · rw [poincareSeriesWeight2Gamma1, map_sum, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun χ _ => ?_
    by_cases hχ : χ (-1) = 1
    · simp only [hχ, ↓reduceDIte, ↓reduceIte]
      exact coeff_poincareSeriesWeight2Chi q hχ hm hn
    · simp only [hχ, ↓reduceDIte, ↓reduceIte, map_zero]

/-! ## 3. Unconditional Discharge of `Weight2Gamma1PeterssonInput` (Zero Deligne, Zero external-hypothesis) -/

/-- **Unconditional Weight-`2` `Gamma1` Petersson Input :**
Constructs `LibGL2Gamma1.Weight2Gamma1PeterssonInput Qset B` unconditionally for EVERY finite set
`Qset` of positive levels and EVERY orthogonal normalized spanning basis bundle `B : Gamma1CuspBasis 2 Qset`,
combining `petersson_offdiag_term_weight2_nebentypus` with unconditional absolute convergence
`summable_kloostermanChi_besselJ1` (derived from `StepanovWeil.DischargeCore`). -/
theorem weight2Gamma1PeterssonInput_unconditional
    (Qset : Finset ℕ) (_hQ : ∀ q ∈ Qset, 1 ≤ q) (B : Gamma1CuspBasis 2 Qset) :
    Weight2Gamma1PeterssonInput Qset B := by
  refine ⟨?_⟩
  intro q hq _ χ hχ m_pet n hm_pet hn hne
  have hχ_par : χ (-1) = 1 := by
    have h := (Finset.mem_filter.mp hχ).2.2
    simpa using h
  have hsum : Summable fun c : PosMult q =>
      (kloostermanSumChi q χ (m_pet : ℤ) (n : ℤ) c.1 / (c.1 : ℂ)) *
        Complex.besselJ ((1 : ℕ) : ℂ)
          ((4 * π * Real.sqrt ((m_pet * n : ℕ) : ℝ) / (c.1 : ℝ) : ℝ) : ℂ) :=
    summable_kloostermanChi_besselJ1 χ hm_pet n
  have htend : Tendsto (fun K : ℕ =>
      2 * π * Complex.I ^ (-(2 : ℤ)) *
        ∑ c ∈ (Finset.Ico 1 (2 ^ K)).filter (fun c => q ∣ c),
          (kloostermanSumChi q χ (m_pet : ℤ) (n : ℤ) c / (c : ℂ)) *
            Complex.besselJ ((1 : ℕ) : ℂ)
              ((4 * π * Real.sqrt ((m_pet * n : ℕ) : ℝ) / (c : ℝ) : ℝ) : ℂ))
      atTop (nhds (2 * π * Complex.I ^ (-(2 : ℤ)) *
        ∑' c : PosMult q, (kloostermanSumChi q χ (m_pet : ℤ) (n : ℤ) c.1 / (c.1 : ℂ)) *
          Complex.besselJ ((1 : ℕ) : ℂ)
            ((4 * π * Real.sqrt ((m_pet * n : ℕ) : ℝ) / (c.1 : ℝ) : ℝ) : ℂ))) :=
    tendsto_const_nhds.mul (tendsto_posMult_dyadic_cutoff hsum)
  have htr := petersson_offdiag_term_weight2_nebentypus q hχ_par hm_pet hn hne (B.b q χ)
    (B.hne q hq χ hχ) (B.horth q hq χ hχ) (B.hspan q hq χ hχ)
  rw [← htr] at htend
  exact htend

/-! ## 4. Non-Vacuous Witnesses: Primitive Even `χ₅ ∈ primParityChars 5 2` & Level-1 `k = 2` Cancellation -/

private def legendreChar5Int (x : ZMod 5) : ℤ :=
  if x = 0 then 0 else if x = 1 ∨ x = 4 then 1 else -1

/-- Explicit primitive even quadratic Dirichlet character `χ₅` (Legendre symbol) mod `5`:
`χ₅(0) = 0`, `χ₅(1) = χ₅(4) = 1`, `χ₅(2) = χ₅(3) = -1`. -/
def legendreChar5 : DirichletCharacter ℂ 5 where
  toFun x := (legendreChar5Int x : ℂ)
  map_one' := by
    have h : legendreChar5Int 1 = 1 := by decide
    simp [h]
  map_mul' a b := by
    have h : legendreChar5Int (a * b) = legendreChar5Int a * legendreChar5Int b := by
      revert a b; decide
    exact_mod_cast h
  map_nonunit' a ha := by
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have h0 : a = 0 := by by_contra hne; exact ha (isUnit_iff_ne_zero.mpr hne)
    subst h0
    change (legendreChar5Int 0 : ℂ) = 0
    have h : legendreChar5Int 0 = 0 := rfl
    simp [h]

lemma legendreChar5_even : legendreChar5 (-1) = 1 := by
  have h : legendreChar5Int (-1) = 1 := by decide
  change (legendreChar5Int (-1) : ℂ) = 1
  simp [h]

lemma legendreChar5_two : legendreChar5 (2 : ZMod 5) = -1 := by
  have h : legendreChar5Int 2 = -1 := by decide
  change (legendreChar5Int 2 : ℂ) = -1
  simp [h]

/-- `legendreChar5` is a genuine primitive Dirichlet character mod `5`. -/
theorem legendreChar5_isPrimitive : legendreChar5.IsPrimitive := by
  rw [DirichletCharacter.IsPrimitive]
  have hdvd : legendreChar5.conductor ∣ 5 := legendreChar5.conductor_dvd_level
  rcases (Nat.dvd_prime Nat.prime_five).mp hdvd with h1 | h5
  · exfalso
    have heq1 : legendreChar5 = 1 := DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1
    have h2u : IsUnit (2 : ZMod 5) := (ZMod.isUnit_iff_coprime 2 5).mpr (by decide)
    have hval := congrArg (fun χ : DirichletCharacter ℂ 5 => χ (2 : ZMod 5)) heq1
    rw [legendreChar5_two, MulChar.one_apply h2u] at hval
    norm_num at hval
  · exact h5

/-- Non-vacuity of `primParityChars 5 2`: `legendreChar5 ∈ primParityChars 5 2`. -/
theorem legendreChar5_mem_primParityChars : legendreChar5 ∈ primParityChars 5 2 := by
  unfold primParityChars
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, legendreChar5_isPrimitive, ?_⟩
  simpa using legendreChar5_even

private lemma gamma0_one_eq_SL_w2 : (Gamma0 1 : Subgroup (GL (Fin 2) ℝ)) = 𝒮ℒ := by
  ext g; simp only [Subgroup.mem_map, MonoidHom.mem_range]; constructor
  · rintro ⟨γ, _, rfl⟩; exact ⟨γ, rfl⟩
  · rintro ⟨γ, rfl⟩; exact ⟨γ, by rw [Gamma0_mem]; exact Subsingleton.elim _ _, rfl⟩

private def cuspFormGamma0OneToSLW2 {k : ℤ} (f : CuspForm (Gamma0 1) k) : CuspForm 𝒮ℒ k where
  toFun := f
  slash_action_eq' g hg := f.slash_action_eq' g (by rw [gamma0_one_eq_SL_w2]; exact hg)
  holo' := f.holo'
  zero_at_cusps' {c} hc γ hγ := f.zero_at_cusps' (by rwa [gamma0_one_eq_SL_w2]) γ hγ

/-- **Exact Level-1 Weight-`2` Kloosterman–Bessel Cancellation (`S₂(SL(2, ℤ)) = {0}`):**
`1 - 2π ∑'_{c ≥ 1} (S(1, 1; c) / c) J₁(4π / c) = 0`. -/
theorem petersson_trace_level1_weight2 :
    1 - 2 * π * ∑' c : PosMult 1,
      (kloostermanSum 1 1 c.1 / (c.1 : ℂ)) *
        Complex.besselJ ((1 : ℕ) : ℂ) ((4 * π / (c.1 : ℝ) : ℝ) : ℂ) = 0 := by
  have hall_zero : ∀ f : CuspForm (Gamma0 1) 2, f = 0 := fun f => by
    have h0 := ModularFormClass.levelOne_neg_weight_eq_zero (k := (2 : ℤ) - 12) (by norm_num)
      (CuspForm.discriminantEquiv (cuspFormGamma0OneToSLW2 f))
    ext z
    have hz : f z / ModularForm.discriminant z = 0 := congrFun h0 z
    exact (div_eq_zero_iff.mp hz).resolve_right (ModularForm.discriminant_ne_zero z)
  let b : Fin 0 → CuspForm (Gamma0 1) 2 := Fin.elim0
  have htr := petersson_trace_weight2_gamma0_orthogonal 1 (m := 1) le_rfl (n := 1) le_rfl
    b (fun i => i.elim0) (fun i => i.elim0) (by
      rw [eq_top_iff]; intro f _; rw [hall_zero f]; exact Submodule.zero_mem _)
  have hI2 : (Complex.I : ℂ) ^ (-(2 : ℤ)) = -1 := by
    rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, Complex.I_sq, inv_neg, inv_one]
  have h0 : (1 : ℂ) + 2 * π * (-1 : ℂ) * ∑' c : PosMult 1,
      (kloostermanSum 1 1 c.1 / (c.1 : ℂ)) *
        Complex.besselJ ((1 : ℕ) : ℂ) ((4 * π / (c.1 : ℝ) : ℝ) : ℂ) = 0 := by
    simpa [hI2] using htr.symm
  linear_combination h0

/-- Concrete non-vacuity witness (`non-vacuity witness check`): simultaneous verification of
(1) `legendreChar5 ∈ primParityChars 5 2` (genuinely nonempty primitive even character set!),
(2) `weight2Gamma1PeterssonInput_unconditional` on `Qset = {5}` applied directly at `χ = legendreChar5`,
and (3) exact level-1 weight-`2` Kloosterman–Bessel cancellation `1 - 2π ∑' (S(1,1;c)/c) J₁(4π/c) = 0`. -/
example (B5 : Gamma1CuspBasis 2 {5}) :
    legendreChar5 ∈ primParityChars 5 2 ∧
    Tendsto (fun K : ℕ =>
      2 * π * Complex.I ^ (-(2 : ℤ)) *
        ∑ c ∈ (Finset.Ico 1 (2 ^ K)).filter (fun c => 5 ∣ c),
          (kloostermanSumChi 5 legendreChar5 (1 : ℤ) (2 : ℤ) c / (c : ℂ)) *
            Complex.besselJ ((1 : ℕ) : ℂ) ((4 * π * Real.sqrt ((1 * 2 : ℕ) : ℝ) / (c : ℝ) : ℝ) : ℂ))
      atTop (nhds (∑ i : B5.ι 5 legendreChar5,
        (harmonicWeightNebentypus 5 2 legendreChar5 (B5.b 5 legendreChar5 i) : ℂ) *
          conj (normHeckeCoeffGamma1 (B5.b 5 legendreChar5 i).1 1) *
          normHeckeCoeffGamma1 (B5.b 5 legendreChar5 i).1 2)) ∧
    (1 - 2 * π * ∑' c : PosMult 1,
      (kloostermanSum 1 1 c.1 / (c.1 : ℂ)) *
        Complex.besselJ ((1 : ℕ) : ℂ) ((4 * π / (c.1 : ℝ) : ℝ) : ℂ) = 0) :=
  ⟨legendreChar5_mem_primParityChars,
   (weight2Gamma1PeterssonInput_unconditional {5} (by decide) B5).petersson_k2_cutoff 5
     (Finset.mem_singleton_self 5) legendreChar5 legendreChar5_mem_primParityChars
     (m_pet := 1) (n := 2) le_rfl (by omega) (by omega),
   petersson_trace_level1_weight2⟩

end Foundations.LibGL2.Weight2Petersson
