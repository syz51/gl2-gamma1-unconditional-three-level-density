/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-GL2` :
Exact Petersson Trace Formula for `nebentypusSubmodule q k χ`, `CuspForm (Gamma0 q) k`, and
`CuspForm (Gamma1 q) k`, Weil-bound off-diagonal estimate, and concrete level-1 `k = 4` (`S₄ = 0`)
and `k = 12` (`Δ`) witnesses.
-/
import Foundations.LibGL2.DiamondDecomposition
import Foundations.LibGL2.KloostermanWeil
import Foundations.LibGL2.PoincareFourier
import Foundations.LibGL2.PoincareUnfolding
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.NumberTheory.ModularForms.LevelOne.Basic
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

set_option autoImplicit false

namespace Foundations.LibGL2

open MeasureTheory Complex UpperHalfPlane ModularForm ModularGroup CongruenceSubgroup
open Matrix.SpecialLinearGroup Filter Set FormalMath.ModularForms
open scoped MatrixGroups Modular ModularForm Topology ENNReal NNReal Real ComplexConjugate
open scoped BigOperators InnerProductSpace

/-! ## 1. Fourier Coefficient Linear Maps & Abstract Petersson Trace Core -/

/-- `n`-th Fourier coefficient as a `ℂ`-linear functional on `CuspForm (Gamma1 q) k`. -/
noncomputable def coeffGamma1LinearMap (q : ℕ) [NeZero q] (k : ℤ) (n : ℕ) :
    CuspForm (Gamma1 q) k →ₗ[ℂ] ℂ where
  toFun f := RamanujanPeterssonNebentypus.coeff f n
  map_add' f g := by
    change (qExpansion 1 (⇑f + ⇑g)).coeff n = (qExpansion 1 f).coeff n + (qExpansion 1 g).coeff n
    rw [ModularForm.qExpansion_add one_pos (one_mem_strictPeriods_gamma1 q), map_add]
  map_smul' c f := by
    change (qExpansion 1 (c • ⇑f)).coeff n = c * (qExpansion 1 f).coeff n
    rw [ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_gamma1 q), map_smul, smul_eq_mul]

/-- `n`-th Fourier coefficient as a `ℂ`-linear functional on `CuspForm (Gamma0 q) k`. -/
noncomputable def coeffGamma0LinearMap (q : ℕ) [NeZero q] (k : ℤ) (n : ℕ) :
    CuspForm (Gamma0 q) k →ₗ[ℂ] ℂ where
  toFun f := RamanujanPeterssonGeneral.coeff f n
  map_add' f g := by
    change (qExpansion 1 (⇑f + ⇑g)).coeff n = (qExpansion 1 f).coeff n + (qExpansion 1 g).coeff n
    rw [ModularForm.qExpansion_add one_pos (one_mem_strictPeriods_gamma0 q), map_add]
  map_smul' c f := by
    change (qExpansion 1 (c • ⇑f)).coeff n = c * (qExpansion 1 f).coeff n
    rw [ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_gamma0 q), map_smul, smul_eq_mul]

/-- Harmonic-weight scaling identity:
`((n / m)^((k - 1)/2))⁻¹ * (4π m)^(-(k - 1)) = (4π √(mn))^(-(k - 1))`. -/
private lemma harmonic_weight_scale {k m n : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((((n : ℝ) / (m : ℝ)) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)⁻¹ *
        ((4 * π * (m : ℂ)) ^ (k - 1))⁻¹ =
      ((4 * π * (Real.sqrt ((m * n : ℕ) : ℝ) : ℂ)) ^ (k - 1))⁻¹ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hreal : (((n : ℝ) / (m : ℝ)) ^ (((k : ℝ) - 1) / 2)) * (4 * π * (m : ℝ)) ^ (k - 1) =
      (4 * π * Real.sqrt ((m * n : ℕ) : ℝ)) ^ (k - 1) := by
    have hsqrt_pow : (Real.sqrt ((m * n : ℕ) : ℝ)) ^ (k - 1) =
        (m : ℝ) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ (((k : ℝ) - 1) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
        Nat.cast_mul, Real.mul_rpow hm_pos.le hn_pos.le]
      have hexp : (1 / 2 : ℝ) * ((k - 1 : ℕ) : ℝ) = ((k : ℝ) - 1) / 2 := by
        rw [Nat.cast_sub hk]; push_cast; ring
      rw [hexp]
    have hm_split : (m : ℝ) ^ (k - 1) / (m : ℝ) ^ (((k : ℝ) - 1) / 2) = (m : ℝ) ^ (((k : ℝ) - 1) / 2) := by
      rw [div_eq_mul_inv, ← Real.rpow_natCast (m : ℝ) (k - 1), ← Real.rpow_neg hm_pos.le,
        ← Real.rpow_add hm_pos]
      congr 1; rw [Nat.cast_sub hk]; push_cast; ring
    rw [Real.div_rpow hn_pos.le hm_pos.le, mul_pow, mul_pow, mul_pow, mul_pow, hsqrt_pow]
    calc (n : ℝ) ^ (((k : ℝ) - 1) / 2) / (m : ℝ) ^ (((k : ℝ) - 1) / 2) *
          ((4 : ℝ) ^ (k - 1) * π ^ (k - 1) * (m : ℝ) ^ (k - 1))
        = (4 : ℝ) ^ (k - 1) * π ^ (k - 1) * ((m : ℝ) ^ (k - 1) / (m : ℝ) ^ (((k : ℝ) - 1) / 2)) *
            (n : ℝ) ^ (((k : ℝ) - 1) / 2) := by ring
      _ = (4 : ℝ) ^ (k - 1) * π ^ (k - 1) * ((m : ℝ) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ (((k : ℝ) - 1) / 2)) := by
            rw [hm_split]; ring
  have hC : ((((n : ℝ) / (m : ℝ)) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) * (4 * π * (m : ℂ)) ^ (k - 1) =
      (4 * π * (Real.sqrt ((m * n : ℕ) : ℝ) : ℂ)) ^ (k - 1) := by exact_mod_cast hreal
  rw [← mul_inv, mul_comm, ← hC]; ring_nf

/-- Abstract reproducing-kernel trace lemma unifying `nebentypusSubmodule`, `Gamma0`, and `Gamma1`. -/
private lemma petersson_trace_abstract {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E) (a : ℕ → E →ₗ[ℂ] ℂ)
    {k m n q_idx : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (P : E) (rhs : ℂ)
    (hrepro : ∀ f : E, ⟪P, f⟫_ℂ =
      ((q_idx : ℂ)⁻¹ * (((k - 2).factorial : ℂ) / (4 * π * (m : ℂ)) ^ (k - 1))) * a m f)
    (hfour : a n P = ((((n : ℝ) / (m : ℝ)) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) * rhs) :
    (((k - 2).factorial : ℂ) / (4 * π * (Real.sqrt ((m * n : ℕ) : ℝ) : ℂ)) ^ (k - 1)) *
        (q_idx : ℂ)⁻¹ * (∑ i : ι, conj (a m (b i)) * a n (b i)) = rhs := by
  have hreal : conj ((q_idx : ℂ)⁻¹ * (((k - 2).factorial : ℂ) / (4 * π * (m : ℂ)) ^ (k - 1))) =
      (q_idx : ℂ)⁻¹ * (((k - 2).factorial : ℂ) / (4 * π * (m : ℂ)) ^ (k - 1)) := by
    simp [map_mul, map_div₀, map_pow, map_inv₀, map_ofNat]
  have hcoeff_P : a n P =
      ((q_idx : ℂ)⁻¹ * (((k - 2).factorial : ℂ) / (4 * π * (m : ℂ)) ^ (k - 1))) *
        ∑ i : ι, conj (a m (b i)) * a n (b i) := by
    conv_lhs => rw [← b.sum_repr' P]
    rw [map_sum]
    calc ∑ i : ι, a n (⟪b i, P⟫_ℂ • b i)
        = ∑ i : ι, (conj ⟪P, b i⟫_ℂ) * a n (b i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul, smul_eq_mul, inner_conj_symm]
      _ = ∑ i : ι, ((q_idx : ℂ)⁻¹ * (((k - 2).factorial : ℂ) / (4 * π * (m : ℂ)) ^ (k - 1))) *
            (conj (a m (b i)) * a n (b i)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hrepro, map_mul, hreal, mul_assoc]
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hnm_ne : ((((n : ℝ) / (m : ℝ)) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) ≠ 0 := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (div_pos hn_pos hm_pos) _).ne'
  have hmul := congrArg (((((n : ℝ) / (m : ℝ)) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)⁻¹ * ·) (hcoeff_P.symm.trans hfour)
  conv_rhs at hmul => rw [← mul_assoc, inv_mul_cancel₀ hnm_ne, one_mul]
  rw [← hmul]
  have hscale := harmonic_weight_scale (by omega : 1 ≤ k) hm hn
  calc (((k - 2).factorial : ℂ) / (4 * π * (Real.sqrt ((m * n : ℕ) : ℝ) : ℂ)) ^ (k - 1)) *
        (q_idx : ℂ)⁻¹ * ∑ i : ι, conj (a m (b i)) * a n (b i)
      = ((k - 2).factorial : ℂ) * ((4 * π * (Real.sqrt ((m * n : ℕ) : ℝ) : ℂ)) ^ (k - 1))⁻¹ *
        (q_idx : ℂ)⁻¹ * ∑ i : ι, conj (a m (b i)) * a n (b i) := by rw [div_eq_mul_inv]
    _ = ((k - 2).factorial : ℂ) *
        (((((n : ℝ) / (m : ℝ)) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)⁻¹ * ((4 * π * (m : ℂ)) ^ (k - 1))⁻¹) *
        (q_idx : ℂ)⁻¹ * ∑ i : ι, conj (a m (b i)) * a n (b i) := by rw [← hscale]
    _ = _ := by rw [div_eq_mul_inv]; ring

/-! ## 2. Exact Petersson Trace Formulas (`nebentypusSubmodule`, `Gamma0 q`, `Gamma1 q`) -/

/-- **Exact Petersson Trace Formula for `S_k(Γ₁(q), χ)`** (any orthonormal basis `b` wrt
`peterssonInnerNorm (Gamma1 q)`). -/
theorem petersson_trace_nebentypus (q : ℕ) [NeZero q] {k : ℕ} (hk : 3 ≤ k)
    {χ : DirichletCharacter ℂ q} (hχ : χ (-1) = (-1 : ℂ) ^ k) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ (nebentypusSubmodule q (k : ℤ) χ)) :
    (((k - 2).factorial : ℂ) / (4 * π * (Real.sqrt ((m * n : ℕ) : ℝ) : ℂ)) ^ (k - 1)) *
        ((Gamma0 q).index : ℂ)⁻¹ *
        (∑ i : ι, conj (RamanujanPeterssonNebentypus.coeff (b i).1 m) *
          RamanujanPeterssonNebentypus.coeff (b i).1 n) =
      (if m = n then (1 : ℂ) else 0) +
        2 * π * Complex.I ^ (-(k : ℤ)) *
          ∑' c : PosMult q,
            (kloostermanSumChi q χ (m : ℤ) (n : ℤ) c.1 / (c.1 : ℂ)) *
              Complex.besselJ ((k - 1 : ℕ) : ℂ)
                ((4 * π * Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ) : ℝ) : ℂ) :=
  petersson_trace_abstract b (fun r => (coeffGamma1LinearMap q (k : ℤ) r).comp (nebentypusSubmodule q (k : ℤ) χ).subtype)
    hk hm hn (poincareSeriesChi q k hk χ hχ m hm) _
    (fun f => peterssonInnerNorm_poincareSeriesChi_eq q hk hχ hm f)
    (coeff_poincareSeriesChi q hk hχ hm hn)

/-- **Exact Petersson Trace Formula for `S_k(Γ₀(q))`** (even `k ≥ 4`, any orthonormal basis `b`
wrt `peterssonInnerNorm (Gamma0 q)`). -/
theorem petersson_trace_gamma0 (q : ℕ) [NeZero q] {k : ℕ} (hk : 3 ≤ k) (heven : Even k)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ (CuspForm (Gamma0 q) (k : ℤ))) :
    (((k - 2).factorial : ℂ) / (4 * π * (Real.sqrt ((m * n : ℕ) : ℝ) : ℂ)) ^ (k - 1)) *
        ((Gamma0 q).index : ℂ)⁻¹ *
        (∑ i : ι, conj (RamanujanPeterssonGeneral.coeff (b i) m) *
          RamanujanPeterssonGeneral.coeff (b i) n) =
      (if m = n then (1 : ℂ) else 0) +
        2 * π * Complex.I ^ (-(k : ℤ)) *
          ∑' c : PosMult q,
            (kloostermanSum (m : ℤ) (n : ℤ) c.1 / (c.1 : ℂ)) *
              Complex.besselJ ((k - 1 : ℕ) : ℂ)
                ((4 * π * Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ) : ℝ) : ℂ) := by
  have hidx_ne : ((Gamma0 q).index : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Subgroup.FiniteIndex.index_ne_zero
  refine petersson_trace_abstract b (coeffGamma0LinearMap q (k : ℤ)) hk hm hn
    (poincareSeriesGamma0 q k hk heven m hm) _ (fun f => ?_) (coeff_poincareSeriesGamma0 q hk heven hm hn)
  have h := peterssonInner_poincareSeriesGamma0_eq q hk heven hm f
  rw [peterssonInner_gamma0_eq_index_mul] at h
  have hmul := congrArg (((Gamma0 q).index : ℂ)⁻¹ * ·) h
  rwa [← mul_assoc, inv_mul_cancel₀ hidx_ne, one_mul, ← mul_assoc] at hmul

/-- **Orthogonal-Basis Petersson Trace Formula for `S_k(Γ₀(q))`** (Iwaniec–Kowalski Prop 14.5,
explicit harmonic weights `1 / ⟨b_i, b_i⟩_{Γ₀(q)}` for any orthogonal basis `b` such as a Hecke
eigenbasis with `a_1(b_i) = 1`). -/
theorem petersson_trace_gamma0_orthogonal (q : ℕ) [NeZero q] {k : ℕ} (hk : 3 ≤ k) (heven : Even k)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] (b : ι → CuspForm (Gamma0 q) (k : ℤ))
    (hne : ∀ i, b i ≠ 0)
    (horth : Pairwise fun i j => peterssonInner (Gamma0 q) (k : ℤ) (b i) (b j) = 0)
    (hspan : Submodule.span ℂ (Set.range b) = ⊤) :
    (((k - 2).factorial : ℂ) / (4 * π * (Real.sqrt ((m * n : ℕ) : ℝ) : ℂ)) ^ (k - 1)) *
        (∑ i : ι, conj (RamanujanPeterssonGeneral.coeff (b i) m) *
          RamanujanPeterssonGeneral.coeff (b i) n /
          peterssonInner (Gamma0 q) (k : ℤ) (b i) (b i)) =
      (if m = n then (1 : ℂ) else 0) +
        2 * π * Complex.I ^ (-(k : ℤ)) *
          ∑' c : PosMult q,
            (kloostermanSum (m : ℤ) (n : ℤ) c.1 / (c.1 : ℂ)) *
              Complex.besselJ ((k - 1 : ℕ) : ℂ)
                ((4 * π * Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ) : ℝ) : ℂ) := by
  classical
  have hnorm_pos : ∀ i : ι, 0 < ‖b i‖ := fun i => norm_pos_iff.mpr (hne i)
  let e : ι → CuspForm (Gamma0 q) (k : ℤ) := fun i => ((‖b i‖ : ℂ)⁻¹) • b i
  have hon : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [e, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal]
    by_cases hij : i = j
    · subst hij
      have hsq : ⟪b i, b i⟫_ℂ = (‖b i‖ : ℂ) ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; simp
      have hn0 : (‖b i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hnorm_pos i).ne'
      simp only [↓reduceIte, hsq]; field_simp [hn0]
    · simp only [hij, ↓reduceIte]
      have h0 : ⟪b i, b j⟫_ℂ = 0 := by
        have h : peterssonInner (Gamma0 q) (k : ℤ) (b i) (b j) = 0 := horth hij
        rw [peterssonInner_gamma0_eq_index_mul] at h
        exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr Subgroup.FiniteIndex.index_ne_zero)
      rw [h0, mul_zero, mul_zero]
  have hspan_e : ⊤ ≤ Submodule.span ℂ (Set.range e) := by
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hb_eq : b i = (‖b i‖ : ℂ) • e i := by
      simp only [e, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hnorm_pos i).ne'), one_smul]
    rw [hb_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let ob : OrthonormalBasis ι ℂ (CuspForm (Gamma0 q) (k : ℤ)) := OrthonormalBasis.mkOfOrthogonalEqBot hon
    ((Submodule.eq_bot_iff _).mpr fun x hx => inner_self_eq_zero.mp (hx x (hspan_e trivial)))
  have htr := petersson_trace_gamma0 q hk heven hm hn ob
  rw [← htr, mul_assoc (((k - 2).factorial : ℂ) / (4 * π * (Real.sqrt ((m * n : ℕ) : ℝ) : ℂ)) ^ (k - 1))]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hob_i : ob i = e i := by simp [ob]
  have hsmul_m := map_smul (coeffGamma0LinearMap q (k : ℤ) m) ((‖b i‖ : ℂ)⁻¹) (b i)
  have hsmul_n := map_smul (coeffGamma0LinearMap q (k : ℤ) n) ((‖b i‖ : ℂ)⁻¹) (b i)
  change conj (RamanujanPeterssonGeneral.coeff (b i) m) * RamanujanPeterssonGeneral.coeff (b i) n /
      peterssonInner (Gamma0 q) (k : ℤ) (b i) (b i) =
    ((Gamma0 q).index : ℂ)⁻¹ *
      (conj (RamanujanPeterssonGeneral.coeff (ob i) m) * RamanujanPeterssonGeneral.coeff (ob i) n)
  rw [hob_i, show e i = ((‖b i‖ : ℂ)⁻¹) • b i from rfl]
  change _ = ((Gamma0 q).index : ℂ)⁻¹ *
    (conj (coeffGamma0LinearMap q (k : ℤ) m (((‖b i‖ : ℂ)⁻¹) • b i)) *
      coeffGamma0LinearMap q (k : ℤ) n (((‖b i‖ : ℂ)⁻¹) • b i))
  rw [hsmul_m, hsmul_n, smul_eq_mul, smul_eq_mul, map_mul, map_inv₀, Complex.conj_ofReal,
    peterssonInner_gamma0_eq_index_mul]
  have hsq : peterssonInnerNorm (Gamma0 q) (k : ℤ) (b i) (b i) = (‖b i‖ : ℂ) ^ 2 := by
    change ⟪b i, b i⟫_ℂ = _; rw [inner_self_eq_norm_sq_to_K]; simp
  rw [hsq, div_eq_mul_inv, mul_inv]
  change conj (RamanujanPeterssonGeneral.coeff (b i) m) * RamanujanPeterssonGeneral.coeff (b i) n *
      (((Gamma0 q).index : ℂ)⁻¹ * ((‖b i‖ : ℂ) ^ 2)⁻¹) =
    ((Gamma0 q).index : ℂ)⁻¹ * (((‖b i‖ : ℂ)⁻¹ * conj (RamanujanPeterssonGeneral.coeff (b i) m)) *
      ((‖b i‖ : ℂ)⁻¹ * RamanujanPeterssonGeneral.coeff (b i) n))
  ring

/-- **Exact Petersson Trace Formula for `CuspForm (Gamma1 q) k`** (`q ≥ 1`, `k ≥ 3`, `m, n ≥ 1`,
any orthonormal basis `b` wrt `peterssonInnerNorm (Gamma1 q)`):
`((k - 2)! / (4π √(mn))^(k - 1)) · [SL(2,ℤ):Γ₀(q)]⁻¹ · ∑_i conj(a_m(b_i)) a_n(b_i)`
`= ∑_{χ : χ(-1)=(-1)^k} (δ_{m,n} + 2π i^(-k) ∑'_{c > 0, q ∣ c} (S_χ(m,n;c) / c) J_{k-1}(4π √(mn)/c))`. -/
theorem petersson_trace_gamma1 (q : ℕ) [NeZero q] {k : ℕ} (hk : 3 ≤ k)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ (CuspForm (Gamma1 q) (k : ℤ))) :
    (((k - 2).factorial : ℂ) / (4 * π * (Real.sqrt ((m * n : ℕ) : ℝ) : ℂ)) ^ (k - 1)) *
        ((Gamma0 q).index : ℂ)⁻¹ *
        (∑ i : ι, conj (RamanujanPeterssonNebentypus.coeff (b i) m) *
          RamanujanPeterssonNebentypus.coeff (b i) n) =
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ (-1) = (-1 : ℂ) ^ k),
        ((if m = n then (1 : ℂ) else 0) +
          2 * π * Complex.I ^ (-(k : ℤ)) *
            ∑' c : PosMult q,
              (kloostermanSumChi q χ (m : ℤ) (n : ℤ) c.1 / (c.1 : ℂ)) *
                Complex.besselJ ((k - 1 : ℕ) : ℂ)
                  ((4 * π * Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ) : ℝ) : ℂ)) := by
  classical
  refine petersson_trace_abstract b (coeffGamma1LinearMap q (k : ℤ)) hk hm hn
    (poincareSeriesGamma1 q k hk m hm) _ ?_ ?_
  · intro f
    have hf_sum : f = ∑ ψ : DirichletCharacter ℂ q, (nebentypusProj q (k : ℤ) ψ f).1 :=
      (sum_nebentypusProj_eq f).symm
    rw [poincareSeriesGamma1, sum_inner]
    have hterm : ∀ χ : DirichletCharacter ℂ q,
        ⟪(if hχ : χ (-1) = (-1 : ℂ) ^ k then (poincareSeriesChi q k hk χ hχ m hm).1 else 0), f⟫_ℂ =
          (((Gamma0 q).index : ℂ)⁻¹ * (((k - 2).factorial : ℂ) / (4 * π * (m : ℂ)) ^ (k - 1))) *
            coeffGamma1LinearMap q (k : ℤ) m (nebentypusProj q (k : ℤ) χ f).1 := fun χ => by
      by_cases hχ : χ (-1) = (-1 : ℂ) ^ k
      · simp only [hχ, ↓reduceDIte]
        conv_lhs => rw [hf_sum]
        rw [inner_sum, Finset.sum_eq_single χ
          (fun ψ _ hne => show ⟪(poincareSeriesChi q k hk χ hχ m hm).1, (nebentypusProj q (k : ℤ) ψ f).1⟫_ℂ = 0 from
            peterssonInnerNorm_nebentypus_eq_zero_of_ne (Ne.symm hne) _ _)
          (fun h => absurd (Finset.mem_univ χ) h)]
        exact peterssonInnerNorm_poincareSeriesChi_eq q hk hχ hm (nebentypusProj q (k : ℤ) χ f)
      · simp only [hχ, ↓reduceDIte, inner_zero_left]
        rw [eq_zero_of_nebentypus_parity_ne hχ (nebentypusProj q (k : ℤ) χ f), map_zero, mul_zero]
    simp_rw [hterm]
    rw [← Finset.mul_sum, ← map_sum, ← hf_sum]
  · rw [poincareSeriesGamma1, map_sum, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun χ _ => ?_
    by_cases hχ : χ (-1) = (-1 : ℂ) ^ k
    · simp only [hχ, ↓reduceDIte, ↓reduceIte]
      exact coeff_poincareSeriesChi q hk hχ hm hn
    · simp only [hχ, ↓reduceDIte, ↓reduceIte, map_zero]

/-! ## 3. Off-Diagonal Weil-Bound Estimate (Unblocking `GL2-3`) -/

private lemma card_divisors_le_two_sqrt (c : ℕ) (hc : 0 < c) :
    ((Nat.divisors c).card : ℝ) ≤ 2 * Real.sqrt (c : ℝ) := by
  have hsub : Nat.divisors c ⊆ Finset.Icc 1 (Nat.sqrt c) ∪
      (Finset.Icc 1 (Nat.sqrt c)).image (fun e => c / e) := by
    intro d hd
    have ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hc
    by_cases hle : d ≤ Nat.sqrt c
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hd_pos, hle⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c / d, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩)
      · exact Nat.div_pos (Nat.le_of_dvd hc hdvd) hd_pos
      · by_contra hgt
        have h1 : (Nat.sqrt c + 1) * (Nat.sqrt c + 1) ≤ d * (c / d) := Nat.mul_le_mul (by omega) (by omega)
        rw [Nat.mul_div_cancel' hdvd] at h1
        exact (Nat.lt_succ_sqrt c).not_ge h1
      · exact Nat.div_div_self hdvd hc.ne'
  have hcard : (Nat.divisors c).card ≤ 2 * Nat.sqrt c := by
    calc (Nat.divisors c).card
        ≤ (Finset.Icc 1 (Nat.sqrt c) ∪ (Finset.Icc 1 (Nat.sqrt c)).image (fun e => c / e)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 (Nat.sqrt c)).card + ((Finset.Icc 1 (Nat.sqrt c)).image (fun e => c / e)).card :=
          Finset.card_union_le _ _
      _ ≤ (Finset.Icc 1 (Nat.sqrt c)).card + (Finset.Icc 1 (Nat.sqrt c)).card :=
          Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * Nat.sqrt c := by simp; omega
  have hsq_le : (Nat.sqrt c : ℝ) ≤ Real.sqrt (c : ℝ) := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg _)]
    exact Real.sqrt_le_sqrt (by rw [sq]; exact_mod_cast Nat.sqrt_le c)
  calc ((Nat.divisors c).card : ℝ) ≤ (2 * Nat.sqrt c : ℕ) := by exact_mod_cast hcard
    _ = 2 * (Nat.sqrt c : ℝ) := by push_cast; rfl
    _ ≤ 2 * Real.sqrt (c : ℝ) := by gcongr

/-- **Weil-Bound Off-Diagonal Petersson Estimate (`Γ₀(q)`):**
Assuming `hW : WeilKloostermanPrimeInput`, for every `q ≥ 1`, `k ≥ 3`, `m ≥ 1`, `n ≥ 0`,
`‖∑'_{c > 0, q ∣ c} (S(m,n;c)/c) J_{k-1}(4π√(mn)/c)‖`
`≤ ∑'_{c > 0, q ∣ c} (τ(c) √(gcd(m,n,c)) / √c) · ‖J_{k-1}(4π√(mn)/c)‖`,
with the RHS unconditionally summable. -/
theorem petersson_trace_offdiag_weil_bound (hW : WeilKloostermanPrimeInput) (q : ℕ)
    {k : ℕ} (hk : 3 ≤ k) {m n : ℕ} (hm : 1 ≤ m) :
    Summable (fun c : PosMult q =>
      ((Nat.divisors c.1).card : ℝ) * Real.sqrt (Nat.gcd m (Nat.gcd n c.1) : ℝ) / Real.sqrt (c.1 : ℝ) *
        ‖Complex.besselJ ((k - 1 : ℕ) : ℂ) ((4 * π * Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ) : ℝ) : ℂ)‖) ∧
    ‖∑' c : PosMult q,
        (kloostermanSum (m : ℤ) (n : ℤ) c.1 / (c.1 : ℂ)) *
          Complex.besselJ ((k - 1 : ℕ) : ℂ) ((4 * π * Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ) : ℝ) : ℂ)‖ ≤
      ∑' c : PosMult q,
        ((Nat.divisors c.1).card : ℝ) * Real.sqrt (Nat.gcd m (Nat.gcd n c.1) : ℝ) / Real.sqrt (c.1 : ℝ) *
          ‖Complex.besselJ ((k - 1 : ℕ) : ℂ) ((4 * π * Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ) : ℝ) : ℂ)‖ := by
  let C : ℝ := 2 * Real.sqrt (m : ℝ) * ((2 * π * Real.sqrt ((m * n : ℕ) : ℝ)) ^ (k - 1) / ((k - 1).factorial : ℝ))
  have hdom : Summable fun c : PosMult q => C * ((c.1 : ℝ) ^ (k - 1))⁻¹ :=
    (((Real.summable_nat_pow_inv (p := k - 1)).mpr (by omega)).comp_injective Subtype.val_injective).mul_left C
  have hsum_rhs : Summable fun c : PosMult q =>
      ((Nat.divisors c.1).card : ℝ) * Real.sqrt (Nat.gcd m (Nat.gcd n c.1) : ℝ) / Real.sqrt (c.1 : ℝ) *
        ‖Complex.besselJ ((k - 1 : ℕ) : ℂ) ((4 * π * Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ) : ℝ) : ℂ)‖ := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun c => ?_) hdom
    have htau : ((Nat.divisors c.1).card : ℝ) / Real.sqrt (c.1 : ℝ) ≤ 2 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr c.2.1))]
      exact card_divisors_le_two_sqrt c.1 c.2.1
    have hgcd : Real.sqrt (Nat.gcd m (Nat.gcd n c.1) : ℝ) ≤ Real.sqrt (m : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.gcd_le_left _ (by omega : 0 < m))
    have hJ := norm_besselJ_ofReal_le_pow (k - 1) (4 * π * Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ))
    rw [show |4 * π * Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ)| / 2 =
        (2 * π * Real.sqrt ((m * n : ℕ) : ℝ)) / (c.1 : ℝ) by rw [abs_of_nonneg (by positivity)]; ring,
      div_pow, div_div, mul_comm ((c.1 : ℝ) ^ (k - 1))] at hJ
    have h1 : ((Nat.divisors c.1).card : ℝ) * Real.sqrt (Nat.gcd m (Nat.gcd n c.1) : ℝ) / Real.sqrt (c.1 : ℝ) ≤
        2 * Real.sqrt (m : ℝ) := by
      rw [mul_div_right_comm]; exact mul_le_mul htau hgcd (Real.sqrt_nonneg _) zero_le_two
    calc ((Nat.divisors c.1).card : ℝ) * Real.sqrt (Nat.gcd m (Nat.gcd n c.1) : ℝ) / Real.sqrt (c.1 : ℝ) *
          ‖Complex.besselJ ((k - 1 : ℕ) : ℂ) ((4 * π * Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ) : ℝ) : ℂ)‖
        ≤ (2 * Real.sqrt (m : ℝ)) *
          ((2 * π * Real.sqrt ((m * n : ℕ) : ℝ)) ^ (k - 1) / (((k - 1).factorial : ℝ) * (c.1 : ℝ) ^ (k - 1))) :=
          mul_le_mul h1 hJ (norm_nonneg _) (by positivity)
      _ = C * ((c.1 : ℝ) ^ (k - 1))⁻¹ := by simp only [C]; ring
  have hpt : ∀ c : PosMult q,
      ‖(kloostermanSum (m : ℤ) (n : ℤ) c.1 / (c.1 : ℂ)) *
          Complex.besselJ ((k - 1 : ℕ) : ℂ) ((4 * π * Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ) : ℝ) : ℂ)‖ ≤
        ((Nat.divisors c.1).card : ℝ) * Real.sqrt (Nat.gcd m (Nat.gcd n c.1) : ℝ) / Real.sqrt (c.1 : ℝ) *
          ‖Complex.besselJ ((k - 1 : ℕ) : ℂ) ((4 * π * Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ) : ℝ) : ℂ)‖ := fun c => by
    have hW_c := weil_kloosterman_bound hW (m : ℤ) (n : ℤ) c.2.1.ne'
    have hm_abs : (m : ℤ).natAbs = m := rfl
    have hn_abs : (n : ℤ).natAbs = n := rfl
    rw [hm_abs, hn_abs] at hW_c
    have hc_pos : (0 : ℝ) < (c.1 : ℝ) := Nat.cast_pos.mpr c.2.1
    have hS : ‖kloostermanSum (m : ℤ) (n : ℤ) c.1 / (c.1 : ℂ)‖ ≤
        ((Nat.divisors c.1).card : ℝ) * Real.sqrt (Nat.gcd m (Nat.gcd n c.1) : ℝ) / Real.sqrt (c.1 : ℝ) := by
      rw [norm_div, Complex.norm_natCast]
      calc ‖kloostermanSum (m : ℤ) (n : ℤ) c.1‖ / (c.1 : ℝ)
          ≤ ((Nat.divisors c.1).card : ℝ) * Real.sqrt (Nat.gcd m (Nat.gcd n c.1) : ℝ) * Real.sqrt (c.1 : ℝ) /
              (c.1 : ℝ) := div_le_div_of_nonneg_right hW_c hc_pos.le
        _ = ((Nat.divisors c.1).card : ℝ) * Real.sqrt (Nat.gcd m (Nat.gcd n c.1) : ℝ) / Real.sqrt (c.1 : ℝ) := by
            have hmul_div : ∀ a d : ℝ, d ≠ 0 → a * d / (d * d) = a / d := fun a d hd => by field_simp [hd]
            rw [← hmul_div _ (Real.sqrt (c.1 : ℝ)) (Real.sqrt_pos.mpr hc_pos).ne',
              Real.mul_self_sqrt hc_pos.le]
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right hS (norm_nonneg _)
  have hsum_lhs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hsum_rhs
  exact ⟨hsum_rhs, (norm_tsum_le_tsum_norm hsum_lhs).trans (Summable.tsum_le_tsum hpt hsum_lhs hsum_rhs)⟩

/-! ## 4. Concrete Level-1 Witnesses (`S₄(Γ₀(1)) = {0}` and `S₁₂(Γ₀(1)) = ℂ · Δ`) -/

private lemma gamma0_one_eq_SL : (Gamma0 1 : Subgroup (GL (Fin 2) ℝ)) = 𝒮ℒ := by
  ext g; simp only [Subgroup.mem_map, MonoidHom.mem_range]; constructor
  · rintro ⟨γ, _, rfl⟩; exact ⟨γ, rfl⟩
  · rintro ⟨γ, rfl⟩; exact ⟨γ, by rw [Gamma0_mem]; exact Subsingleton.elim _ _, rfl⟩

private def cuspFormGamma0OneToSL {k : ℤ} (f : CuspForm (Gamma0 1) k) : CuspForm 𝒮ℒ k where
  toFun := f
  slash_action_eq' g hg := f.slash_action_eq' g (by rw [gamma0_one_eq_SL]; exact hg)
  holo' := f.holo'
  zero_at_cusps' {c} hc γ hγ := f.zero_at_cusps' (by rwa [gamma0_one_eq_SL]) γ hγ

/-- **Witness 1 (`S₄(Γ₀(1)) = {0}`):** Exact Kloosterman–Bessel cancellation identity
`1 + 2π ∑'_{c ≥ 1} (S(1,1;c)/c) J₃(4π/c) = 0`. -/
theorem petersson_trace_level1_weight4 :
    1 + 2 * π * ∑' c : PosMult 1,
      (kloostermanSum 1 1 c.1 / (c.1 : ℂ)) *
        Complex.besselJ ((3 : ℕ) : ℂ) ((4 * π / (c.1 : ℝ) : ℝ) : ℂ) = 0 := by
  have hall_zero : ∀ f : CuspForm (Gamma0 1) 4, f = 0 := fun f => by
    have h0 := ModularFormClass.levelOne_neg_weight_eq_zero (k := (4 : ℤ) - 12) (by norm_num)
      (CuspForm.discriminantEquiv (cuspFormGamma0OneToSL f))
    ext z
    have hz : f z / ModularForm.discriminant z = 0 := congrFun h0 z
    exact (div_eq_zero_iff.mp hz).resolve_right (ModularForm.discriminant_ne_zero z)
  let b : Fin 0 → CuspForm (Gamma0 1) 4 := Fin.elim0
  have htr := petersson_trace_gamma0_orthogonal 1 (k := 4) (by omega) ⟨2, rfl⟩ (m := 1) le_rfl (n := 1) le_rfl
    b (fun i => i.elim0) (fun i => i.elim0) (by
      rw [eq_top_iff]; intro f _; rw [hall_zero f]; exact Submodule.zero_mem _)
  have hI4 : (Complex.I : ℂ) ^ (-(4 : ℤ)) = 1 := by
    rw [zpow_neg, show (4 : ℤ) = (4 : ℕ) by rfl, zpow_natCast, Complex.I_pow_four, inv_one]
  simpa [hI4] using htr.symm

/-- **Witness 2 (`S₁₂(Γ₀(1)) = ℂ · Δ`):** Exact Petersson formula relating Ramanujan's `⟨Δ, Δ⟩`
to the `J₁₁` Kloosterman–Bessel sum:
`10! / ((4π)^11 · ⟨Δ, Δ⟩_{Γ₀(1)}) = 1 + 2π ∑'_{c ≥ 1} (S(1,1;c)/c) J₁₁(4π/c)`. -/
theorem petersson_trace_level1_weight12_discriminant :
    ((10 : ℕ).factorial : ℂ) /
        ((4 * π : ℂ) ^ 11 * peterssonInner (Gamma0 1) 12 discriminantGamma0 discriminantGamma0) =
      1 + 2 * π * ∑' c : PosMult 1,
        (kloostermanSum 1 1 c.1 / (c.1 : ℂ)) *
          Complex.besselJ ((11 : ℕ) : ℂ) ((4 * π / (c.1 : ℝ) : ℝ) : ℂ) := by
  have hspan : Submodule.span ℂ (Set.range (fun _ : Fin 1 => discriminantGamma0)) = ⊤ := by
    rw [eq_top_iff]; intro f _
    obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const
      (CuspForm.discriminantEquiv (cuspFormGamma0OneToSL f))
    have hf_eq : f = c • discriminantGamma0 := by
      ext z
      have hz := congrFun hc z
      change f z / ModularForm.discriminant z = c at hz
      have hmul := (div_eq_iff (ModularForm.discriminant_ne_zero z)).mp hz
      change f z = c * ModularForm.discriminant z
      rw [hmul, mul_comm]
    rw [hf_eq]; exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, rfl⟩)
  have htr := petersson_trace_gamma0_orthogonal 1 (k := 12) (by omega) ⟨6, rfl⟩ (m := 1) le_rfl (n := 1) le_rfl
    (fun _ : Fin 1 => discriminantGamma0) (fun _ => discriminantGamma0_ne_zero)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) hspan
  have hI12 : (Complex.I : ℂ) ^ (-(12 : ℤ)) = 1 := by
    rw [zpow_neg, show (12 : ℤ) = (12 : ℕ) by rfl, zpow_natCast,
      show (12 : ℕ) = 4 * 3 by norm_num, pow_mul, Complex.I_pow_four, one_pow, inv_one]
  simpa [hI12, coeff_discriminantGamma0_one, div_mul_eq_div_div, div_eq_mul_inv,
    mul_comm, mul_left_comm, mul_assoc] using htr

/-- Concrete non-vacuity witness (`non-vacuity witness check`): simultaneous verification of
both the weight-4 cancellation (`S₄(Γ₀(1)) = 0`) and the weight-12 Ramanujan `Δ` Petersson trace
identity. -/
example :
    (1 + 2 * π * ∑' c : PosMult 1,
        (kloostermanSum 1 1 c.1 / (c.1 : ℂ)) *
          Complex.besselJ ((3 : ℕ) : ℂ) ((4 * π / (c.1 : ℝ) : ℝ) : ℂ) = 0) ∧
    (((10 : ℕ).factorial : ℂ) /
        ((4 * π : ℂ) ^ 11 * peterssonInner (Gamma0 1) 12 discriminantGamma0 discriminantGamma0) =
      1 + 2 * π * ∑' c : PosMult 1,
        (kloostermanSum 1 1 c.1 / (c.1 : ℂ)) *
          Complex.besselJ ((11 : ℕ) : ℂ) ((4 * π / (c.1 : ℝ) : ℝ) : ℂ)) :=
  ⟨petersson_trace_level1_weight4, petersson_trace_level1_weight12_discriminant⟩

end Foundations.LibGL2
