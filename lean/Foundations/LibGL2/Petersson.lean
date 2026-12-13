/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-GL2` :
Petersson inner product on Mathlib's `CuspForm (Gamma0 q) k`, `CuspForm (Gamma1 q) k`, and
general finite-index `CuspForm Γ k`: sesquilinearity, conjugate symmetry, positive definiteness,
`InnerProductSpace ℂ` + `CompleteSpace` instances, and level-independence.
-/
import Foundations.LibGL2.FiniteDim
import Foundations.LibGL2.PeterssonMeasure
import FormalMath.ModularForms.Discriminant
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.NumberTheory.ModularForms.Petersson

/-!
# Petersson Inner Product on `CuspForm Γ k`, `CuspForm (Gamma0 q) k`, and `CuspForm (Gamma1 q) k`

Lifts Mathlib's integrand `UpperHalfPlane.petersson k f g τ = conj (f τ) * g τ * τ.im ^ k` to a
positive-definite Hermitian inner product on `CuspForm Γ k` for every finite-index subgroup
`Γ ≤ SL(2, ℤ)` (including `Gamma0 q` and `Gamma1 q`):

* `peterssonInnerNorm Γ k f g`: index-normalized (level-independent) Petersson inner product.
* `peterssonInner Γ k f g`: fundamental-domain unnormalized Petersson inner product
  `pslIndex Γ * peterssonInnerNorm Γ k f g`.
* `instInnerProductSpaceCuspForm` & `instCompleteSpaceCuspForm`: Hilbert-space structure on
  `CuspForm Γ k` (combining positive-definiteness with `finiteDimensional_cuspForm`).
* `peterssonInnerNorm_restrict`: level-independence under restriction `Γ₁ ≤ Γ₂`.
-/

set_option autoImplicit false

namespace Foundations.LibGL2

open MeasureTheory Complex UpperHalfPlane ModularForm ModularGroup CongruenceSubgroup
open Matrix.SpecialLinearGroup Filter Set
open scoped MatrixGroups Modular ModularForm ComplexConjugate Topology Real Pointwise InnerProductSpace

/-! ## 1. Definition and Integrability of the Petersson Inner Product -/

/-- Auxiliary `Γ`-invariance of `UpperHalfPlane.petersson k f g`. -/
lemma petersson_gamma_inv {Γ : Subgroup SL(2, ℤ)} {k : ℤ}
    (f g : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) :
    ∀ γ ∈ Γ, ∀ τ : ℍ, UpperHalfPlane.petersson k f g (γ • τ) = UpperHalfPlane.petersson k f g τ :=
  fun γ hγ _ =>
    SlashInvariantFormClass.petersson_smul (Γ := (Γ : Subgroup (GL (Fin 2) ℝ)))
      (g := (γ : GL (Fin 2) ℝ)) ⟨γ, hγ, rfl⟩

/-- Congruence of `avgSL` under pointwise equality of the integrand. -/
lemma avgSL_congr {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {h₁ h₂ : ℍ → ℂ}
    (h₁_inv : ∀ γ ∈ Γ, ∀ τ : ℍ, h₁ (γ • τ) = h₁ τ)
    (h₂_inv : ∀ γ ∈ Γ, ∀ τ : ℍ, h₂ (γ • τ) = h₂ τ)
    (heq : ∀ τ : ℍ, h₁ τ = h₂ τ) (τ : ℍ) :
    avgSL Γ h₁ h₁_inv τ = avgSL Γ h₂ h₂_inv τ := by
  let _ : Fintype (SL(2, ℤ) ⧸ Γ) := Subgroup.fintypeQuotientOfFiniteIndex
  unfold avgSL
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  induction q using QuotientGroup.induction_on with
  | H g => exact heq (g⁻¹ • τ)

/-- Continuity of `avgSL Γ h` for any continuous `Γ`-invariant function `h : ℍ → ℂ`. -/
lemma continuous_avgSL {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {h : ℍ → ℂ}
    (hh_cont : Continuous h) (hh_inv : ∀ γ ∈ Γ, ∀ τ : ℍ, h (γ • τ) = h τ) :
    Continuous (avgSL Γ h hh_inv) := by
  classical
  let _ : Fintype (SL(2, ℤ) ⧸ Γ) := Subgroup.fintypeQuotientOfFiniteIndex
  unfold avgSL
  refine continuous_const.mul ?_
  have hterm : ∀ q : SL(2, ℤ) ⧸ Γ, Continuous (fun τ : ℍ => cosetEval Γ h hh_inv q τ) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      change Continuous (fun τ : ℍ => h (((g⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ) • τ))
      exact hh_cont.comp (continuous_const_smul _)
  have hsum : ∀ s : Finset (SL(2, ℤ) ⧸ Γ),
      Continuous (fun τ : ℍ => ∑ q ∈ s, cosetEval Γ h hh_inv q τ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      have : (fun τ : ℍ => ∑ q ∈ insert a s, cosetEval Γ h hh_inv q τ) =
          (fun τ : ℍ => cosetEval Γ h hh_inv a τ + ∑ q ∈ s, cosetEval Γ h hh_inv q τ) := by
        ext τ; exact Finset.sum_insert ha
      rw [this]
      exact (hterm a).add ih
  exact hsum Finset.univ

/-- Uniform boundedness of `avgSL Γ h` when `h` is uniformly bounded. -/
lemma bounded_avgSL {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {h : ℍ → ℂ}
    {C : ℝ} (hC : ∀ τ : ℍ, ‖h τ‖ ≤ C)
    (hh_inv : ∀ γ ∈ Γ, ∀ τ : ℍ, h (γ • τ) = h τ) :
    ∀ τ : ℍ, ‖avgSL Γ h hh_inv τ‖ ≤ C := by
  let _ : Fintype (SL(2, ℤ) ⧸ Γ) := Subgroup.fintypeQuotientOfFiniteIndex
  intro τ
  unfold avgSL
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hsum : ‖∑ q : SL(2, ℤ) ⧸ Γ, cosetEval Γ h hh_inv q τ‖ ≤ (Γ.index : ℝ) * C := by
    calc ‖∑ q : SL(2, ℤ) ⧸ Γ, cosetEval Γ h hh_inv q τ‖
        ≤ ∑ q : SL(2, ℤ) ⧸ Γ, ‖cosetEval Γ h hh_inv q τ‖ := norm_sum_le _ _
      _ ≤ ∑ _q : SL(2, ℤ) ⧸ Γ, C := by
          refine Finset.sum_le_sum fun q _ => ?_
          induction q using QuotientGroup.induction_on with
          | H g => exact hC (g⁻¹ • τ)
      _ = (Γ.index : ℝ) * C := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
  have hpos : (0 : ℝ) < (Γ.index : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := Γ)))
  calc (Γ.index : ℝ)⁻¹ * ‖∑ q : SL(2, ℤ) ⧸ Γ, cosetEval Γ h hh_inv q τ‖
      ≤ (Γ.index : ℝ)⁻¹ * ((Γ.index : ℝ) * C) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)
    _ = C := by field_simp

/-- Integrability of `avgSL Γ (petersson k f g)` over the fundamental domain `𝒟`. -/
lemma integrableOn_avgSL_petersson {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    (f g : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) :
    IntegrableOn (avgSL Γ (UpperHalfPlane.petersson k f g) (petersson_gamma_inv f g)) 𝒟 volume := by
  obtain ⟨C, hC⟩ := CuspFormClass.petersson_bounded_left k (Γ : Subgroup (GL (Fin 2) ℝ)) f g
  have hcont : Continuous (UpperHalfPlane.petersson k f g) :=
    UpperHalfPlane.petersson_continuous k f.holo'.continuous g.holo'.continuous
  have hC' : ∀ τ, ‖UpperHalfPlane.petersson k f g τ‖ ≤ max C 0 := fun τ =>
    (hC τ).trans (le_max_left _ _)
  have : IsFiniteMeasure (volume.restrict (𝒟 : Set ℍ)) := ⟨by simpa using volume_fd_lt_top⟩
  exact Integrable.of_bound (continuous_avgSL hcont _).aestronglyMeasurable (max C 0)
    (Filter.Eventually.of_forall (bounded_avgSL hC' _))

/-- The **index-normalized** (level-independent) Petersson inner product on `CuspForm Γ k`. -/
noncomputable def peterssonInnerNorm (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (k : ℤ)
    (f g : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) : ℂ :=
  ∫ τ in 𝒟, avgSL Γ (UpperHalfPlane.petersson k f g) (petersson_gamma_inv f g) τ

/-- The **unnormalized** (fundamental-domain) Petersson inner product on `CuspForm Γ k`:
`⟨f, g⟩_Γ = ∫_{Γ \ ℍ} conj(f(τ)) g(τ) Im(τ)^k dx dy / y² = [PSL(2,ℤ) : Γ̄] · ⟨f, g⟩_norm`. -/
noncomputable def peterssonInner (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (k : ℤ)
    (f g : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) : ℂ :=
  (pslIndex Γ : ℂ) * peterssonInnerNorm Γ k f g

/-- `peterssonInner` equals the integral over `subgroupFD (pslSubgroup Γ)`. -/
theorem peterssonInner_eq_setIntegral_subgroupFD (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (k : ℤ)
    (f g : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) :
    peterssonInner Γ k f g =
      ∫ τ in subgroupFD (pslSubgroup Γ), UpperHalfPlane.petersson k f g τ := by
  have hcont : Continuous (UpperHalfPlane.petersson k f g) :=
    UpperHalfPlane.petersson_continuous k f.holo'.continuous g.holo'.continuous
  have hbdd := CuspFormClass.petersson_bounded_left k (Γ : Subgroup (GL (Fin 2) ℝ)) f g
  exact (setIntegral_subgroupFD_eq_pslIndex_mul_avgSL hcont hbdd (petersson_gamma_inv f g)).symm

/-- Conversion between unnormalized and normalized Petersson inner products on `Gamma0 q`. -/
theorem peterssonInner_gamma0_eq_index_mul (q : ℕ) [NeZero q] (k : ℤ)
    (f g : CuspForm (Gamma0 q) k) :
    peterssonInner (Gamma0 q) k f g = ((Gamma0 q).index : ℂ) * peterssonInnerNorm (Gamma0 q) k f g := by
  rw [peterssonInner, pslIndex_gamma0]

/-! ## 2. Sesquilinearity, Conjugate Symmetry, and Positive Definiteness -/

lemma avgSL_add {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {h₁ h₂ : ℍ → ℂ}
    (h₁_inv : ∀ γ ∈ Γ, ∀ τ : ℍ, h₁ (γ • τ) = h₁ τ)
    (h₂_inv : ∀ γ ∈ Γ, ∀ τ : ℍ, h₂ (γ • τ) = h₂ τ) (τ : ℍ) :
    avgSL Γ (fun z => h₁ z + h₂ z) (fun γ hγ z => by rw [h₁_inv γ hγ, h₂_inv γ hγ]) τ =
      avgSL Γ h₁ h₁_inv τ + avgSL Γ h₂ h₂_inv τ := by
  let _ : Fintype (SL(2, ℤ) ⧸ Γ) := Subgroup.fintypeQuotientOfFiniteIndex
  unfold avgSL
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  induction q using QuotientGroup.induction_on with
  | H g => rfl

lemma avgSL_smul {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] (c : ℂ) {h : ℍ → ℂ}
    (h_inv : ∀ γ ∈ Γ, ∀ τ : ℍ, h (γ • τ) = h τ) (τ : ℍ) :
    avgSL Γ (fun z => c * h z) (fun γ hγ z => by rw [h_inv γ hγ]) τ =
      c * avgSL Γ h h_inv τ := by
  let _ : Fintype (SL(2, ℤ) ⧸ Γ) := Subgroup.fintypeQuotientOfFiniteIndex
  unfold avgSL
  have hsum : (∑ q : SL(2, ℤ) ⧸ Γ,
      cosetEval Γ (fun z => c * h z) (fun γ hγ z => by rw [h_inv γ hγ]) q τ) =
      c * ∑ q : SL(2, ℤ) ⧸ Γ, cosetEval Γ h h_inv q τ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    induction q using QuotientGroup.induction_on with
    | H g => rfl
  rw [hsum]
  ring

lemma avgSL_conj {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {h : ℍ → ℂ}
    (h_inv : ∀ γ ∈ Γ, ∀ τ : ℍ, h (γ • τ) = h τ) (τ : ℍ) :
    avgSL Γ (fun z => conj (h z)) (fun γ hγ z => by rw [h_inv γ hγ]) τ =
      conj (avgSL Γ h h_inv τ) := by
  let _ : Fintype (SL(2, ℤ) ⧸ Γ) := Subgroup.fintypeQuotientOfFiniteIndex
  unfold avgSL
  rw [map_mul, map_inv₀, Complex.conj_natCast, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  induction q using QuotientGroup.induction_on with
  | H g => rfl

theorem peterssonInnerNorm_add_left {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    (f₁ f₂ g : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) :
    peterssonInnerNorm Γ k (f₁ + f₂) g =
      peterssonInnerNorm Γ k f₁ g + peterssonInnerNorm Γ k f₂ g := by
  unfold peterssonInnerNorm
  rw [← MeasureTheory.integral_add (integrableOn_avgSL_petersson f₁ g)
    (integrableOn_avgSL_petersson f₂ g)]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_fd fun τ _ => ?_
  refine (avgSL_congr _ _ (fun z => ?_) τ).trans
    (avgSL_add (petersson_gamma_inv f₁ g) (petersson_gamma_inv f₂ g) τ)
  simp only [UpperHalfPlane.petersson, FunLike.coe_add, Pi.add_apply, map_add]
  ring

theorem peterssonInnerNorm_add_right {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    (f g₁ g₂ : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) :
    peterssonInnerNorm Γ k f (g₁ + g₂) =
      peterssonInnerNorm Γ k f g₁ + peterssonInnerNorm Γ k f g₂ := by
  unfold peterssonInnerNorm
  rw [← MeasureTheory.integral_add (integrableOn_avgSL_petersson f g₁)
    (integrableOn_avgSL_petersson f g₂)]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_fd fun τ _ => ?_
  refine (avgSL_congr _ _ (fun z => ?_) τ).trans
    (avgSL_add (petersson_gamma_inv f g₁) (petersson_gamma_inv f g₂) τ)
  simp only [UpperHalfPlane.petersson, FunLike.coe_add, Pi.add_apply]
  ring

theorem peterssonInnerNorm_smul_left {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    (c : ℂ) (f g : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) :
    peterssonInnerNorm Γ k (c • f) g = conj c * peterssonInnerNorm Γ k f g := by
  unfold peterssonInnerNorm
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_fd fun τ _ => ?_
  refine (avgSL_congr _ _ (fun z => ?_) τ).trans
    (avgSL_smul (conj c) (petersson_gamma_inv f g) τ)
  simp only [UpperHalfPlane.petersson, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul]
  ring

theorem peterssonInnerNorm_smul_right {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    (c : ℂ) (f g : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) :
    peterssonInnerNorm Γ k f (c • g) = c * peterssonInnerNorm Γ k f g := by
  unfold peterssonInnerNorm
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_fd fun τ _ => ?_
  refine (avgSL_congr _ _ (fun z => ?_) τ).trans
    (avgSL_smul c (petersson_gamma_inv f g) τ)
  simp only [UpperHalfPlane.petersson, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem peterssonInnerNorm_conj_symm {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    (f g : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) :
    conj (peterssonInnerNorm Γ k f g) = peterssonInnerNorm Γ k g f := by
  unfold peterssonInnerNorm
  rw [← integral_conj]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_fd fun τ _ => ?_
  refine (avgSL_conj (petersson_gamma_inv f g) τ).symm.trans ?_
  exact avgSL_congr _ _ (fun z => (UpperHalfPlane.petersson_symm k f g z).symm) τ

/-- Pointwise real-valued formula for `petersson k f f τ`. -/
lemma petersson_self_eq_ofReal (k : ℤ) (f : ℍ → ℂ) (τ : ℍ) :
    UpperHalfPlane.petersson k f f τ = ((‖f τ‖ ^ 2 * τ.im ^ k : ℝ) : ℂ) := by
  simp only [UpperHalfPlane.petersson, Complex.conj_mul', Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_zpow]

/-- Pointwise nonnegativity of the real part of `avgSL Γ (petersson k f f) τ`. -/
lemma avgSL_petersson_self_re_nonneg {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    (f : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) (τ : ℍ) :
    0 ≤ (avgSL Γ (UpperHalfPlane.petersson k f f) (petersson_gamma_inv f f) τ).re := by
  let _ : Fintype (SL(2, ℤ) ⧸ Γ) := Subgroup.fintypeQuotientOfFiniteIndex
  unfold avgSL
  have hcast : ((Γ.index : ℂ)⁻¹) = (((Γ.index : ℝ)⁻¹ : ℝ) : ℂ) := by simp
  rw [hcast, Complex.re_ofReal_mul]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun q _ => ?_
  induction q using QuotientGroup.induction_on with
  | H g =>
    change 0 ≤ (UpperHalfPlane.petersson k f f (g⁻¹ • τ)).re
    rw [petersson_self_eq_ofReal, Complex.ofReal_re]
    exact mul_nonneg (sq_nonneg _) (zpow_nonneg (g⁻¹ • τ).im_pos.le k)

/-- Nonnegativity of `Re ⟨f, f⟩_norm`. -/
theorem peterssonInnerNorm_self_re_nonneg {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    (f : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) :
    0 ≤ (peterssonInnerNorm Γ k f f).re := by
  unfold peterssonInnerNorm
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _
    (integrableOn_avgSL_petersson f f)]
  exact MeasureTheory.integral_nonneg fun τ => avgSL_petersson_self_re_nonneg f τ

/-- Positive definiteness: `Re ⟨f, f⟩_norm = 0 → f = 0`. -/
theorem peterssonInnerNorm_self_re_eq_zero {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    (f : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k)
    (h0 : (peterssonInnerNorm Γ k f f).re = 0) : f = 0 := by
  let _ : Fintype (SL(2, ℤ) ⧸ Γ) := Subgroup.fintypeQuotientOfFiniteIndex
  let φ : ℍ → ℝ := fun τ => (avgSL Γ (UpperHalfPlane.petersson k f f) (petersson_gamma_inv f f) τ).re
  have hφ_cont : Continuous φ :=
    Complex.continuous_re.comp (continuous_avgSL
      (UpperHalfPlane.petersson_continuous k f.holo'.continuous f.holo'.continuous) _)
  have hφ_nn : ∀ τ : ℍ, 0 ≤ φ τ := avgSL_petersson_self_re_nonneg f
  have hφ_int : IntegrableOn φ 𝒟 volume :=
    Complex.reCLM.integrable_comp (integrableOn_avgSL_petersson f f)
  have hint0 : ∫ τ in 𝒟, φ τ = 0 := by
    have hre : ∫ τ in 𝒟, φ τ = (peterssonInnerNorm Γ k f f).re :=
      ContinuousLinearMap.integral_comp_comm Complex.reCLM (integrableOn_avgSL_petersson f f)
    exact hre.trans h0
  have hae : φ =ᵐ[volume.restrict (𝒟 : Set ℍ)] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun τ => hφ_nn τ) hφ_int).mp hint0
  have hφ_fdo : ∀ τ ∈ 𝒟ᵒ, φ τ = 0 := by
    intro τ hτ
    by_contra hne
    have hpos : 0 < φ τ := lt_of_le_of_ne (hφ_nn τ) (Ne.symm hne)
    let U : Set ℍ := 𝒟ᵒ ∩ {z : ℍ | 0 < φ z}
    have hU_open : IsOpen U := ModularGroup.isOpen_fdo.inter (isOpen_lt continuous_const hφ_cont)
    have hU_ne : U.Nonempty := ⟨τ, hτ, hpos⟩
    have hU_pos : 0 < volume U := volume_pos_of_isOpen_nonempty hU_open hU_ne
    have hU_sub : U ⊆ 𝒟 := Set.inter_subset_left.trans ModularGroup.fdo_subset_fd
    have hU_null : volume U = 0 := by
      have h1 : volume (U ∩ {z : ℍ | φ z ≠ 0}) = 0 := by
        have h2 : volume.restrict (𝒟 : Set ℍ) {z : ℍ | φ z ≠ 0} = 0 := hae
        rw [Measure.restrict_apply (isOpen_ne_fun hφ_cont continuous_const).measurableSet,
          Set.inter_comm] at h2
        exact measure_mono_null (Set.inter_subset_inter_left _ hU_sub) h2
      have hU_eq : U ∩ {z : ℍ | φ z ≠ 0} = U := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_left_iff_imp]
        intro hz; exact ne_of_gt hz.2
      rwa [hU_eq] at h1
    exact hU_pos.ne' hU_null
  have hf_fdo : ∀ τ ∈ 𝒟ᵒ, f τ = 0 := by
    intro τ hτ
    have hφ0 := hφ_fdo τ hτ
    simp only [φ, avgSL] at hφ0
    have hcast : ((Γ.index : ℂ)⁻¹) = (((Γ.index : ℝ)⁻¹ : ℝ) : ℂ) := by simp
    rw [hcast, Complex.re_ofReal_mul] at hφ0
    have hidx_pos : (0 : ℝ) < (Γ.index : ℝ)⁻¹ :=
      inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := Γ))))
    have hsum0 : (∑ q : SL(2, ℤ) ⧸ Γ,
        (cosetEval Γ (UpperHalfPlane.petersson k f f) (petersson_gamma_inv f f) q τ).re) = 0 := by
      rw [← Complex.re_sum]
      exact (mul_eq_zero.mp hφ0).resolve_left hidx_pos.ne'
    have hterm_nn : ∀ q ∈ (Finset.univ : Finset (SL(2, ℤ) ⧸ Γ)),
        0 ≤ (cosetEval Γ (UpperHalfPlane.petersson k f f) (petersson_gamma_inv f f) q τ).re := by
      intro q _
      induction q using QuotientGroup.induction_on with
      | H g =>
        change 0 ≤ (UpperHalfPlane.petersson k f f (g⁻¹ • τ)).re
        rw [petersson_self_eq_ofReal, Complex.ofReal_re]
        exact mul_nonneg (sq_nonneg _) (zpow_nonneg (g⁻¹ • τ).im_pos.le k)
    have h1_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0 (⟦1⟧ : SL(2, ℤ) ⧸ Γ)
      (Finset.mem_univ _)
    change (UpperHalfPlane.petersson k f f ((1 : SL(2, ℤ))⁻¹ • τ)).re = 0 at h1_zero
    rw [inv_one, one_smul, petersson_self_eq_ofReal, Complex.ofReal_re] at h1_zero
    have him_ne : (τ.im ^ k : ℝ) ≠ 0 := zpow_ne_zero k τ.im_ne_zero
    have hnorm0 : ‖f τ‖ ^ 2 = 0 := (mul_eq_zero.mp h1_zero).resolve_right him_ne
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  let F : ℂ → ℂ := f ∘ UpperHalfPlane.ofComplex
  have hF_diff : DifferentiableOn ℂ F {z : ℂ | 0 < z.im} :=
    UpperHalfPlane.mdifferentiable_iff.mp f.holo'
  have hF_anal : AnalyticOnNhd ℂ F {z : ℂ | 0 < z.im} :=
    hF_diff.analyticOnNhd UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hconn : IsPreconnected ({z : ℂ | 0 < z.im} : Set ℂ) := by
    refine Convex.isPreconnected ?_
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]; simpa using hy
    · nlinarith
  let z₀ : ℂ := (2 : ℂ) * Complex.I
  have hz₀_mem : z₀ ∈ ({z : ℂ | 0 < z.im} : Set ℂ) := by simp [z₀]
  have hU_open : IsOpen ((↑) '' 𝒟ᵒ : Set ℂ) :=
    UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ ModularGroup.isOpen_fdo
  have hz₀_fdo : z₀ ∈ ((↑) '' 𝒟ᵒ : Set ℂ) := ⟨⟨z₀, hz₀_mem⟩, two_mul_I_mem_fdo, rfl⟩
  have hF_ev : F =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [hU_open.mem_nhds hz₀_fdo] with z hz
    rcases hz with ⟨τ, hτ, rfl⟩
    simp only [F, Function.comp_apply, UpperHalfPlane.ofComplex_apply, Pi.zero_apply]
    exact hf_fdo τ hτ
  have hF_zero : EqOn F 0 {z : ℂ | 0 < z.im} :=
    hF_anal.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hz₀_mem hF_ev
  ext τ
  have hτ_eq := hF_zero τ.im_pos
  change f τ = 0
  simpa only [F, Function.comp_apply, UpperHalfPlane.ofComplex_apply, Pi.zero_apply] using hτ_eq

/-! ## 3. Canonical `InnerProductSpace ℂ`, `CompleteSpace`, and Level-Independence -/

/-- `InnerProductSpace.Core` for the index-normalized Petersson inner product on `CuspForm Γ k`. -/
@[instance_reducible]
noncomputable def peterssonCore (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (k : ℤ) :
    InnerProductSpace.Core ℂ (CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) where
  inner := peterssonInnerNorm Γ k
  conj_inner_symm f g := peterssonInnerNorm_conj_symm g f
  re_inner_nonneg := peterssonInnerNorm_self_re_nonneg
  definite f h := peterssonInnerNorm_self_re_eq_zero f (by rw [h]; rfl)
  add_left := peterssonInnerNorm_add_left
  smul_left f g c := peterssonInnerNorm_smul_left c f g

noncomputable instance instNormedAddCommGroupCuspForm (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (k : ℤ) : NormedAddCommGroup (CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℂ _ _ _ _ (peterssonCore Γ k)

noncomputable instance instInnerProductSpaceCuspForm (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (k : ℤ) : InnerProductSpace ℂ (CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) :=
  InnerProductSpace.ofCore (peterssonCore Γ k).toCore

@[simp]
lemma cuspForm_inner_eq_peterssonInnerNorm (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (k : ℤ)
    (f g : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) :
    ⟪f, g⟫_ℂ = peterssonInnerNorm Γ k f g := rfl

noncomputable instance instCompleteSpaceCuspForm (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (k : ℤ) :
    CompleteSpace (CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) :=
  haveI := finiteDimensional_cuspForm Γ k
  FiniteDimensional.completeSpace ℂ (CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k)

/-- **Level-Independence:** Restricting cusp forms from `Γ₂` to a smaller finite-index subgroup
`Γ₁ ≤ Γ₂` preserves the index-normalized Petersson inner product identically. -/
theorem peterssonInnerNorm_restrict {Γ₁ Γ₂ : Subgroup SL(2, ℤ)} [Γ₁.FiniteIndex] [Γ₂.FiniteIndex]
    (hle : Γ₁ ≤ Γ₂) {k : ℤ} (f g : CuspForm (Γ₂ : Subgroup (GL (Fin 2) ℝ)) k) :
    peterssonInnerNorm Γ₁ k
        (CuspForm.restrict (Subgroup.map_mono hle) f)
        (CuspForm.restrict (Subgroup.map_mono hle) g) =
      peterssonInnerNorm Γ₂ k f g := by
  unfold peterssonInnerNorm
  refine MeasureTheory.setIntegral_congr_fun measurableSet_fd fun τ _ => ?_
  exact avgSL_eq_of_le hle (petersson_gamma_inv f g) τ

/-- Pointwise congruence for `peterssonInnerNorm`. -/
lemma peterssonInnerNorm_congr {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    {f₁ f₂ g₁ g₂ : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k}
    (hf : ∀ τ, f₁ τ = f₂ τ) (hg : ∀ τ, g₁ τ = g₂ τ) :
    peterssonInnerNorm Γ k f₁ g₁ = peterssonInnerNorm Γ k f₂ g₂ := by
  rw [DFunLike.ext f₁ f₂ hf, DFunLike.ext g₁ g₂ hg]

/-! ## Concrete Non-Vacuity Witnesses (`non-vacuity witness check`) -/

/-- Witness 1: Ramanujan's discriminant `Δ ∈ S₁₂(Γ₀(1))` has strictly positive Petersson norm
(`0 < Re ⟪Δ, Δ⟫_ℂ` and `⟪Δ, Δ⟫_ℂ ≠ 0`). -/
example :
    0 < (peterssonInnerNorm (Gamma0 1) 12
        FormalMath.ModularForms.discriminantGamma0
        FormalMath.ModularForms.discriminantGamma0).re ∧
      ⟪FormalMath.ModularForms.discriminantGamma0,
        FormalMath.ModularForms.discriminantGamma0⟫_ℂ ≠ 0 := by
  have hne := FormalMath.ModularForms.discriminantGamma0_ne_zero
  have hnn := peterssonInnerNorm_self_re_nonneg
    FormalMath.ModularForms.discriminantGamma0
  have hre_ne : (peterssonInnerNorm (Gamma0 1) 12
      FormalMath.ModularForms.discriminantGamma0
      FormalMath.ModularForms.discriminantGamma0).re ≠ 0 := fun h0 =>
    hne (peterssonInnerNorm_self_re_eq_zero _ h0)
  have hre_pos : 0 < (peterssonInnerNorm (Gamma0 1) 12
      FormalMath.ModularForms.discriminantGamma0
      FormalMath.ModularForms.discriminantGamma0).re :=
    lt_of_le_of_ne hnn hre_ne.symm
  refine ⟨hre_pos, fun h0 => hre_ne ?_⟩
  rw [cuspForm_inner_eq_peterssonInnerNorm] at h0
  simp [h0]

/-- Witness 2: Level-independence on `Δ` restricted from `Γ₀(1)` to `Γ₁(1)`. -/
example :
    peterssonInnerNorm (Gamma1 1) 12
        FormalMath.ModularForms.discriminantGamma1
        FormalMath.ModularForms.discriminantGamma1 =
      peterssonInnerNorm (Gamma0 1) 12
        FormalMath.ModularForms.discriminantGamma0
        FormalMath.ModularForms.discriminantGamma0 :=
  peterssonInnerNorm_restrict (Gamma1_in_Gamma0 1) _ _

end Foundations.LibGL2
