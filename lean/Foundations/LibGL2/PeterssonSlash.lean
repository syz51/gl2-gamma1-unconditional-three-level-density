/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-GL2` :
`GL₂⁺(ℚ)` slash-invariance (`⟨f |_k α, g |_k α⟩ = (det α)^(k-2) ⟨f, g⟩`) and adjugate
adjointness (`⟨f |_k α, g⟩ = ⟨f, g |_k ((det α) • α⁻¹)⟩`) for the Petersson inner product.
-/
import Foundations.LibGL2.Petersson

/-!
# `GL₂⁺(ℚ)` Slash-Invariance and Adjugate Adjointness of the Petersson Inner Product

* `cuspFormSlashConjGL α f`: translates `f : CuspForm Γ k` by `α : GL (Fin 2) ℚ` to
  `CuspForm (conjGL Γ αℝ) k`.
* `peterssonInnerNorm_slash_GLPos`: `⟨f |_k α, g |_k α⟩_norm = (det α)^(k - 2) · ⟨f, g⟩_norm`
  for every `α ∈ GL₂⁺(ℚ)`.
* `slash_scalar_pos`: `(f ∣[k] (c • 1)) = c^(k - 2) • f` for `c > 0`.
* `glAdjugate α := α.det • α⁻¹` and `peterssonInnerNorm_slash_adjugate`:
  `⟨f |_k α, g⟩_norm = ⟨f, g |_k (glAdjugate α)⟩_norm`.
-/

set_option autoImplicit false

namespace Foundations.LibGL2

open MeasureTheory Complex UpperHalfPlane ModularForm ModularGroup CongruenceSubgroup
open Matrix.SpecialLinearGroup Filter Set
open scoped MatrixGroups Modular ModularForm ComplexConjugate Topology Real Pointwise InnerProductSpace

/-- Translation of a cusp form `f : CuspForm Γ k` by `α : GL (Fin 2) ℚ` yields a cusp form for
`conjGL Γ αℝ`. -/
noncomputable def cuspFormSlashConjGL (α : GL (Fin 2) ℚ) {Γ : Subgroup SL(2, ℤ)} {k : ℤ}
    (f : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) :
    CuspForm (conjGL Γ (α.map (Rat.castHom ℝ)) : Subgroup (GL (Fin 2) ℝ)) k :=
  CuspForm.restrict (by
    rintro _ ⟨γ, hγ, rfl⟩
    obtain ⟨δ, hδ, hδeq⟩ := CongruenceSubgroup.mem_conjGL.mp hγ
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    refine ⟨δ, hδ, ?_⟩
    simpa [ConjAct.smul_def, Matrix.SpecialLinearGroup.mapGL] using hδeq)
    (CuspForm.translate f (α.map (Rat.castHom ℝ)))

@[simp]
lemma cuspFormSlashConjGL_coe (α : GL (Fin 2) ℚ) {Γ : Subgroup SL(2, ℤ)} {k : ℤ}
    (f : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) :
    (cuspFormSlashConjGL α f : ℍ → ℂ) = (f : ℍ → ℂ) ∣[k] (α.map (Rat.castHom ℝ)) := rfl

lemma map_ratCast_det (α : GL (Fin 2) ℚ) :
    ((α.map (Rat.castHom ℝ)).det : ℝ) = (α.det.val : ℝ) := by
  change ((α.val.map (Rat.castHom ℝ)).det) = ((Rat.castHom ℝ) α.val.det)
  exact (RingHom.map_det (Rat.castHom ℝ) α.val).symm

/-- **`GL₂⁺(ℚ)` Slash-Invariance of the Petersson Inner Product:**
`⟨f |_k α, g |_k α⟩_norm = (det α)^(k - 2) · ⟨f, g⟩_norm`. -/
theorem peterssonInnerNorm_slash_GLPos (α : GL (Fin 2) ℚ) (hdet : 0 < (α.det.val : ℝ))
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    (f g : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) :
    peterssonInnerNorm (conjGL Γ (α.map (Rat.castHom ℝ))) k
        (cuspFormSlashConjGL α f) (cuspFormSlashConjGL α g) =
      ((α.det.val : ℝ) : ℂ) ^ (k - 2) * peterssonInnerNorm Γ k f g := by
  set αℝ : GL (Fin 2) ℝ := α.map (Rat.castHom ℝ)
  have hdet_eq : (αℝ.det : ℝ) = (α.det.val : ℝ) := map_ratCast_det α
  have hdetℝ : 0 < (αℝ.det : ℝ) := hdet_eq.symm ▸ hdet
  have hdetℝ_val : 0 < αℝ.val.det := by simpa [Matrix.GeneralLinearGroup.val_det_apply] using hdetℝ
  have habs : |(αℝ.det : ℝ)| = (α.det.val : ℝ) := by rw [abs_of_pos hdetℝ, hdet_eq]
  have hp_slash : ∀ τ : ℍ,
      UpperHalfPlane.petersson k (cuspFormSlashConjGL α f) (cuspFormSlashConjGL α g) τ =
        ((α.det.val : ℝ) : ℂ) ^ (k - 2) * UpperHalfPlane.petersson k f g (αℝ • τ) := by
    intro τ
    rw [cuspFormSlashConjGL_coe, cuspFormSlashConjGL_coe, UpperHalfPlane.petersson_slash, habs]
    have hσ : UpperHalfPlane.σ αℝ = ContinuousAlgEquiv.refl ℝ ℂ := by
      unfold UpperHalfPlane.σ
      exact ite_eq_left_iff.mpr fun h => absurd hdetℝ_val h
    rw [hσ, ContinuousAlgEquiv.refl_apply]
  have hinv' : ∀ γ ∈ conjGL Γ αℝ, ∀ τ : ℍ,
      UpperHalfPlane.petersson k f g (αℝ • (γ • τ)) = UpperHalfPlane.petersson k f g (αℝ • τ) := by
    intro γ hγ τ
    obtain ⟨δ, hδ, hδeq⟩ := CongruenceSubgroup.mem_conjGL.mp hγ
    have hsm : αℝ • (γ • τ) = δ • (αℝ • τ) := by
      change αℝ • ((γ : GL (Fin 2) ℝ) • τ) = (δ : GL (Fin 2) ℝ) • (αℝ • τ)
      rw [← mul_smul, ← mul_smul, hδeq, inv_mul_cancel_right]
    rw [hsm, petersson_gamma_inv f g δ hδ]
  have hchg : ∫ τ in 𝒟, avgSL (conjGL Γ αℝ) (fun τ => UpperHalfPlane.petersson k f g (αℝ • τ))
        hinv' τ = ∫ τ in 𝒟, avgSL Γ (UpperHalfPlane.petersson k f g) (petersson_gamma_inv f g) τ :=
    avgSL_integral_conjGL α Γ
      (UpperHalfPlane.petersson_continuous k f.holo'.continuous g.holo'.continuous)
      (CuspFormClass.petersson_bounded_left k (Γ : Subgroup (GL (Fin 2) ℝ)) f g)
      (petersson_gamma_inv f g)
  unfold peterssonInnerNorm
  rw [← hchg, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_fd fun τ _ => ?_
  have hinv_mul : ∀ γ ∈ conjGL Γ αℝ, ∀ z : ℍ,
      (((α.det.val : ℝ) : ℂ) ^ (k - 2) * UpperHalfPlane.petersson k f g (αℝ • (γ • z))) =
        (((α.det.val : ℝ) : ℂ) ^ (k - 2) * UpperHalfPlane.petersson k f g (αℝ • z)) :=
    fun γ hγ z => by rw [hinv' γ hγ z]
  exact (avgSL_congr (petersson_gamma_inv (cuspFormSlashConjGL α f) (cuspFormSlashConjGL α g))
    hinv_mul hp_slash τ).trans (avgSL_smul _ hinv' τ)

/-- Action of a positive scalar matrix `c • 1 : GL (Fin 2) ℝ` under Mathlib's weight-`k` slash:
`(f ∣[k] (c • 1)) = c^(k - 2) • f`. -/
lemma slash_scalar_pos {c : ℝ} (hc : 0 < c) (k : ℤ) (f : ℍ → ℂ) :
    f ∣[k] (Units.mk0 c hc.ne' • (1 : GL (Fin 2) ℝ)) = ((c : ℂ) ^ (k - 2)) • f := by
  ext τ
  have hdet : ((Units.mk0 c hc.ne' • (1 : GL (Fin 2) ℝ)).det : ℝ) = c ^ 2 := by
    simp [Matrix.GeneralLinearGroup.val_det_apply, sq]
  have hdet_pos : 0 < ((Units.mk0 c hc.ne' • (1 : GL (Fin 2) ℝ)).det : ℝ) := by
    rw [hdet]; positivity
  have hdet_val : 0 < ((Units.mk0 c hc.ne' • (1 : GL (Fin 2) ℝ)).val).det := by
    simpa [Matrix.GeneralLinearGroup.val_det_apply] using hdet_pos
  have hsmul : (Units.mk0 c hc.ne' • (1 : GL (Fin 2) ℝ)) • τ = τ := by
    ext
    rw [UpperHalfPlane.coe_smul_of_det_pos hdet_pos]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom, hc.ne']
  have hdenom : UpperHalfPlane.denom (Units.mk0 c hc.ne' • (1 : GL (Fin 2) ℝ)) τ = (c : ℂ) := by
    simp [UpperHalfPlane.denom]
  have hσ : UpperHalfPlane.σ (Units.mk0 c hc.ne' • (1 : GL (Fin 2) ℝ)) =
      ContinuousAlgEquiv.refl ℝ ℂ := by
    unfold UpperHalfPlane.σ
    exact ite_eq_left_iff.mpr fun h => absurd hdet_val h
  rw [ModularForm.slash_apply, hσ, ContinuousAlgEquiv.refl_apply,
    hsmul, hdet, abs_of_pos (sq_pos_of_pos hc), hdenom, Pi.smul_apply, smul_eq_mul]
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  push_cast
  rw [show (c : ℂ) ^ 2 = (c : ℂ) ^ (2 : ℤ) by norm_cast, ← zpow_mul, mul_assoc, ← zpow_add₀ hcC]
  ring_nf

/-- Adjugate in `GL (Fin 2) ℚ`: `α* := (det α) • α⁻¹`. -/
noncomputable def glAdjugate (α : GL (Fin 2) ℚ) : GL (Fin 2) ℚ :=
  α.det • α⁻¹

lemma glAdjugate_mul_left (α : GL (Fin 2) ℚ) :
    α * glAdjugate α = α.det • (1 : GL (Fin 2) ℚ) := by
  apply Units.ext
  change α.val * ((α.det : ℚ) • (α⁻¹ : GL (Fin 2) ℚ).val) =
    (α.det : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ)
  rw [Matrix.mul_smul,
    show α.val * (α⁻¹ : GL (Fin 2) ℚ).val = 1 from congrArg Units.val (mul_inv_cancel α)]

lemma glAdjugate_det (α : GL (Fin 2) ℚ) : (glAdjugate α).det = α.det := by
  apply Units.ext
  change ((glAdjugate α : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).det = (α.det : ℚ)
  have h1 : ((glAdjugate α : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
      (α.det : ℚ) • ((α⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) := by
    ext i j; rfl
  rw [h1, Matrix.det_smul, Fintype.card_fin]
  have hinv : ((α⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).det = (α.det : ℚ)⁻¹ := by
    have hmul : (α : Matrix (Fin 2) (Fin 2) ℚ) * ((α⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) = 1 :=
      congrArg Units.val (mul_inv_cancel α)
    have hd := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at hd
    exact eq_inv_of_mul_eq_one_right hd
  rw [hinv, sq]
  exact mul_inv_cancel_right₀ α.det.ne_zero _

/-- **Adjugate Adjointness of Slash Operators:**
For any `α : GL (Fin 2) ℚ` with `0 < α.det.val`, finite-index `Γ ≤ SL(2, ℤ)`, and
`f, g : CuspForm Γ k`: `⟨f |_k α, g⟩_norm = ⟨f, g |_k (glAdjugate α)⟩_norm`. -/
theorem peterssonInnerNorm_slash_adjugate (α : GL (Fin 2) ℚ) (hdet : 0 < (α.det.val : ℝ))
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    (f g : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) :
    peterssonInnerNorm (Γ ⊓ conjGL Γ (α.map (Rat.castHom ℝ))) k
        (CuspForm.restrict (Subgroup.map_mono inf_le_right) (cuspFormSlashConjGL α f))
        (CuspForm.restrict (Subgroup.map_mono inf_le_left) g) =
      peterssonInnerNorm (Γ ⊓ conjGL Γ ((glAdjugate α).map (Rat.castHom ℝ))) k
        (CuspForm.restrict (Subgroup.map_mono inf_le_left) f)
        (CuspForm.restrict (Subgroup.map_mono inf_le_right) (cuspFormSlashConjGL (glAdjugate α) g)) := by
  set αs := glAdjugate α
  set αℝ := α.map (Rat.castHom ℝ)
  set αsℝ := αs.map (Rat.castHom ℝ)
  have hdet_s : 0 < (αs.det.val : ℝ) := by rw [glAdjugate_det]; exact hdet
  set Γ₁ := Γ ⊓ conjGL Γ αℝ
  set Γ₂ := Γ ⊓ conjGL Γ αsℝ
  set Γ₃ := conjGL Γ₁ αsℝ
  have hmul : αℝ * αsℝ = Units.mk0 (α.det.val : ℝ) hdet.ne' • (1 : GL (Fin 2) ℝ) := by
    have hq := glAdjugate_mul_left α
    apply Units.ext
    ext i j
    have hij := congrArg (fun M : GL (Fin 2) ℚ => (Rat.castHom ℝ) (M.val i j)) hq
    have h1 : ((αℝ * αsℝ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j =
        (Rat.castHom ℝ) ((α * αs : GL (Fin 2) ℚ).val i j) := by
      have : αℝ * αsℝ = (α * αs).map (Rat.castHom ℝ) := (map_mul _ α αs).symm
      rw [this]; rfl
    rw [h1, hij]
    change (Rat.castHom ℝ) ((α.det : ℚ) * (1 : Matrix (Fin 2) (Fin 2) ℚ) i j) =
      (α.det.val : ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
    rw [map_mul]
    congr 1
    by_cases h : i = j <;> simp [h, Matrix.one_apply]
  let f₁ : CuspForm (Γ₁ : Subgroup (GL (Fin 2) ℝ)) k :=
    CuspForm.restrict (Subgroup.map_mono inf_le_right) (cuspFormSlashConjGL α f)
  let g₁ : CuspForm (Γ₁ : Subgroup (GL (Fin 2) ℝ)) k :=
    CuspForm.restrict (Subgroup.map_mono inf_le_left) g
  have hLHS := peterssonInnerNorm_slash_GLPos αs hdet_s (Γ := Γ₁) f₁ g₁
  rw [glAdjugate_det] at hLHS
  have hΓ₃_le_Γ : Γ₃ ≤ Γ := by
    intro γ hγ
    obtain ⟨δ, ⟨_, hδ⟩, hδeq⟩ := CongruenceSubgroup.mem_conjGL.mp hγ
    obtain ⟨ε, hε, hεeq⟩ := CongruenceSubgroup.mem_conjGL.mp hδ
    have hEq : (ε : GL (Fin 2) ℝ) = (γ : GL (Fin 2) ℝ) := by
      have hcomm : ∀ x : GL (Fin 2) ℝ, (αℝ * αsℝ) * x * (αℝ * αsℝ)⁻¹ = x := by
        intro x
        rw [hmul]
        set u : ℝˣ := Units.mk0 (α.det.val : ℝ) hdet.ne'
        have hinv_u : (u • (1 : GL (Fin 2) ℝ))⁻¹ = u⁻¹ • (1 : GL (Fin 2) ℝ) := by
          apply mul_left_cancel (a := u • (1 : GL (Fin 2) ℝ))
          rw [mul_inv_cancel]
          apply Units.ext
          symm
          change ((u : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
              (((u⁻¹ : ℝˣ) : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
          have : (u : ℝ) * ((u⁻¹ : ℝˣ) : ℝ) = 1 := mul_inv_cancel₀ hdet.ne'
          rw [this, one_smul]
        rw [hinv_u]
        apply Units.ext
        change ((u : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * x.val *
            (((u⁻¹ : ℝˣ) : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = x.val
        rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
        have : ((u⁻¹ : ℝˣ) : ℝ) * (u : ℝ) = 1 := inv_mul_cancel₀ hdet.ne'
        rw [this, one_smul]
      calc (ε : GL (Fin 2) ℝ)
          = αℝ * (δ : GL (Fin 2) ℝ) * αℝ⁻¹ := hεeq
        _ = αℝ * (αsℝ * (γ : GL (Fin 2) ℝ) * αsℝ⁻¹) * αℝ⁻¹ := by rw [hδeq]
        _ = (αℝ * αsℝ) * (γ : GL (Fin 2) ℝ) * (αℝ * αsℝ)⁻¹ := by group
        _ = (γ : GL (Fin 2) ℝ) := hcomm _
    have hεγ : ε = γ := Matrix.SpecialLinearGroup.mapGL_injective hEq
    rwa [← hεγ]
  have hΓ₃_le_Γ₂ : Γ₃ ≤ Γ₂ := by
    refine le_inf hΓ₃_le_Γ ?_
    intro γ hγ
    obtain ⟨δ, ⟨hδ, _⟩, hδeq⟩ := CongruenceSubgroup.mem_conjGL.mp hγ
    exact CongruenceSubgroup.mem_conjGL.mpr ⟨δ, hδ, hδeq⟩
  let f₂ : CuspForm (Γ₂ : Subgroup (GL (Fin 2) ℝ)) k :=
    CuspForm.restrict (Subgroup.map_mono inf_le_left) f
  let g₂ : CuspForm (Γ₂ : Subgroup (GL (Fin 2) ℝ)) k :=
    CuspForm.restrict (Subgroup.map_mono inf_le_right) (cuspFormSlashConjGL αs g)
  have hleft_pt : ∀ τ : ℍ,
      (cuspFormSlashConjGL αs f₁) τ =
      ((((α.det.val : ℝ) : ℂ) ^ (k - 2)) • CuspForm.restrict (Subgroup.map_mono hΓ₃_le_Γ₂) f₂) τ := by
    intro τ
    change (((f : ℍ → ℂ) ∣[k] αℝ) ∣[k] αsℝ) τ = _
    rw [← SlashAction.slash_mul, hmul, slash_scalar_pos hdet]
    rfl
  have hright_pt : ∀ τ : ℍ,
      (cuspFormSlashConjGL αs g₁) τ =
      (CuspForm.restrict (Subgroup.map_mono hΓ₃_le_Γ₂) g₂) τ := fun _ => rfl
  have hstep : peterssonInnerNorm Γ₃ k
      (cuspFormSlashConjGL αs f₁)
      (cuspFormSlashConjGL αs g₁) =
      (((α.det.val : ℝ) : ℂ) ^ (k - 2)) * peterssonInnerNorm Γ₂ k f₂ g₂ := by
    rw [peterssonInnerNorm_congr hleft_pt hright_pt, peterssonInnerNorm_smul_left]
    have hconj_det : conj (((α.det.val : ℝ) : ℂ) ^ (k - 2)) = ((α.det.val : ℝ) : ℂ) ^ (k - 2) := by
      rw [← Complex.ofReal_zpow, Complex.conj_ofReal, Complex.ofReal_zpow]
    rw [hconj_det, peterssonInnerNorm_restrict hΓ₃_le_Γ₂ f₂ g₂]
  have hEq := hstep.symm.trans hLHS
  have hne : (((α.det.val : ℝ) : ℂ) ^ (k - 2)) ≠ 0 :=
    zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr hdet.ne')
  exact (mul_left_cancel₀ hne hEq).symm

/-- Concrete non-vacuity witness: `peterssonInnerNorm_slash_GLPos` on `Δ` with `1 : GL (Fin 2) ℚ`. -/
example :
    peterssonInnerNorm (conjGL (Gamma0 1) ((1 : GL (Fin 2) ℚ).map (Rat.castHom ℝ))) 12
        (cuspFormSlashConjGL (1 : GL (Fin 2) ℚ)
          FormalMath.ModularForms.discriminantGamma0)
        (cuspFormSlashConjGL (1 : GL (Fin 2) ℚ)
          FormalMath.ModularForms.discriminantGamma0) =
      peterssonInnerNorm (Gamma0 1) 12
        FormalMath.ModularForms.discriminantGamma0
        FormalMath.ModularForms.discriminantGamma0 := by
  simpa using peterssonInnerNorm_slash_GLPos (1 : GL (Fin 2) ℚ) (by simp)
    FormalMath.ModularForms.discriminantGamma0
    FormalMath.ModularForms.discriminantGamma0

end Foundations.LibGL2
