/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-GL2` :
Full Fricke involution `W_q` on `CuspForm (Gamma0 q) k`, proving `frickeOp_sq : W_q (W_q f) = f`,
Petersson unitarity, self-adjointness, and the exact imaginary-axis transformation law
`f (i u⁻¹ / √q) = I^k u^k (W_q f) (i u / √q)` feeding directly into `LFunctionAFE`.
-/
import Foundations.LibGL2.HeckeNewforms

set_option autoImplicit false

namespace Foundations.LibGL2

open Complex UpperHalfPlane ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open FormalMath.ModularForms
open scoped MatrixGroups ModularForm Real Pointwise ComplexConjugate

/-! ## 1. Full Fricke Involution `W_q` on `CuspForm (Gamma0 q) k` -/

/-- The Fricke matrix `w_q = [[0, -1], [q, 0]] ∈ GL₂⁺(ℚ)` of determinant `q`. -/
noncomputable def frickeMat (q : ℕ) [NeZero q] : GL (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(0 : ℚ), -1; (q : ℚ), 0] (by
    rw [Matrix.det_fin_two_of]
    simp [NeZero.ne q])

lemma frickeMat_det (q : ℕ) [NeZero q] : ((frickeMat q).det : ℚ) = (q : ℚ) := by
  change (!![(0 : ℚ), -1; (q : ℚ), 0]).det = (q : ℚ)
  rw [Matrix.det_fin_two_of]; ring

lemma frickeMat_det_pos (q : ℕ) [NeZero q] : 0 < ((frickeMat q).det.val : ℝ) := by
  rw [frickeMat_det]; exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)

/-- `frickeMat q` normalizes `Gamma0 q`: `conjGL (Gamma0 q) w_q = Gamma0 q`. -/
lemma conjGL_gamma0_frickeMat (q : ℕ) [NeZero q] :
    conjGL (Gamma0 q) ((frickeMat q).map (Rat.castHom ℝ)) = Gamma0 q := by
  have hsub : ∀ γ ∈ Gamma0 q,
      ∃ δ ∈ Gamma0 q, (δ : GL (Fin 2) ℝ) * ((frickeMat q).map (Rat.castHom ℝ)) =
        ((frickeMat q).map (Rat.castHom ℝ)) * (γ : GL (Fin 2) ℝ) := by
    intro γ hγ
    have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      have h := γ.2; rw [Matrix.det_fin_two] at h; exact h
    have hc : (q : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)
    obtain ⟨c', hc'⟩ := hc
    let δ : SL(2, ℤ) := ⟨!![γ 1 1, -c'; -(q : ℤ) * γ 0 1, γ 0 0], by
      rw [Matrix.det_fin_two_of]; linear_combination hdet + γ 0 1 * hc'⟩
    refine ⟨δ, by rw [Gamma0_mem]; simp [δ], ?_⟩
    have hval : ∀ (σ : SL(2, ℤ)) i j, ((σ : GL (Fin 2) ℝ).val) i j = (σ.1 i j : ℝ) :=
      fun _ _ _ => rfl
    apply Units.ext; ext i j
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hval]
    fin_cases i <;> fin_cases j <;>
      simp [frickeMat, δ] <;>
      exact_mod_cast (by linarith [hc'] : _)
  ext γ
  rw [CongruenceSubgroup.mem_conjGL]
  constructor
  · rintro ⟨δ, hδ, hδeq⟩
    obtain ⟨ε, hε, hεeq⟩ := hsub δ hδ
    have hsq : ((frickeMat q).map (Rat.castHom ℝ)) * ((frickeMat q).map (Rat.castHom ℝ)) =
        Units.mk0 (-(q : ℝ)) (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne q))) • (1 : GL (Fin 2) ℝ) := by
      apply Units.ext; ext i j
      fin_cases i <;> fin_cases j <;> simp [frickeMat, Matrix.mul_apply]
    have hγeq : (γ : GL (Fin 2) ℝ) = (ε : GL (Fin 2) ℝ) := by
      have h1 : ((frickeMat q).map (Rat.castHom ℝ)) * (γ : GL (Fin 2) ℝ) =
          (δ : GL (Fin 2) ℝ) * ((frickeMat q).map (Rat.castHom ℝ)) := by
        rw [hδeq, inv_mul_cancel_right]
      have h2 : (((frickeMat q).map (Rat.castHom ℝ)) * ((frickeMat q).map (Rat.castHom ℝ))) *
          (γ : GL (Fin 2) ℝ) =
          (ε : GL (Fin 2) ℝ) *
            (((frickeMat q).map (Rat.castHom ℝ)) * ((frickeMat q).map (Rat.castHom ℝ))) := by
        rw [mul_assoc, h1, ← mul_assoc, ← hεeq, mul_assoc]
      have hcomm : ∀ x : GL (Fin 2) ℝ,
          (((frickeMat q).map (Rat.castHom ℝ)) * ((frickeMat q).map (Rat.castHom ℝ))) * x =
            x * (((frickeMat q).map (Rat.castHom ℝ)) * ((frickeMat q).map (Rat.castHom ℝ))) := by
        intro x; rw [hsq]; apply Units.ext; ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> ring
      rw [hcomm] at h2
      exact mul_right_cancel h2
    exact (sl_int_mapGL_injective hγeq) ▸ hε
  · intro hγ
    obtain ⟨δ, hδ, hδeq⟩ := hsub γ hγ
    refine ⟨δ, hδ, ?_⟩
    exact eq_mul_inv_of_mul_eq hδeq

/-- Normalization scalar `q^(1 - k/2)` for the Fricke / Atkin–Lehner involution. -/
noncomputable def frickeScale (n : ℕ) (k : ℤ) : ℂ :=
  ((n : ℝ) ^ (1 - (k : ℝ) / 2) : ℝ)

lemma frickeScale_sq {n : ℕ} (hn : n ≠ 0) (k : ℤ) :
    frickeScale n k * frickeScale n k = ((n : ℝ) : ℂ) ^ (2 - k) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  unfold frickeScale
  rw [← Complex.ofReal_mul, ← Real.rpow_add hnR, ← Complex.ofReal_zpow]
  congr 1
  rw [show (1 - (k : ℝ) / 2) + (1 - (k : ℝ) / 2) = ((2 - k : ℤ) : ℝ) by push_cast; ring,
    Real.rpow_intCast]

/-- Full Fricke involution `W_q : CuspForm (Gamma0 q) k →ₗ[ℂ] CuspForm (Gamma0 q) k`,
`(W_q f) τ = q^(1 - k/2) · (f ∣[k] [[0, -1], [q, 0]]) τ`. -/
noncomputable def frickeOp (q : ℕ) [NeZero q] (k : ℤ) :
    CuspForm (Gamma0 q) k →ₗ[ℂ] CuspForm (Gamma0 q) k where
  toFun f :=
    frickeScale q k • CuspForm.restrict
      (Subgroup.map_mono (conjGL_gamma0_frickeMat q).symm.le)
      (cuspFormSlashConjGL (frickeMat q) f)
  map_add' f g := by
    ext τ
    change frickeScale q k * (((f : ℍ → ℂ) + (g : ℍ → ℂ)) ∣[k] ((frickeMat q).map (Rat.castHom ℝ))) τ =
      frickeScale q k * ((f : ℍ → ℂ) ∣[k] ((frickeMat q).map (Rat.castHom ℝ))) τ +
      frickeScale q k * ((g : ℍ → ℂ) ∣[k] ((frickeMat q).map (Rat.castHom ℝ))) τ
    rw [SlashAction.add_slash, Pi.add_apply, mul_add]
  map_smul' c f := by
    ext τ
    have hdetℝ : 0 < ((frickeMat q).map (Rat.castHom ℝ)).val.det := by
      rw [← Matrix.GeneralLinearGroup.val_det_apply, map_ratCast_det]; exact frickeMat_det_pos q
    have hσ : UpperHalfPlane.σ ((frickeMat q).map (Rat.castHom ℝ)) = ContinuousAlgEquiv.refl ℝ ℂ := by
      unfold UpperHalfPlane.σ; exact ite_eq_left_iff.mpr fun h => absurd hdetℝ h
    change frickeScale q k * ((c • (f : ℍ → ℂ)) ∣[k] ((frickeMat q).map (Rat.castHom ℝ))) τ =
      c * (frickeScale q k * ((f : ℍ → ℂ) ∣[k] ((frickeMat q).map (Rat.castHom ℝ))) τ)
    rw [ModularForm.smul_slash, hσ, ContinuousAlgEquiv.refl_apply, Pi.smul_apply, smul_eq_mul]
    ring

lemma frickeOp_apply (q : ℕ) [NeZero q] (k : ℤ) (f : CuspForm (Gamma0 q) k) (τ : ℍ) :
    (frickeOp q k f) τ =
      frickeScale q k * ((f : ℍ → ℂ) ∣[k] ((frickeMat q).map (Rat.castHom ℝ))) τ :=
  rfl

/-- **Involution Property:** `W_q (W_q f) = f` unconditionally on `CuspForm (Gamma0 q) k`. -/
theorem frickeOp_sq (q : ℕ) [NeZero q] (k : ℤ) (f : CuspForm (Gamma0 q) k) :
    frickeOp q k (frickeOp q k f) = f := by
  have hdetℝ : 0 < ((frickeMat q).map (Rat.castHom ℝ)).val.det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, map_ratCast_det]; exact frickeMat_det_pos q
  have hσ : UpperHalfPlane.σ ((frickeMat q).map (Rat.castHom ℝ)) = ContinuousAlgEquiv.refl ℝ ℂ := by
    unfold UpperHalfPlane.σ; exact ite_eq_left_iff.mpr fun h => absurd hdetℝ h
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hsq : ((frickeMat q).map (Rat.castHom ℝ)) * ((frickeMat q).map (Rat.castHom ℝ)) =
      ((-1 : SL(2, ℤ)) : GL (Fin 2) ℝ) * (Units.mk0 (q : ℝ) hqpos.ne' • (1 : GL (Fin 2) ℝ)) := by
    apply Units.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [frickeMat, Matrix.mul_apply]
  have hneg1 : (-1 : SL(2, ℤ)) ∈ Gamma0 q := by
    rw [Gamma0_mem]; simp
  ext τ
  change frickeScale q k *
      ((frickeScale q k • ((f : ℍ → ℂ) ∣[k] ((frickeMat q).map (Rat.castHom ℝ)))) ∣[k]
        ((frickeMat q).map (Rat.castHom ℝ))) τ = f τ
  have hinv_neg1 : (f : ℍ → ℂ) ∣[k] ((-1 : SL(2, ℤ)) : GL (Fin 2) ℝ) = f :=
    f.slash_action_eq' ((-1 : SL(2, ℤ)) : GL (Fin 2) ℝ) ⟨-1, hneg1, rfl⟩
  rw [ModularForm.smul_slash, hσ, ContinuousAlgEquiv.refl_apply, Pi.smul_apply, smul_eq_mul,
    ← mul_assoc, frickeScale_sq (NeZero.ne q) k, ← SlashAction.slash_mul, hsq,
    SlashAction.slash_mul, hinv_neg1,
    slash_scalar_pos hqpos, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
    ← zpow_add₀ (Complex.ofReal_ne_zero.mpr hqpos.ne')]
  have hexp : (2 - k) + (k - 2) = 0 := by ring
  rw [hexp, zpow_zero, one_mul]

/-- **Unitarity of `W_q`:** `⟨W_q f, W_q g⟩_norm = ⟨f, g⟩_norm`. -/
theorem peterssonInnerNorm_frickeOp (q : ℕ) [NeZero q] (k : ℤ)
    (f g : CuspForm (Gamma0 q) k) :
    peterssonInnerNorm (Gamma0 q) k (frickeOp q k f) (frickeOp q k g) =
      peterssonInnerNorm (Gamma0 q) k f g := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  unfold frickeOp
  simp only [LinearMap.coe_mk, AddHom.coe_mk, peterssonInnerNorm_smul_left,
    peterssonInnerNorm_smul_right]
  rw [peterssonInnerNorm_restrict (conjGL_gamma0_frickeMat q).symm.le,
    peterssonInnerNorm_slash_GLPos (frickeMat q) (frickeMat_det_pos q) f g, frickeMat_det]
  have hconj : conj (frickeScale q k) = frickeScale q k := Complex.conj_ofReal _
  rw [hconj, ← mul_assoc, ← mul_assoc, frickeScale_sq (NeZero.ne q) k]
  have hcast : (((q : ℚ) : ℝ) : ℂ) = ((q : ℝ) : ℂ) := by simp
  rw [hcast, ← zpow_add₀ (Complex.ofReal_ne_zero.mpr hqpos.ne')]
  have hexp : (2 - k) + (k - 2) = 0 := by ring
  rw [hexp, zpow_zero, one_mul]

/-- **Self-Adjointness of `W_q`:** `⟨W_q f, g⟩_norm = ⟨f, W_q g⟩_norm`. -/
theorem frickeOp_isSymmetric (q : ℕ) [NeZero q] (k : ℤ) :
    (frickeOp q k).IsSymmetric := fun f g => by
  change peterssonInnerNorm (Gamma0 q) k (frickeOp q k f) g =
    peterssonInnerNorm (Gamma0 q) k f (frickeOp q k g)
  rw [← peterssonInnerNorm_frickeOp q k (frickeOp q k f) g, frickeOp_sq q k f]

/-- **Exact Imaginary-Axis Fricke Transformation Law (for `LFunctionAFE`):**
For `u > 0`, `f (i u⁻¹ / √q) = I^k * u^k * (W_q f) (i u / √q)`. -/
theorem frickeOp_imag_axis (q : ℕ) [NeZero q] (k : ℤ) (f : CuspForm (Gamma0 q) k)
    {u : ℝ} (hu : 0 < u) :
    f (UpperHalfPlane.ofComplex (Complex.I * ((u⁻¹ / Real.sqrt q : ℝ) : ℂ))) =
      Complex.I ^ k * (u : ℂ) ^ k *
        (frickeOp q k f) (UpperHalfPlane.ofComplex (Complex.I * ((u / Real.sqrt q : ℝ) : ℂ))) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hqpos
  have him1 : 0 < (Complex.I * (u / Real.sqrt q : ℝ)).im := by
    simpa [Complex.mul_im] using div_pos hu hsq_pos
  have him2 : 0 < (Complex.I * (u⁻¹ / Real.sqrt q : ℝ)).im := by
    simpa [Complex.mul_im] using div_pos (inv_pos.mpr hu) hsq_pos
  set τ : ℍ := UpperHalfPlane.ofComplex (Complex.I * (u / Real.sqrt q : ℝ))
  set τ' : ℍ := UpperHalfPlane.ofComplex (Complex.I * (u⁻¹ / Real.sqrt q : ℝ))
  have hτ_coe : (τ : ℂ) = Complex.I * ((u : ℂ) / (Real.sqrt q : ℂ)) := by
    simp only [τ, UpperHalfPlane.ofComplex_apply_of_im_pos him1]; push_cast; rfl
  have hτ'_coe : (τ' : ℂ) = Complex.I * ((u : ℂ)⁻¹ / (Real.sqrt q : ℂ)) := by
    simp only [τ', UpperHalfPlane.ofComplex_apply_of_im_pos him2]; push_cast; rfl
  set g : GL (Fin 2) ℝ := (frickeMat q).map (Rat.castHom ℝ)
  have hg00 : g.val 0 0 = 0 := by simp [g, frickeMat]
  have hg01 : g.val 0 1 = -1 := by simp [g, frickeMat]
  have hg10 : g.val 1 0 = (q : ℝ) := by simp [g, frickeMat]
  have hg11 : g.val 1 1 = 0 := by simp [g, frickeMat]
  have hdet_eq : (g.det : ℝ) = (q : ℝ) := by rw [map_ratCast_det, frickeMat_det]; simp
  have hdet_pos : 0 < (g.det : ℝ) := hdet_eq.symm ▸ hqpos
  have hdet_val : 0 < g.val.det := by simpa [Matrix.GeneralLinearGroup.val_det_apply] using hdet_pos
  have hσ : UpperHalfPlane.σ g = ContinuousAlgEquiv.refl ℝ ℂ := by
    unfold UpperHalfPlane.σ; exact ite_eq_left_iff.mpr fun h => absurd hdet_val h
  have hdenom : UpperHalfPlane.denom g τ = Complex.I * (Real.sqrt q : ℂ) * (u : ℂ) := by
    rw [UpperHalfPlane.denom, hg10, hg11, hτ_coe]
    simp only [Complex.ofReal_natCast, Complex.ofReal_zero, add_zero]
    have hsq_mul : (Real.sqrt q : ℂ) * (Real.sqrt q : ℂ) = (q : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hqpos.le, Complex.ofReal_natCast]
    have hsqC : (Real.sqrt q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq_pos.ne'
    field_simp [hsqC]
    rw [← hsq_mul]; ring
  have hsmul : g • τ = τ' := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_smul_of_det_pos hdet_pos, hdenom, hτ'_coe]
    have hnum : UpperHalfPlane.num g τ = -1 := by
      rw [UpperHalfPlane.num, hg00, hg01]; simp
    rw [hnum]
    have hsqC : (Real.sqrt q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq_pos.ne'
    have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    field_simp [hsqC, huC, Complex.I_ne_zero]
    exact Complex.I_sq.symm
  rw [frickeOp_apply]
  change f τ' = Complex.I ^ k * (u : ℂ) ^ k * (frickeScale q k * ((f : ℍ → ℂ) ∣[k] g) τ)
  rw [ModularForm.slash_apply, hσ, ContinuousAlgEquiv.refl_apply, hsmul, hdet_eq, abs_of_pos hqpos,
    hdenom]
  have hqC : ((q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hqpos.ne'
  have hsqC : (Real.sqrt q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq_pos.ne'
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  -- Cancel `(I * √q * u)^(-k)` with `I^k * u^k * q^(1 - k/2) * q^(k - 1)`!
  have hpow_denom : (Complex.I * (Real.sqrt q : ℂ) * (u : ℂ)) ^ (-k) =
      Complex.I ^ (-k) * (Real.sqrt q : ℂ) ^ (-k) * (u : ℂ) ^ (-k) := by
    rw [mul_zpow, mul_zpow]
  have hq_pow : frickeScale q k * ((q : ℝ) : ℂ) ^ (k - 1) * (Real.sqrt q : ℂ) ^ (-k) = 1 := by
    unfold frickeScale
    rw [← Complex.ofReal_zpow, ← Complex.ofReal_zpow, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp]
    congr 1
    rw [← Real.rpow_intCast (q : ℝ) (k - 1), ← Real.rpow_add hqpos,
      Real.sqrt_eq_rpow, ← Real.rpow_intCast ((q : ℝ) ^ (1 / 2 : ℝ)) (-k),
      ← Real.rpow_mul hqpos.le, ← Real.rpow_add hqpos]
    have hexp : (1 - (k : ℝ) / 2 + ((k - 1 : ℤ) : ℝ)) + (1 / 2 : ℝ) * ((-k : ℤ) : ℝ) = 0 := by
      push_cast; ring
    rw [hexp, Real.rpow_zero]
  rw [hpow_denom]
  calc f τ'
      = (Complex.I ^ k * Complex.I ^ (-k)) * ((u : ℂ) ^ k * (u : ℂ) ^ (-k)) *
          (frickeScale q k * ((q : ℝ) : ℂ) ^ (k - 1) * (Real.sqrt q : ℂ) ^ (-k)) * f τ' := by
          rw [← zpow_add₀ Complex.I_ne_zero, ← zpow_add₀ huC, add_neg_cancel, zpow_zero,
            zpow_zero, hq_pow, one_mul, one_mul, one_mul]
    _ = Complex.I ^ k * (u : ℂ) ^ k *
          (frickeScale q k *
            (f τ' * ((q : ℝ) : ℂ) ^ (k - 1) *
              (Complex.I ^ (-k) * (Real.sqrt q : ℂ) ^ (-k) * (u : ℂ) ^ (-k)))) := by ring

/-- Concrete non-vacuity witness: `frickeOp 1 12` is an involutive self-adjoint isometry on
`S₁₂(Γ₀(1))`, verified directly on `Δ`. -/
example :
    frickeOp 1 12 (frickeOp 1 12 FormalMath.ModularForms.discriminantGamma0) =
        FormalMath.ModularForms.discriminantGamma0 ∧
      (frickeOp 1 12).IsSymmetric :=
  ⟨frickeOp_sq 1 12 _, frickeOp_isSymmetric 1 12⟩

end Foundations.LibGL2
