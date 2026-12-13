/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-GL2` :
Upper-triangular `GL₂⁺(ℚ)` Hecke matrices `heckeMatB` (`[[1, b], [0, p]]`),
`heckeMatInf` (`[[p, 0], [0, 1]]`), explicit weight-`k` slash formulas, and the nebentypus
submodule `nebentypusSubmodule q k χ ≤ CuspForm (Gamma1 q) k` with its canonical linear
equivalence `gamma0EquivNebentypusOne` at `χ = 1`.
-/
import Foundations.LibGL2.PeterssonSlash
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Hecke Matrices in `GL₂⁺(ℚ)` and Nebentypus Submodule `S_k(Γ₁(q), χ)`

* `upperTriGL a b d ha hd`, `heckeMatB p hp b`, `heckeMatInf p hp`.
* `upperTriGL_smul_coe`, `slash_heckeMatB`, `slash_heckeMatInf`.
* `nebentypusSubmodule q k χ`, `nebentypusOneToGamma0`, `gamma0EquivNebentypusOne`.
-/

set_option autoImplicit false

namespace Foundations.LibGL2

open Complex UpperHalfPlane ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open FormalMath.ModularForms
open scoped MatrixGroups ModularForm Real

/-! ## 1. Upper-Triangular Hecke Matrices in `GL₂⁺(ℚ)` -/

/-- The upper-triangular matrix `[[a, b], [0, d]] ∈ GL(2, ℚ)` for nonzero integers `a, d`. -/
noncomputable def upperTriGL (a b d : ℤ) (ha : a ≠ 0) (hd : d ≠ 0) : GL (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(a : ℚ), (b : ℚ); 0, (d : ℚ)] (by
    rw [Matrix.det_fin_two_of]
    simp [ha, hd])

lemma upperTriGL_det (a b d : ℤ) (ha : a ≠ 0) (hd : d ≠ 0) :
    ((upperTriGL a b d ha hd).det : ℚ) = (a : ℚ) * (d : ℚ) := by
  change (!![(a : ℚ), (b : ℚ); 0, (d : ℚ)]).det = (a : ℚ) * (d : ℚ)
  rw [Matrix.det_fin_two_of]
  ring

/-- The Hecke coset matrix `β_b = [[1, b], [0, p]] ∈ GL₂⁺(ℚ)`. -/
noncomputable def heckeMatB (p : ℕ) (hp : p ≠ 0) (b : ℕ) : GL (Fin 2) ℚ :=
  upperTriGL 1 b p one_ne_zero (by exact_mod_cast hp)

/-- The Hecke coset matrix `β_∞ = [[p, 0], [0, 1]] ∈ GL₂⁺(ℚ)`. -/
noncomputable def heckeMatInf (p : ℕ) (hp : p ≠ 0) : GL (Fin 2) ℚ :=
  upperTriGL p 0 1 (by exact_mod_cast hp) one_ne_zero

lemma heckeMatB_det (p : ℕ) (hp : p ≠ 0) (b : ℕ) :
    ((heckeMatB p hp b).det : ℚ) = (p : ℚ) := by
  simpa [heckeMatB] using upperTriGL_det 1 b p one_ne_zero (by exact_mod_cast hp)

lemma heckeMatInf_det (p : ℕ) (hp : p ≠ 0) :
    ((heckeMatInf p hp).det : ℚ) = (p : ℚ) := by
  simpa [heckeMatInf] using upperTriGL_det p 0 1 (by exact_mod_cast hp) one_ne_zero

lemma heckeMatB_det_pos (p : ℕ) (hp : p ≠ 0) (b : ℕ) :
    0 < ((heckeMatB p hp b).det.val : ℝ) := by
  rw [heckeMatB_det]
  exact_mod_cast Nat.pos_of_ne_zero hp

lemma heckeMatInf_det_pos (p : ℕ) (hp : p ≠ 0) :
    0 < ((heckeMatInf p hp).det.val : ℝ) := by
  rw [heckeMatInf_det]
  exact_mod_cast Nat.pos_of_ne_zero hp

/-- Explicit Möbius action of `upperTriGL a b d` on `ℍ` for `a > 0, d > 0`. -/
lemma upperTriGL_smul_coe {a d : ℕ} (ha : a ≠ 0) (hd : d ≠ 0) (b : ℕ) (τ : ℍ) :
    ((((upperTriGL a b d (by exact_mod_cast ha) (by exact_mod_cast hd)).map (Rat.castHom ℝ)) • τ : ℍ) : ℂ) =
      ((a : ℂ) * (τ : ℂ) + (b : ℂ)) / (d : ℂ) := by
  set g := (upperTriGL a b d (by exact_mod_cast ha) (by exact_mod_cast hd)).map (Rat.castHom ℝ)
  have hdet_pos : 0 < (g.det : ℝ) := by
    rw [map_ratCast_det, upperTriGL_det]
    have ha' : (0 : ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha
    have hd' : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
    push_cast
    positivity
  rw [UpperHalfPlane.coe_smul_of_det_pos hdet_pos]
  simp [g, upperTriGL, UpperHalfPlane.num, UpperHalfPlane.denom]

/-- Explicit slash formula for `heckeMatB p hp b`: `(f ∣[k] β_b) τ = p⁻¹ * f ((τ + b) / p)`. -/
lemma slash_heckeMatB (p : ℕ) (hp : p ≠ 0) (b : ℕ) (k : ℤ) (f : ℍ → ℂ) (τ : ℍ) :
    (f ∣[k] ((heckeMatB p hp b).map (Rat.castHom ℝ))) τ =
      (p : ℂ)⁻¹ * f (((heckeMatB p hp b).map (Rat.castHom ℝ)) • τ) := by
  set g := (heckeMatB p hp b).map (Rat.castHom ℝ)
  have hdet_eq : (g.det : ℝ) = (p : ℝ) := by
    rw [map_ratCast_det, heckeMatB_det]; simp
  have hdet_pos : 0 < (g.det : ℝ) := by
    rw [hdet_eq]; exact_mod_cast Nat.pos_of_ne_zero hp
  have hdet_val : 0 < g.val.det := by simpa [Matrix.GeneralLinearGroup.val_det_apply] using hdet_pos
  have hσ : UpperHalfPlane.σ g = ContinuousAlgEquiv.refl ℝ ℂ := by
    unfold UpperHalfPlane.σ; exact ite_eq_left_iff.mpr fun h => absurd hdet_val h
  have hdenom : UpperHalfPlane.denom g τ = (p : ℂ) := by
    simp [g, heckeMatB, upperTriGL, UpperHalfPlane.denom]
  rw [ModularForm.slash_apply, hσ, ContinuousAlgEquiv.refl_apply, hdet_eq,
    abs_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hp), hdenom]
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  push_cast
  rw [mul_assoc, ← zpow_add₀ hpC]
  have hexp : k - 1 + -k = (-1 : ℤ) := by ring
  rw [hexp, zpow_neg_one, mul_comm]

/-- Explicit slash formula for `heckeMatInf p hp`: `(f ∣[k] β_∞) τ = p^(k - 1) * f (p * τ)`. -/
lemma slash_heckeMatInf (p : ℕ) (hp : p ≠ 0) (k : ℤ) (f : ℍ → ℂ) (τ : ℍ) :
    (f ∣[k] ((heckeMatInf p hp).map (Rat.castHom ℝ))) τ =
      (p : ℂ) ^ (k - 1) * f (((heckeMatInf p hp).map (Rat.castHom ℝ)) • τ) := by
  set g := (heckeMatInf p hp).map (Rat.castHom ℝ)
  have hdet_eq : (g.det : ℝ) = (p : ℝ) := by
    rw [map_ratCast_det, heckeMatInf_det]; simp
  have hdet_pos : 0 < (g.det : ℝ) := by
    rw [hdet_eq]; exact_mod_cast Nat.pos_of_ne_zero hp
  have hdet_val : 0 < g.val.det := by simpa [Matrix.GeneralLinearGroup.val_det_apply] using hdet_pos
  have hσ : UpperHalfPlane.σ g = ContinuousAlgEquiv.refl ℝ ℂ := by
    unfold UpperHalfPlane.σ; exact ite_eq_left_iff.mpr fun h => absurd hdet_val h
  have hdenom : UpperHalfPlane.denom g τ = 1 := by
    simp [g, heckeMatInf, upperTriGL, UpperHalfPlane.denom]
  rw [ModularForm.slash_apply, hσ, ContinuousAlgEquiv.refl_apply, hdet_eq,
    abs_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hp), hdenom, one_zpow, mul_one, mul_comm]
  push_cast
  rfl

/-! ## 2. Nebentypus Submodule `S_k(Γ₁(q), χ)` -/

/-- The `ℂ`-submodule `S_k(Γ₁(q), χ) ≤ CuspForm (Gamma1 q) k` of cusp forms with nebentypus `χ`. -/
def nebentypusSubmodule (q : ℕ) (k : ℤ) (χ : DirichletCharacter ℂ q) :
    Submodule ℂ (CuspForm (Gamma1 q) k) where
  carrier := { f | HasNebentypus χ f }
  zero_mem' := RamanujanPeterssonNebentypus.hasNebentypus_zero χ
  add_mem' {f g} hf hg σ hσ := by
    ext τ
    have hfτ := congrFun (hf σ hσ) τ
    have hgτ := congrFun (hg σ hσ) τ
    simp only [FunLike.coe_add, SlashAction.add_slash, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hfτ hgτ ⊢
    rw [hfτ, hgτ, mul_add]
  smul_mem' c {f} hf σ hσ := by
    ext τ
    have hfτ := congrFun (hf σ hσ) τ
    simp only [FunLike.coe_smul, ModularForm.SL_smul_slash, Pi.smul_apply, smul_eq_mul] at hfτ ⊢
    rw [hfτ]
    ring

/-- Any `f ∈ S_k(Γ₁(q), 1)` descends to `CuspForm (Gamma0 q) k`. -/
def nebentypusOneToGamma0 {q : ℕ} [NeZero q] {k : ℤ} (f : nebentypusSubmodule q k 1) :
    CuspForm (Gamma0 q) k where
  toFun := f.1
  slash_action_eq' g hg := by
    rcases hg with ⟨σ, hσ, rfl⟩
    have hneb := f.2 σ hσ
    have hunit : IsUnit ((σ 1 1 : ℤ) : ZMod q) := by
      have hdet := σ.2
      rw [Matrix.det_fin_two] at hdet
      have h10 : ((σ 1 0 : ℤ) : ZMod q) = 0 := Gamma0_mem.mp hσ
      have hmul : ((σ 0 0 : ℤ) : ZMod q) * ((σ 1 1 : ℤ) : ZMod q) = 1 := by
        have hcast := congrArg (Int.cast (R := ZMod q)) hdet
        simp only [Int.cast_sub, Int.cast_mul, Int.cast_one, h10, mul_zero, sub_zero] at hcast
        exact hcast
      exact isUnit_iff_exists_inv.mpr ⟨((σ 0 0 : ℤ) : ZMod q), by rw [mul_comm]; exact hmul⟩
    rw [MulChar.one_apply hunit, one_smul] at hneb
    exact hneb
  holo' := f.1.holo'
  zero_at_cusps' {c} hc γ hγ := by
    have hcusp1 : IsCusp c (Gamma1 q : Subgroup (GL (Fin 2) ℝ)) := by
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc ⊢
      exact hc
    exact f.1.zero_at_cusps' hcusp1 γ hγ

/-- Linear equivalence `CuspForm (Gamma0 q) k ≃ₗ[ℂ] nebentypusSubmodule q k 1`. -/
def gamma0EquivNebentypusOne (q : ℕ) [NeZero q] (k : ℤ) :
    CuspForm (Gamma0 q) k ≃ₗ[ℂ] nebentypusSubmodule q k 1 where
  toFun f := ⟨RamanujanPeterssonNebentypus.ofGamma0 f,
    RamanujanPeterssonNebentypus.hasNebentypus_one_ofGamma0 f⟩
  invFun := nebentypusOneToGamma0
  left_inv _ := by ext τ; rfl
  right_inv _ := by ext τ; rfl
  map_add' _ _ := by ext τ; rfl
  map_smul' _ _ := by ext τ; rfl

/-- Concrete non-vacuity witness: `Δ ∈ S₁₂(Γ₀(1))` round-trips through `gamma0EquivNebentypusOne`. -/
example :
    (gamma0EquivNebentypusOne 1 12).symm
        (gamma0EquivNebentypusOne 1 12 FormalMath.ModularForms.discriminantGamma0) =
      FormalMath.ModularForms.discriminantGamma0 :=
  (gamma0EquivNebentypusOne 1 12).symm_apply_apply _

end Foundations.LibGL2
