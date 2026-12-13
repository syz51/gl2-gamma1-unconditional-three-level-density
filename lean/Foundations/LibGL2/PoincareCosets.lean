/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-GL2` :
Normalized bottom-row coset parameterization `PoincareBottomRow q` for `Γ̄_∞ \ Γ̄₀(q)`, canonical
`SL(2, ℤ)` lifts `poincareRep`, right-action bijection `bottomRowMulEquiv`, and `SL(2, ℤ)`
denominator / bottom-row summability helpers.
-/
import Foundations.LibGL2.HeckeMatrices
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.UniformConvergence

set_option autoImplicit false

namespace Foundations.LibGL2

open Complex UpperHalfPlane ModularForm ModularGroup CongruenceSubgroup Matrix.SpecialLinearGroup
open EisensteinSeries
open scoped MatrixGroups ModularForm Real BigOperators

/-! ## 1. Normalized Bottom-Row Coset Representatives for `Γ̄_∞ \ Γ̄₀(q)` -/

/-- Normalized bottom rows `(c, d) ∈ ℤ × ℤ` with `q ∣ c`, `IsCoprime c d`, and canonical sign
`c > 0 ∨ (c = 0 ∧ d = 1)`, parameterizing `Γ̄_∞ \ Γ̄₀(q)`. -/
abbrev PoincareBottomRow (q : ℕ) : Type :=
  { r : ℤ × ℤ // (q : ℤ) ∣ r.1 ∧ IsCoprime r.1 r.2 ∧ (0 < r.1 ∨ (r.1 = 0 ∧ r.2 = 1)) }

/-- The trivial bottom row `(0, 1) ∈ PoincareBottomRow q`. -/
def poincareBottomRowOne (q : ℕ) : PoincareBottomRow q :=
  ⟨(0, 1), dvd_zero _, isCoprime_one_right, Or.inr ⟨rfl, rfl⟩⟩

/-- Canonical `SL(2, ℤ)` lift of a normalized bottom row `r = (c, d) ∈ PoincareBottomRow q`,
chosen to equal `1` at `(0, 1)`. -/
noncomputable def poincareRep {q : ℕ} (r : PoincareBottomRow q) : SL(2, ℤ) :=
  if _ : r.1.1 = 0 then 1
  else
    let a : ℤ := Classical.choose r.2.2.1.symm
    let b : ℤ := -(Classical.choose (Classical.choose_spec r.2.2.1.symm))
    ⟨!![a, b; r.1.1, r.1.2], by
      have hspec : a * r.1.2 + (-b) * r.1.1 = 1 := by
        simpa [a, b, neg_neg] using Classical.choose_spec (Classical.choose_spec r.2.2.1.symm)
      rw [Matrix.det_fin_two_of]
      linarith⟩

lemma poincareRep_one (q : ℕ) : poincareRep (poincareBottomRowOne q) = 1 := by
  simp [poincareRep, poincareBottomRowOne]

lemma poincareRep_10 {q : ℕ} (r : PoincareBottomRow q) : (poincareRep r) 1 0 = r.1.1 := by
  unfold poincareRep
  by_cases h0 : r.1.1 = 0
  · simp [h0]
  · simp [h0]

lemma poincareRep_11 {q : ℕ} (r : PoincareBottomRow q) : (poincareRep r) 1 1 = r.1.2 := by
  unfold poincareRep
  by_cases h0 : r.1.1 = 0
  · rcases r.2.2.2 with hpos | ⟨_, hd⟩
    · omega
    · simp [h0, hd]
  · simp [h0]

lemma poincareRep_mem_gamma0 {q : ℕ} (r : PoincareBottomRow q) : poincareRep r ∈ Gamma0 q := by
  rw [Gamma0_mem, poincareRep_10, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact r.2.1

/-- Canonical normalized bottom row of any matrix `γ ∈ Γ₀(q)`. -/
def bottomRowOf {q : ℕ} (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 q) : PoincareBottomRow q :=
  have hdvd : (q : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)
  have hcop : IsCoprime (γ 1 0) (γ 1 1) := by
    refine ⟨-(γ 0 1), γ 0 0, ?_⟩
    have hdet := γ.2
    rw [Matrix.det_fin_two] at hdet
    linarith
  if h : 0 < γ 1 0 ∨ (γ 1 0 = 0 ∧ 0 < γ 1 1) then
    ⟨(γ 1 0, γ 1 1), hdvd, hcop, by
      rcases h with hpos | ⟨hc0, hdpos⟩
      · exact Or.inl hpos
      · right; refine ⟨hc0, ?_⟩
        rw [hc0] at hcop
        rcases Int.isUnit_iff.mp (isCoprime_zero_left.mp hcop) with hd1 | hdm1
        · exact hd1
        · omega⟩
  else
    ⟨(-(γ 1 0), -(γ 1 1)), dvd_neg.mpr hdvd, hcop.neg_left.neg_right, by
      push Not at h
      rcases lt_or_eq_of_le h.1 with hneg | hc0
      · exact Or.inl (by omega)
      · right; refine ⟨by omega, ?_⟩
        rw [hc0] at hcop
        rcases Int.isUnit_iff.mp (isCoprime_zero_left.mp hcop) with hd1 | hdm1
        · exfalso; have := h.2 hc0; omega
        · omega⟩

lemma bottomRowOf_poincareRep {q : ℕ} (r : PoincareBottomRow q) :
    bottomRowOf (poincareRep r) (poincareRep_mem_gamma0 r) = r := by
  apply Subtype.ext
  unfold bottomRowOf
  have hpos : 0 < r.1.1 ∨ (r.1.1 = 0 ∧ 0 < r.1.2) := by
    rcases r.2.2.2 with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by omega⟩
  simp only [poincareRep_10, poincareRep_11, hpos, ↓reduceDIte]

/-- Two `SL(2, ℤ)` matrices with identical bottom row differ by left multiplication by `T^n`. -/
lemma sl2z_eq_T_zpow_mul_of_bottomRow {γ₁ γ₂ : SL(2, ℤ)}
    (hc : γ₁ 1 0 = γ₂ 1 0) (hd : γ₁ 1 1 = γ₂ 1 1) :
    ∃ n : ℤ, γ₁ = ModularGroup.T ^ n * γ₂ := by
  let u : SL(2, ℤ) := γ₁ * γ₂⁻¹
  have hu10 : u 1 0 = 0 := by
    change (γ₁.1 * γ₂⁻¹.1) 1 0 = 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.SL2_inv_expl,
      Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hc, hd]; ring
  have hu11 : u 1 1 = 1 := by
    change (γ₁.1 * γ₂⁻¹.1) 1 1 = 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.SL2_inv_expl,
      Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hdet := γ₂.2
    rw [Matrix.det_fin_two] at hdet
    rw [hc, hd]; linarith
  have hu00 : u 0 0 = 1 := by
    have hdet := u.2
    rw [Matrix.det_fin_two, hu10, hu11] at hdet
    linarith
  let n : ℤ := u 0 1
  refine ⟨n, ?_⟩
  have hu_eq : u = ModularGroup.T ^ n := by
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow, hu00, hu10, hu11, n]
  calc γ₁ = u * γ₂ := by simp [u]
    _ = ModularGroup.T ^ n * γ₂ := by rw [hu_eq]

/-- Every `γ ∈ Γ₀(q)` factors as `(±1) * T^n * poincareRep (bottomRowOf γ hγ)`. -/
lemma eq_sign_T_zpow_mul_poincareRep {q : ℕ} (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 q) :
    ∃ (s : Bool) (n : ℤ),
      γ = (if s then (1 : SL(2, ℤ)) else (-1 : SL(2, ℤ))) *
        ModularGroup.T ^ n * poincareRep (bottomRowOf γ hγ) := by
  by_cases h : 0 < γ 1 0 ∨ (γ 1 0 = 0 ∧ 0 < γ 1 1)
  · have hc : γ 1 0 = (poincareRep (bottomRowOf γ hγ)) 1 0 := by
      rw [poincareRep_10]; simp [bottomRowOf, h]
    have hd : γ 1 1 = (poincareRep (bottomRowOf γ hγ)) 1 1 := by
      rw [poincareRep_11]; simp [bottomRowOf, h]
    obtain ⟨n, hn⟩ := sl2z_eq_T_zpow_mul_of_bottomRow hc hd
    exact ⟨true, n, by simpa using hn⟩
  · have hc : ((-1 : SL(2, ℤ)) * γ) 1 0 = (poincareRep (bottomRowOf γ hγ)) 1 0 := by
      rw [poincareRep_10]; simp [bottomRowOf, h]
    have hd : ((-1 : SL(2, ℤ)) * γ) 1 1 = (poincareRep (bottomRowOf γ hγ)) 1 1 := by
      rw [poincareRep_11]; simp [bottomRowOf, h]
    obtain ⟨n, hn⟩ := sl2z_eq_T_zpow_mul_of_bottomRow hc hd
    refine ⟨false, n, ?_⟩
    have hmul := congrArg ((-1 : SL(2, ℤ)) * ·) hn
    simpa [mul_assoc] using hmul

lemma bottomRowOf_T_zpow_mul {q : ℕ} (n : ℤ) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 q)
    (hT : ModularGroup.T ^ n * γ ∈ Gamma0 q) :
    bottomRowOf (ModularGroup.T ^ n * γ) hT = bottomRowOf γ hγ := by
  have hc : (ModularGroup.T ^ n * γ) 1 0 = γ 1 0 := by
    change ((ModularGroup.T ^ n).1 * γ.1) 1 0 = γ 1 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T_zpow]
  have hd : (ModularGroup.T ^ n * γ) 1 1 = γ 1 1 := by
    change ((ModularGroup.T ^ n).1 * γ.1) 1 1 = γ 1 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T_zpow]
  apply Subtype.ext
  simp [bottomRowOf, hc, hd]

lemma bottomRowOf_neg_one_mul {q : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 q)
    (hneg : (-1 : SL(2, ℤ)) * γ ∈ Gamma0 q) :
    bottomRowOf ((-1 : SL(2, ℤ)) * γ) hneg = bottomRowOf γ hγ := by
  have hc : ((-1 : SL(2, ℤ)) * γ) 1 0 = -(γ 1 0) := by simp
  have hd : ((-1 : SL(2, ℤ)) * γ) 1 1 = -(γ 1 1) := by simp
  have hnot : (0 < γ 1 0 ∨ (γ 1 0 = 0 ∧ 0 < γ 1 1)) ↔
      ¬ (0 < -(γ 1 0) ∨ (-(γ 1 0) = 0 ∧ 0 < -(γ 1 1))) := by
    have hne : γ 1 0 ≠ 0 ∨ γ 1 1 ≠ 0 := by
      by_contra h0; push Not at h0
      have hdet := γ.2; rw [Matrix.det_fin_two, h0.1, h0.2] at hdet; norm_num at hdet
    omega
  apply Subtype.ext
  unfold bottomRowOf
  simp only [hc, hd]
  by_cases h1 : 0 < γ 1 0 ∨ (γ 1 0 = 0 ∧ 0 < γ 1 1)
  · have h2 : ¬ (0 < -(γ 1 0) ∨ (-(γ 1 0) = 0 ∧ 0 < -(γ 1 1))) := hnot.mp h1
    simp only [h1, h2, ↓reduceDIte, neg_neg]
  · have h2 : 0 < -(γ 1 0) ∨ (-(γ 1 0) = 0 ∧ 0 < -(γ 1 1)) := by
      by_contra hc'; exact h1 (hnot.mpr hc')
    simp only [h1, h2, ↓reduceDIte]

private lemma bottomRowMul_cancel {q : ℕ} (σ : SL(2, ℤ)) (hσ : σ ∈ Gamma0 q)
    (r : PoincareBottomRow q) :
    bottomRowOf (poincareRep (bottomRowOf (poincareRep r * σ)
      (mul_mem (poincareRep_mem_gamma0 r) hσ)) * σ⁻¹)
      (mul_mem (poincareRep_mem_gamma0 _) (inv_mem hσ)) = r := by
  set r' := bottomRowOf (poincareRep r * σ) (mul_mem (poincareRep_mem_gamma0 r) hσ)
  obtain ⟨s, n, heq⟩ := eq_sign_T_zpow_mul_poincareRep (poincareRep r * σ)
    (mul_mem (poincareRep_mem_gamma0 r) hσ)
  let eps : SL(2, ℤ) := if s then 1 else -1
  have h1 : poincareRep r' * σ⁻¹ = ModularGroup.T ^ (-n) * (eps * poincareRep r) := by
    have hTinv : ModularGroup.T ^ (-n) * ModularGroup.T ^ n = 1 := by
      rw [← zpow_add, neg_add_cancel, zpow_zero]
    have heps_inv : eps * eps = 1 := by cases s <;> simp [eps]
    have hL := congrArg (fun g => ModularGroup.T ^ (-n) * eps * g * σ⁻¹) heq
    have hA : ModularGroup.T ^ (-n) * eps * (poincareRep r * σ) * σ⁻¹ =
        ModularGroup.T ^ (-n) * (eps * poincareRep r) := by group
    have hB : ModularGroup.T ^ (-n) * eps * (eps * ModularGroup.T ^ n * poincareRep r') * σ⁻¹ =
        poincareRep r' * σ⁻¹ := by
      calc ModularGroup.T ^ (-n) * eps * (eps * ModularGroup.T ^ n * poincareRep r') * σ⁻¹
          = (ModularGroup.T ^ (-n) * (eps * eps) * ModularGroup.T ^ n) * poincareRep r' * σ⁻¹ := by group
        _ = (ModularGroup.T ^ (-n) * ModularGroup.T ^ n) * poincareRep r' * σ⁻¹ := by
            rw [heps_inv, mul_one]
        _ = poincareRep r' * σ⁻¹ := by rw [hTinv, one_mul]
    rw [hA, hB] at hL
    exact hL.symm
  have hmem_s : eps * poincareRep r ∈ Gamma0 q := by
    cases s
    · exact mul_mem (by rw [Gamma0_mem]; simp [eps]) (poincareRep_mem_gamma0 r)
    · simpa [eps] using poincareRep_mem_gamma0 r
  have hmem_all : ModularGroup.T ^ (-n) * (eps * poincareRep r) ∈ Gamma0 q := by
    rw [← h1]; exact mul_mem (poincareRep_mem_gamma0 r') (inv_mem hσ)
  calc bottomRowOf (poincareRep r' * σ⁻¹) (mul_mem (poincareRep_mem_gamma0 r') (inv_mem hσ))
      = bottomRowOf (ModularGroup.T ^ (-n) * (eps * poincareRep r)) hmem_all := by
          simp only [h1]
    _ = bottomRowOf (eps * poincareRep r) hmem_s := bottomRowOf_T_zpow_mul (-n) hmem_s hmem_all
    _ = bottomRowOf (poincareRep r) (poincareRep_mem_gamma0 r) := by
          cases s
          · exact bottomRowOf_neg_one_mul (poincareRep_mem_gamma0 r) hmem_s
          · simp [eps]
    _ = r := bottomRowOf_poincareRep r

/-- Right multiplication by `σ ∈ Γ₀(q)` permutes `PoincareBottomRow q`. -/
noncomputable def bottomRowMulEquiv {q : ℕ} (σ : SL(2, ℤ)) (hσ : σ ∈ Gamma0 q) :
    PoincareBottomRow q ≃ PoincareBottomRow q where
  toFun r := bottomRowOf (poincareRep r * σ) (mul_mem (poincareRep_mem_gamma0 r) hσ)
  invFun r := bottomRowOf (poincareRep r * σ⁻¹) (mul_mem (poincareRep_mem_gamma0 r) (inv_mem hσ))
  left_inv r := bottomRowMul_cancel σ hσ r
  right_inv r := by simpa using bottomRowMul_cancel σ⁻¹ (inv_mem hσ) r

/-! ## 2. `SL(2, ℤ)` Denominator & Bottom-Row Summability Helpers -/

/-- Explicit entry formula for `UpperHalfPlane.denom (γ : SL(2, ℤ)) z`. -/
lemma denom_sl2z_apply (γ : SL(2, ℤ)) (z : ℍ) :
    UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z = (γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ) := by
  simp [UpperHalfPlane.denom]

/-- Cocycle identity for `UpperHalfPlane.denom` directly on `SL(2, ℤ)`. -/
lemma denom_sl2z_mul (γ σ : SL(2, ℤ)) (z : ℍ) :
    UpperHalfPlane.denom ((γ * σ : SL(2, ℤ)) : GL (Fin 2) ℝ) z =
      UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) ((σ • z : ℍ) : ℂ) *
        UpperHalfPlane.denom (σ : GL (Fin 2) ℝ) z := by
  have hne : ((σ 1 0 : ℂ) * (z : ℂ) + (σ 1 1 : ℂ)) ≠ 0 := by
    simpa [denom_sl2z_apply] using UpperHalfPlane.denom_ne_zero (σ : GL (Fin 2) ℝ) z
  have hsmul : ((σ • z : ℍ) : ℂ) =
      ((σ 0 0 : ℂ) * (z : ℂ) + (σ 0 1 : ℂ)) / ((σ 1 0 : ℂ) * (z : ℂ) + (σ 1 1 : ℂ)) := by
    have hdet : 0 < ((σ : GL (Fin 2) ℝ).det : ℝ) := by simp
    simpa [UpperHalfPlane.num, UpperHalfPlane.denom] using
      UpperHalfPlane.coe_smul_of_det_pos hdet z
  have h10 : ((γ * σ) 1 0 : ℤ) = γ 1 0 * σ 0 0 + γ 1 1 * σ 1 0 := by
    change (γ.1 * σ.1) 1 0 = _; simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : ((γ * σ) 1 1 : ℤ) = γ 1 0 * σ 0 1 + γ 1 1 * σ 1 1 := by
    change (γ.1 * σ.1) 1 1 = _; simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [denom_sl2z_apply, denom_sl2z_apply, denom_sl2z_apply, hsmul, h10, h11]
  push_cast
  field_simp [hne]
  ring

/-- Injectivity of `r ↦ ![((poincareRep r) * α) 1 0, ((poincareRep r) * α) 1 1]` into `Fin 2 → ℤ`. -/
lemma bottomRowVec_mul_injective {q : ℕ} (α : SL(2, ℤ)) :
    Function.Injective (fun r : PoincareBottomRow q =>
      (![(poincareRep r * α) 1 0, (poincareRep r * α) 1 1] : Fin 2 → ℤ)) := by
  intro r₁ r₂ heq
  have h10 : (poincareRep r₁ * α) 1 0 = (poincareRep r₂ * α) 1 0 := congrFun heq 0
  have h11 : (poincareRep r₁ * α) 1 1 = (poincareRep r₂ * α) 1 1 := congrFun heq 1
  obtain ⟨n, hn⟩ := sl2z_eq_T_zpow_mul_of_bottomRow h10 h11
  have hrep : poincareRep r₁ = ModularGroup.T ^ n * poincareRep r₂ := by
    have := congrArg (· * α⁻¹) hn; simpa [mul_assoc] using this
  have h1 : (poincareRep r₁) 1 0 = (poincareRep r₂) 1 0 := by
    rw [hrep]
    change ((ModularGroup.T ^ n).1 * (poincareRep r₂).1) 1 0 = (poincareRep r₂) 1 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T_zpow]
  have h2 : (poincareRep r₁) 1 1 = (poincareRep r₂) 1 1 := by
    rw [hrep]
    change ((ModularGroup.T ^ n).1 * (poincareRep r₂).1) 1 1 = (poincareRep r₂) 1 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T_zpow]
  rw [poincareRep_10, poincareRep_10] at h1
  rw [poincareRep_11, poincareRep_11] at h2
  exact Subtype.ext (Prod.ext h1 h2)

lemma bottomRowVec_mul_ne_zero {q : ℕ} (α : SL(2, ℤ)) (r : PoincareBottomRow q) :
    (![(poincareRep r * α) 1 0, (poincareRep r * α) 1 1] : Fin 2 → ℤ) ≠ 0 := by
  intro h0
  have hc : (poincareRep r * α) 1 0 = 0 := congrFun h0 0
  have hd : (poincareRep r * α) 1 1 = 0 := congrFun h0 1
  have hdet := (poincareRep r * α).2
  rw [Matrix.det_fin_two, hc, hd] at hdet
  norm_num at hdet

/-- Summability of `‖v_r‖^(-s)` for any real `s > 2` and any `α : SL(2, ℤ)`. -/
lemma summable_bottomRowVec_rpow {q : ℕ} (α : SL(2, ℤ)) {s : ℝ} (hs : 2 < s) :
    Summable fun r : PoincareBottomRow q =>
      (‖(![(poincareRep r * α) 1 0, (poincareRep r * α) 1 1] : Fin 2 → ℤ)‖ ^ s)⁻¹ :=
  ((summable_one_div_norm_rpow hs).comp_injective (bottomRowVec_mul_injective α)).congr fun _ => by
    dsimp only [Function.comp_apply]
    rw [Real.rpow_neg (norm_nonneg _)]

/-! ## 3. Concrete Non-Vacuity Witness (`non-vacuity witness check`) -/

/-- Witness: `(0, 1)` lifts to `1 ∈ Γ₀(1)` and is fixed by `bottomRowMulEquiv 1`. -/
example :
    poincareRep (poincareBottomRowOne 1) = 1 ∧
      bottomRowMulEquiv (q := 1) 1 (one_mem _) (poincareBottomRowOne 1) = poincareBottomRowOne 1 := by
  refine ⟨poincareRep_one 1, ?_⟩
  simp [bottomRowMulEquiv, bottomRowOf_poincareRep]

end Foundations.LibGL2
