/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-GL2` :
Finite-dimensionality of `ModularForm Γ k` and `CuspForm Γ k` over `ℂ` for every finite-index
subgroup `Γ ≤ SL(2, ℤ)` and every weight `k : ℤ`, proved via `ModularForm.norm 𝒮ℒ` and
Mathlib's level-1 Sturm bound `sturm_bound_levelOne_nat`.
-/
import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.OrderAtInfty

/-!
# Finite-Dimensionality of Modular and Cusp Forms of Finite-Index Level

For every finite-index subgroup `Γ ≤ SL(2, ℤ)` and every weight `k : ℤ`, the `ℂ`-vector spaces
`ModularForm Γ k` and `CuspForm Γ k` are finite-dimensional. The proof reduces to Mathlib's
level-1 Sturm bound `ModularForm.sturm_bound_levelOne_nat` via the norm map `ModularForm.norm 𝒮ℒ`,
showing that the map taking a modular form to its first `N` `q`-expansion coefficients is injective
for `N > (k * [SL(2, ℤ) : Γ] / 12) * h(Γ)`.
-/

set_option autoImplicit false

namespace Foundations.LibGL2

open UpperHalfPlane ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup Filter
open scoped MatrixGroups ModularForm Real

private lemma orderAtInfty_ge_of_qExpansion_coeffs_zero
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    (f : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) k)
    {N : ℕ}
    (hcoeff : ∀ n < N,
      (qExpansion (Γ : Subgroup (GL (Fin 2) ℝ)).strictWidthInfty f).coeff n = 0) :
    (((N : ℝ) / (Γ : Subgroup (GL (Fin 2) ℝ)).strictWidthInfty : ℝ) : EReal) ≤
      UpperHalfPlane.orderAtInfty (f : ℍ → ℂ) := by
  let 𝒢 : Subgroup (GL (Fin 2) ℝ) := (Γ : Subgroup (GL (Fin 2) ℝ))
  have hh : 0 < 𝒢.strictWidthInfty := 𝒢.strictWidthInfty_pos
  have hper : Function.Periodic ((f : ℍ → ℂ) ∘ ofComplex) 𝒢.strictWidthInfty :=
    SlashInvariantFormClass.periodic_comp_ofComplex f 𝒢.strictWidthInfty_mem_strictPeriods
  have hord_eq := UpperHalfPlane.orderAtInfty_eq_qExpansion_order hh hper f.holo'
    (ModularFormClass.bdd_at_infty f)
  rw [hord_eq]
  have hpow : (N : ENat) ≤ (qExpansion 𝒢.strictWidthInfty f).order := by
    rw [PowerSeries.le_order_iff]
    intro i hi
    exact hcoeff i (by exact_mod_cast hi)
  cases h : (qExpansion 𝒢.strictWidthInfty f).order with
  | top =>
    have hinv_pos : (0 : EReal) < (𝒢.strictWidthInfty : EReal)⁻¹ := by
      rw [← EReal.coe_inv]
      exact EReal.coe_pos.mpr (inv_pos.mpr hh)
    change _ ≤ (⊤ : EReal) / (𝒢.strictWidthInfty : EReal)
    rw [show (⊤ : EReal) / (𝒢.strictWidthInfty : EReal) = (⊤ : EReal) * (𝒢.strictWidthInfty : EReal)⁻¹ from rfl,
      EReal.top_mul_of_pos hinv_pos]
    exact le_top
  | coe m =>
    have hNm : N ≤ m := by
      rw [h] at hpow
      exact_mod_cast hpow
    have hreal : (N : ℝ) / 𝒢.strictWidthInfty ≤ (m : ℝ) / 𝒢.strictWidthInfty :=
      div_le_div_of_nonneg_right (by exact_mod_cast hNm) hh.le
    change (((N : ℝ) / 𝒢.strictWidthInfty : ℝ) : EReal) ≤
      ((m : EReal) / (𝒢.strictWidthInfty : EReal))
    have hm_cast : ((m : EReal) / (𝒢.strictWidthInfty : EReal)) =
        (((m : ℝ) / 𝒢.strictWidthInfty : ℝ) : EReal) := by
      rw [EReal.coe_div]
      rfl
    rw [hm_cast]
    exact EReal.coe_le_coe_iff.mpr hreal

private lemma eq_zero_of_large_qExpansion_vanishing
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℕ}
    (f : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) (k : ℤ))
    {N : ℕ}
    (hN : (((k * Nat.card (𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ)) / 12 : ℕ) : ℝ) <
      (N : ℝ) / (Γ : Subgroup (GL (Fin 2) ℝ)).strictWidthInfty)
    (hcoeff : ∀ n < N,
      (qExpansion (Γ : Subgroup (GL (Fin 2) ℝ)).strictWidthInfty f).coeff n = 0) :
    f = 0 := by
  classical
  let 𝒢 : Subgroup (GL (Fin 2) ℝ) := (Γ : Subgroup (GL (Fin 2) ℝ))
  let Q := 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ
  let _ : Fintype Q := Fintype.ofFinite Q
  set d := Nat.card Q
  set B : ℕ := (k * d) / 12
  have hord_f : (((N : ℝ) / 𝒢.strictWidthInfty : ℝ) : EReal) ≤ orderAtInfty (f : ℍ → ℂ) :=
    orderAtInfty_ge_of_qExpansion_coeffs_zero f hcoeff
  have hB_lt_f : (B : EReal) < orderAtInfty (f : ℍ → ℂ) :=
    lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hN) hord_f
  obtain ⟨s, hsB, hfs⟩ := UpperHalfPlane.lt_orderAtInfty_iff.mp hB_lt_f
  have hprod_O : ((ModularForm.norm 𝒮ℒ f : ℍ → ℂ)) =O[atImInfty]
      fun τ ↦ Real.exp (-(2 * π * τ.im * s)) := by
    have hq_bdd : ∀ q : Q, (SlashInvariantForm.quotientFunc f q) =O[atImInfty]
        (fun _ : ℍ ↦ (1 : ℝ)) := by
      intro q
      induction q using Quotient.inductionOn with
      | h r =>
        rcases r.2 with ⟨g, hg⟩
        have hstep : SlashInvariantForm.quotientFunc f ⟦r⟧ = (f : ℍ → ℂ) ∣[(k : ℤ)] g⁻¹ := by
          rw [SlashInvariantForm.quotientFunc_mk, ← hg, ← map_inv (mapGL ℝ) g]
          rfl
        rw [hstep]
        exact ModularFormClass.bdd_at_infty_slash f g⁻¹
    have h1_mem : (⟦1⟧ : Q) ∈ (Finset.univ : Finset Q) := Finset.mem_univ _
    have hprod_split : (ModularForm.norm 𝒮ℒ f : ℍ → ℂ) =
        (fun τ ↦ (f : ℍ → ℂ) τ * ∏ q ∈ Finset.univ.erase (⟦1⟧ : Q),
          SlashInvariantForm.quotientFunc f q τ) := by
      ext τ
      rw [ModularForm.coe_norm, Finset.prod_apply]
      have heq : (∏ q : Q, SlashInvariantForm.quotientFunc f q τ) =
          SlashInvariantForm.quotientFunc f ⟦1⟧ τ *
            ∏ q ∈ Finset.univ.erase (⟦1⟧ : Q), SlashInvariantForm.quotientFunc f q τ :=
        (Finset.mul_prod_erase Finset.univ (fun q => SlashInvariantForm.quotientFunc f q τ) h1_mem).symm
      convert heq using 2
      simp [SlashInvariantForm.quotientFunc_mk]
    rw [hprod_split]
    have hrest : (fun τ ↦ ∏ q ∈ Finset.univ.erase (⟦1⟧ : Q),
        SlashInvariantForm.quotientFunc f q τ) =O[atImInfty] (fun _ : ℍ ↦ (1 : ℝ)) := by
      simpa using Asymptotics.IsBigO.finsetProd (s := Finset.univ.erase (⟦1⟧ : Q))
        (fun q _ ↦ hq_bdd q)
    simpa using hfs.mul hrest
  have hB_lt_norm : (B : EReal) < orderAtInfty (ModularForm.norm 𝒮ℒ f : ℍ → ℂ) :=
    UpperHalfPlane.lt_orderAtInfty_iff.mpr ⟨s, hsB, hprod_O⟩
  have hnorm_ord := UpperHalfPlane.orderAtInfty_eq_qExpansion_order one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex (ModularForm.norm 𝒮ℒ f) one_mem_strictPeriods_SL)
    (ModularForm.norm 𝒮ℒ f).holo' (ModularFormClass.bdd_at_infty (ModularForm.norm 𝒮ℒ f))
  rw [hnorm_ord, EReal.coe_one, div_one] at hB_lt_norm
  have hsturm_lt : (B : ENat) < (qExpansion 1 (ModularForm.norm 𝒮ℒ f)).order := by
    cases h : (qExpansion 1 (ModularForm.norm 𝒮ℒ f)).order with
    | top => exact WithTop.coe_lt_top B
    | coe m =>
      rw [h] at hB_lt_norm
      exact_mod_cast (EReal.coe_lt_coe_iff.mp (by simpa using hB_lt_norm) : (B : ℝ) < (m : ℝ))
  have hnorm_zero : ModularForm.norm 𝒮ℒ f = 0 := by
    have hkcast : ((k : ℤ) * (d : ℤ)) = ((k * d : ℕ) : ℤ) := by push_cast; rfl
    let g : ModularForm 𝒮ℒ ((k * d : ℕ) : ℤ) := ModularForm.mcast hkcast (ModularForm.norm 𝒮ℒ f)
    have hg_coe : (g : ℍ → ℂ) = (ModularForm.norm 𝒮ℒ f : ℍ → ℂ) := rfl
    have hg_zero : g = 0 := ModularForm.sturm_bound_levelOne_nat (by rwa [hg_coe])
    ext τ
    exact congrArg (fun (h : ModularForm 𝒮ℒ ((k * d : ℕ) : ℤ)) => h τ) hg_zero
  exact DFunLike.coe_injective ((ModularForm.norm_eq_zero_iff 𝒮ℒ f).mp hnorm_zero)

/-- Every space `ModularForm Γ k` for a finite-index subgroup `Γ ≤ SL(2, ℤ)` is finite-dimensional
over `ℂ`. -/
theorem finiteDimensional_modularForm (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (k : ℤ) :
    FiniteDimensional ℂ (ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) := by
  let 𝒢 : Subgroup (GL (Fin 2) ℝ) := (Γ : Subgroup (GL (Fin 2) ℝ))
  rcases lt_or_ge k 0 with hk_neg | hk_nonneg
  · have hsub : Subsingleton (ModularForm 𝒢 k) := by
      refine ⟨fun f g => ?_⟩
      suffices ∀ h : ModularForm 𝒢 k, h = 0 by rw [this f, this g]
      intro h
      have hcard_pos : 0 < Nat.card (𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ) := by
        let _ : Fintype (𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ) := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_pos_iff.mpr ⟨⟦1⟧⟩
      have hwt_neg : k * (Nat.card (𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ) : ℤ) < 0 :=
        mul_neg_of_neg_of_pos hk_neg (by exact_mod_cast hcard_pos)
      have hnorm0 : ModularForm.norm 𝒮ℒ h = 0 :=
        (rank_zero_iff_forall_zero.mp (ModularForm.levelOne_neg_weight_rank_zero hwt_neg)) _
      exact DFunLike.coe_injective ((ModularForm.norm_eq_zero_iff 𝒮ℒ h).mp hnorm0)
    exact FiniteDimensional.of_injective (0 : ModularForm 𝒢 k →ₗ[ℂ] (Fin 0 → ℂ))
      fun _ _ _ => hsub.elim _ _
  · lift k to ℕ using hk_nonneg
    have hh : 0 < 𝒢.strictWidthInfty := 𝒢.strictWidthInfty_pos
    set B : ℕ := (k * Nat.card (𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ)) / 12
    obtain ⟨N, hN⟩ := exists_nat_gt ((B : ℝ) * 𝒢.strictWidthInfty)
    have hN_div : (B : ℝ) < (N : ℝ) / 𝒢.strictWidthInfty := (lt_div_iff₀ hh).mpr hN
    let Φ : ModularForm 𝒢 (k : ℤ) →ₗ[ℂ] (Fin N → ℂ) :=
      { toFun := fun f i => (qExpansion 𝒢.strictWidthInfty f).coeff i.1
        map_add' := fun f g => by
          ext i
          simp [ModularForm.qExpansion_add hh 𝒢.strictWidthInfty_mem_strictPeriods]
        map_smul' := fun c f => by
          ext i
          simp [ModularForm.qExpansion_smul hh 𝒢.strictWidthInfty_mem_strictPeriods] }
    have hΦ_inj : Function.Injective Φ := by
      rw [injective_iff_map_eq_zero]
      intro f hf
      refine eq_zero_of_large_qExpansion_vanishing f hN_div fun n hn => ?_
      exact congrFun hf ⟨n, hn⟩
    exact FiniteDimensional.of_injective Φ hΦ_inj

/-- Every space `CuspForm Γ k` for a finite-index subgroup `Γ ≤ SL(2, ℤ)` is finite-dimensional
over `ℂ`. -/
theorem finiteDimensional_cuspForm (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (k : ℤ) :
    FiniteDimensional ℂ (CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) :=
  haveI := finiteDimensional_modularForm Γ k
  FiniteDimensional.of_injective CuspForm.toModularFormₗ CuspForm.toModularFormₗ_injective

instance instFiniteDimensionalCuspFormGamma0 (q : ℕ) [NeZero q] (k : ℤ) :
    FiniteDimensional ℂ (CuspForm (Gamma0 q) k) :=
  finiteDimensional_cuspForm (Gamma0 q) k

instance instFiniteDimensionalCuspFormGamma1 (q : ℕ) [NeZero q] (k : ℤ) :
    FiniteDimensional ℂ (CuspForm (Gamma1 q) k) :=
  finiteDimensional_cuspForm (Gamma1 q) k

/-- Concrete non-vacuity witness: `CuspForm (Gamma0 1) 12` and `CuspForm (Gamma1 5) 2` are
finite-dimensional `ℂ`-vector spaces. -/
example :
    FiniteDimensional ℂ (CuspForm (Gamma0 1) 12) ∧
      FiniteDimensional ℂ (CuspForm (Gamma1 5) 2) :=
  ⟨finiteDimensional_cuspForm (Gamma0 1) 12, finiteDimensional_cuspForm (Gamma1 5) 2⟩

end Foundations.LibGL2
