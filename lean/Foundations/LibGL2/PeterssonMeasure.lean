/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-GL2` :
Index-normalized coset averaging `avgSL` over `SL(2, ℤ) ⧸ Γ`, level-independence (`avgSL_eq_of_le`),
and `GL₂(ℚ)` change-of-variables invariance (`avgSL_integral_conjGL`) via `IsFundamentalDomain`.
-/
import Foundations.LibGL2.FundamentalDomain

/-!
# Coset Averaging `avgSL` and `GL₂(ℚ)` Change of Variables

* `avgSL Γ h hh τ`: average of `h (g⁻¹ • τ)` over `SL(2, ℤ) ⧸ Γ`, normalized by `1 / Γ.index`.
* `avgSL_eq_of_le`: level-independence (`avgSL Γ₁ h = avgSL Γ₂ h` whenever `Γ₁ ≤ Γ₂`).
* `setIntegral_subgroupFD_eq_pslIndex_mul_avgSL`: connects the fundamental-domain integral
  `∫_{subgroupFD (pslSubgroup Γ)} h` with `pslIndex Γ * ∫_𝒟 avgSL Γ h`.
* `avgSL_integral_conjGL`: full `GL₂(ℚ)` change-of-variables invariance
  `∫_𝒟 avgSL (conjGL Γ αℝ) (τ ↦ h (αℝ • τ)) = ∫_𝒟 avgSL Γ h`.
-/

set_option autoImplicit false

namespace Foundations.LibGL2

open MeasureTheory Complex UpperHalfPlane ModularForm ModularGroup CongruenceSubgroup
open Matrix.SpecialLinearGroup Filter Set
open scoped MatrixGroups Modular ModularForm Topology ENNReal NNReal Real Pointwise

/-- Evaluation of a `Γ`-invariant function on a coset `q ∈ SL(2, ℤ) ⧸ Γ` via `g⁻¹ • τ`. -/
noncomputable def cosetEval (Γ : Subgroup SL(2, ℤ)) (h : ℍ → ℂ)
    (hh : ∀ γ ∈ Γ, ∀ τ : ℍ, h (γ • τ) = h τ) (q : SL(2, ℤ) ⧸ Γ) (τ : ℍ) : ℂ :=
  Quotient.liftOn' q (fun g : SL(2, ℤ) => h (g⁻¹ • τ)) (fun g₁ g₂ hrel => by
    rw [QuotientGroup.leftRel_apply] at hrel
    have : g₂⁻¹ = (g₁⁻¹ * g₂)⁻¹ * g₁⁻¹ := by group
    rw [this, mul_smul, hh _ (inv_mem hrel)])

/-- The `SL(2, ℤ)`-coset average of a `Γ`-invariant function `h : ℍ → ℂ`, normalized by
`1 / [SL(2, ℤ) : Γ]`. -/
noncomputable def avgSL (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (h : ℍ → ℂ)
    (hh : ∀ γ ∈ Γ, ∀ τ : ℍ, h (γ • τ) = h τ) (τ : ℍ) : ℂ :=
  letI : Fintype (SL(2, ℤ) ⧸ Γ) := Subgroup.fintypeQuotientOfFiniteIndex
  ((Γ.index : ℂ)⁻¹) * ∑ q : SL(2, ℤ) ⧸ Γ, cosetEval Γ h hh q τ

private lemma setIntegral_smul_eq {G : Type*} [Group G] [MulAction G ℍ]
    [MeasurableConstSMul G ℍ] [SMulInvariantMeasure G ℍ volume]
    (g : G) (s : Set ℍ) (f : ℍ → ℂ) :
    ∫ τ in g • s, f τ = ∫ τ in s, f (g • τ) := by
  have hmp : MeasurePreserving (g • · : ℍ → ℍ) volume volume :=
    MeasureTheory.measurePreserving_smul g volume
  have hemb : MeasurableEmbedding (g • · : ℍ → ℍ) :=
    (MeasurableEquiv.smul g).measurableEmbedding
  rw [← Set.image_smul]
  exact hmp.setIntegral_image_emb hemb f s

/-- Integrating an `H`-invariant bounded continuous function over `subgroupFD H` equals
`pslIndex Γ * ∫_𝒟 avgSL Γ h`. -/
lemma setIntegral_subgroupFD_eq_pslIndex_mul_avgSL
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {h : ℍ → ℂ}
    (hh_cont : Continuous h) (hh_bdd : ∃ C, ∀ τ, ‖h τ‖ ≤ C)
    (hh_inv : ∀ γ ∈ Γ, ∀ τ : ℍ, h (γ • τ) = h τ) :
    ∫ τ in subgroupFD (pslSubgroup Γ), h τ =
      (pslIndex Γ : ℂ) * ∫ τ in 𝒟, avgSL Γ h hh_inv τ := by
  classical
  let H := pslSubgroup Γ
  let _ : Fintype (PSL2Z ⧸ H) := Subgroup.fintypeQuotientOfFiniteIndex
  let _ : Fintype (SL(2, ℤ) ⧸ Γ) := Subgroup.fintypeQuotientOfFiniteIndex
  obtain ⟨C, hC⟩ := hh_bdd
  have hpw : Pairwise (Function.onFun (AEDisjoint volume) fun q : PSL2Z ⧸ H =>
      (Quotient.out q)⁻¹ • (𝒟 : Set ℍ)) := by
    intro q₁ q₂ hne
    exact isFundamentalDomain_fd.aedisjoint fun heq =>
      hne (by rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂, inv_injective heq])
  have hmeas : ∀ q : PSL2Z ⧸ H, MeasurableSet ((Quotient.out q)⁻¹ • (𝒟 : Set ℍ)) := fun q => by
    have heq : (Quotient.out q)⁻¹ • (𝒟 : Set ℍ) = (fun τ : ℍ => Quotient.out q • τ) ⁻¹' 𝒟 := by
      ext τ; simp [Set.mem_smul_set_iff_inv_smul_mem]
    rw [heq]
    exact measurableSet_fd.preimage (measurable_const_smul _)
  have hint_all : IntegrableOn h (subgroupFD H) volume := by
    have hvol : volume (subgroupFD H) < ⊤ := by
      rw [volume_subgroupFD]
      exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) volume_fd_lt_top
    have : IsFiniteMeasure (volume.restrict (subgroupFD H)) := ⟨by simpa using hvol⟩
    exact Integrable.of_bound hh_cont.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  have hsplit : ∫ τ in subgroupFD H, h τ =
      ∑ q : PSL2Z ⧸ H, ∫ τ in 𝒟, h ((Quotient.out q)⁻¹ • τ) := by
    rw [subgroupFD, MeasureTheory.integral_iUnion_ae (fun q => (hmeas q).nullMeasurableSet) hpw
      hint_all, tsum_fintype]
    refine Finset.sum_congr rfl fun q _ => ?_
    exact setIntegral_smul_eq (Quotient.out q)⁻¹ 𝒟 h
  let proj : SL(2, ℤ) ⧸ Γ → PSL2Z ⧸ H :=
    Quotient.map' toPSL2Z fun a b hab => by
      rw [QuotientGroup.leftRel_apply] at hab ⊢
      rw [← map_inv, ← map_mul]
      exact ⟨a⁻¹ * b, hab, rfl⟩
  have hfiber_val : ∀ (x : SL(2, ℤ) ⧸ Γ) (τ : ℍ),
      cosetEval Γ h hh_inv x τ = h ((Quotient.out (proj x))⁻¹ • τ) := by
    intro x τ
    induction x using QuotientGroup.induction_on with
    | H g =>
      change h (g⁻¹ • τ) = h ((Quotient.out (⟦toPSL2Z g⟧ : PSL2Z ⧸ H))⁻¹ • τ)
      have hmem : (Quotient.out (⟦toPSL2Z g⟧ : PSL2Z ⧸ H))⁻¹ * toPSL2Z g ∈ H :=
        QuotientGroup.leftRel_apply.mp (Quotient.exact (Quotient.out_eq _))
      rcases hmem with ⟨γ, hγ, hγeq⟩
      have hmul : (Quotient.out (⟦toPSL2Z g⟧ : PSL2Z ⧸ H))⁻¹ = toPSL2Z γ * (toPSL2Z g)⁻¹ := by
        rw [hγeq]; group
      rw [hmul, mul_smul, toPSL2Z_smul, show (toPSL2Z g)⁻¹ • τ = g⁻¹ • τ from rfl,
        hh_inv γ hγ]
  have hfib_card : ∀ q : PSL2Z ⧸ H,
      (Finset.univ.filter (fun x : SL(2, ℤ) ⧸ Γ => proj x = q)).card =
      (Finset.univ.filter (fun x : SL(2, ℤ) ⧸ Γ => proj x = ⟦1⟧)).card := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H p =>
      induction p using QuotientGroup.induction_on with
      | H g =>
        refine Finset.card_bij (fun x _ => g⁻¹ • x) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          induction x using QuotientGroup.induction_on with
          | H a =>
            change (⟦toPSL2Z (g⁻¹ * a)⟧ : PSL2Z ⧸ H) = ⟦1⟧
            have : (⟦toPSL2Z a⟧ : PSL2Z ⧸ H) = ⟦toPSL2Z g⟧ := hx
            rw [QuotientGroup.eq] at this ⊢
            rw [map_mul, map_inv]
            simpa using this
        · intro x₁ _ x₂ _ hEq; exact MulAction.injective g⁻¹ hEq
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          refine ⟨g • y, ?_, inv_smul_smul g y⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          induction y using QuotientGroup.induction_on with
          | H a =>
            change (⟦toPSL2Z (g * a)⟧ : PSL2Z ⧸ H) = ⟦toPSL2Z g⟧
            have : (⟦toPSL2Z a⟧ : PSL2Z ⧸ H) = ⟦1⟧ := hy
            rw [QuotientGroup.eq] at this ⊢
            rw [map_mul]
            simpa [mul_assoc] using this
  let k_fib : ℕ := (Finset.univ.filter (fun x : SL(2, ℤ) ⧸ Γ => proj x = ⟦1⟧)).card
  have hk_fib_pos : 0 < k_fib :=
    Finset.card_pos.mpr ⟨⟦1⟧, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hindex_mul : Γ.index = pslIndex Γ * k_fib := by
    have h1 : Fintype.card (SL(2, ℤ) ⧸ Γ) =
        ∑ q : PSL2Z ⧸ H, (Finset.univ.filter (fun x : SL(2, ℤ) ⧸ Γ => proj x = q)).card := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := proj)
        (fun x _ => Finset.mem_univ _)]
    simp_rw [hfib_card, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
    rw [Subgroup.index_eq_card, pslIndex, Subgroup.index_eq_card,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact h1
  have hpt : ∀ τ : ℍ, (pslIndex Γ : ℂ) * avgSL Γ h hh_inv τ =
      ∑ q : PSL2Z ⧸ H, h ((Quotient.out q)⁻¹ • τ) := by
    intro τ
    unfold avgSL
    rw [← mul_assoc]
    have hsum : (∑ x : SL(2, ℤ) ⧸ Γ, cosetEval Γ h hh_inv x τ) =
        (k_fib : ℂ) * ∑ q : PSL2Z ⧸ H, h ((Quotient.out q)⁻¹ • τ) := by
      calc ∑ x : SL(2, ℤ) ⧸ Γ, cosetEval Γ h hh_inv x τ
          = ∑ x : SL(2, ℤ) ⧸ Γ, h ((Quotient.out (proj x))⁻¹ • τ) :=
            Finset.sum_congr rfl fun x _ => hfiber_val x τ
        _ = ∑ q : PSL2Z ⧸ H, ∑ x ∈ Finset.univ.filter (fun x => proj x = q),
              h ((Quotient.out (proj x))⁻¹ • τ) := by
            rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
        _ = ∑ q : PSL2Z ⧸ H, (k_fib : ℂ) * h ((Quotient.out q)⁻¹ • τ) := by
            refine Finset.sum_congr rfl fun q _ => ?_
            have : ∑ x ∈ Finset.univ.filter (fun x => proj x = q),
                h ((Quotient.out (proj x))⁻¹ • τ) =
                ∑ _x ∈ Finset.univ.filter (fun x => proj x = q), h ((Quotient.out q)⁻¹ • τ) :=
              Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
            rw [this, Finset.sum_const, hfib_card q, nsmul_eq_mul]
        _ = (k_fib : ℂ) * ∑ q : PSL2Z ⧸ H, h ((Quotient.out q)⁻¹ • τ) := by
            rw [Finset.mul_sum]
    rw [hsum, hindex_mul, Nat.cast_mul]
    have hp_ne : (pslIndex Γ : ℂ) ≠ 0 := by
      have : pslIndex Γ ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
      exact_mod_cast this
    have hk_ne : (k_fib : ℂ) ≠ 0 := by exact_mod_cast hk_fib_pos.ne'
    field_simp
  have hint_q : ∀ q : PSL2Z ⧸ H, IntegrableOn (fun τ => h ((Quotient.out q)⁻¹ • τ)) 𝒟 volume := by
    intro q
    have : IsFiniteMeasure (volume.restrict (𝒟 : Set ℍ)) := ⟨by simpa using volume_fd_lt_top⟩
    have hcont_q : Continuous (fun τ : ℍ => h ((Quotient.out q)⁻¹ • τ)) := by
      induction hq : Quotient.out q using QuotientGroup.induction_on with
      | H g =>
        have : (fun τ : ℍ => h ((toPSL2Z g)⁻¹ • τ)) =
            fun τ : ℍ => h (((g⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ) • τ) := by
          ext τ
          rw [← map_inv toPSL2Z, toPSL2Z_smul]
          rfl
        change Continuous (fun τ : ℍ => h ((toPSL2Z g)⁻¹ • τ))
        rw [this]
        exact hh_cont.comp (continuous_const_smul _)
    exact Integrable.of_bound hcont_q.aestronglyMeasurable C (Filter.Eventually.of_forall fun _ => hC _)
  rw [hsplit, ← MeasureTheory.integral_const_mul]
  simp_rw [hpt]
  rw [MeasureTheory.integral_finsetSum _ fun q _ => hint_q q]

/-- **Level-Independence of `avgSL`:** If `Γ₁ ≤ Γ₂` are finite-index subgroups of `SL(2, ℤ)` and
`h : ℍ → ℂ` is `Γ₂`-invariant, then `avgSL Γ₁ h = avgSL Γ₂ h` pointwise. -/
theorem avgSL_eq_of_le {Γ₁ Γ₂ : Subgroup SL(2, ℤ)} [Γ₁.FiniteIndex] [Γ₂.FiniteIndex]
    (hle : Γ₁ ≤ Γ₂) {h : ℍ → ℂ} (hh : ∀ γ ∈ Γ₂, ∀ τ : ℍ, h (γ • τ) = h τ) (τ : ℍ) :
    avgSL Γ₁ h (fun γ hγ => hh γ (hle hγ)) τ = avgSL Γ₂ h hh τ := by
  classical
  let _ : Fintype (SL(2, ℤ) ⧸ Γ₁) := Subgroup.fintypeQuotientOfFiniteIndex
  let _ : Fintype (SL(2, ℤ) ⧸ Γ₂) := Subgroup.fintypeQuotientOfFiniteIndex
  let proj : SL(2, ℤ) ⧸ Γ₁ → SL(2, ℤ) ⧸ Γ₂ :=
    Quotient.map' id fun a b hab => by
      rw [QuotientGroup.leftRel_apply] at hab ⊢
      exact hle hab
  have hval : ∀ x : SL(2, ℤ) ⧸ Γ₁,
      cosetEval Γ₁ h (fun γ hγ => hh γ (hle hγ)) x τ = cosetEval Γ₂ h hh (proj x) τ := by
    intro x
    induction x using QuotientGroup.induction_on with
    | H g => rfl
  have hfib_card : ∀ q : SL(2, ℤ) ⧸ Γ₂,
      (Finset.univ.filter (fun x : SL(2, ℤ) ⧸ Γ₁ => proj x = q)).card =
      (Finset.univ.filter (fun x : SL(2, ℤ) ⧸ Γ₁ => proj x = ⟦1⟧)).card := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      refine Finset.card_bij (fun x _ => g⁻¹ • x) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        induction x using QuotientGroup.induction_on with
        | H a =>
          change (⟦g⁻¹ * a⟧ : SL(2, ℤ) ⧸ Γ₂) = ⟦1⟧
          have : (⟦a⟧ : SL(2, ℤ) ⧸ Γ₂) = ⟦g⟧ := hx
          rw [QuotientGroup.eq] at this ⊢
          simpa using this
      · intro x₁ _ x₂ _ hEq; exact MulAction.injective g⁻¹ hEq
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨g • y, ?_, inv_smul_smul g y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        induction y using QuotientGroup.induction_on with
        | H a =>
          change (⟦g * a⟧ : SL(2, ℤ) ⧸ Γ₂) = ⟦g⟧
          have : (⟦a⟧ : SL(2, ℤ) ⧸ Γ₂) = ⟦1⟧ := hy
          rw [QuotientGroup.eq] at this ⊢
          simpa [mul_assoc] using this
  let k_fib : ℕ := (Finset.univ.filter (fun x : SL(2, ℤ) ⧸ Γ₁ => proj x = ⟦1⟧)).card
  have hk_fib_pos : 0 < k_fib :=
    Finset.card_pos.mpr ⟨⟦1⟧, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hindex_mul : Γ₁.index = Γ₂.index * k_fib := by
    have h1 : Fintype.card (SL(2, ℤ) ⧸ Γ₁) =
        ∑ q : SL(2, ℤ) ⧸ Γ₂, (Finset.univ.filter (fun x : SL(2, ℤ) ⧸ Γ₁ => proj x = q)).card := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := proj)
        (fun x _ => Finset.mem_univ _)]
    simp_rw [hfib_card, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
    rw [Subgroup.index_eq_card, Subgroup.index_eq_card,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact h1
  unfold avgSL
  have hsum : (∑ x : SL(2, ℤ) ⧸ Γ₁, cosetEval Γ₁ h (fun γ hγ => hh γ (hle hγ)) x τ) =
      (k_fib : ℂ) * ∑ q : SL(2, ℤ) ⧸ Γ₂, cosetEval Γ₂ h hh q τ := by
    calc ∑ x : SL(2, ℤ) ⧸ Γ₁, cosetEval Γ₁ h (fun γ hγ => hh γ (hle hγ)) x τ
        = ∑ x : SL(2, ℤ) ⧸ Γ₁, cosetEval Γ₂ h hh (proj x) τ :=
          Finset.sum_congr rfl fun x _ => hval x
      _ = ∑ q : SL(2, ℤ) ⧸ Γ₂, ∑ x ∈ Finset.univ.filter (fun x => proj x = q),
            cosetEval Γ₂ h hh (proj x) τ := by
          rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
      _ = ∑ q : SL(2, ℤ) ⧸ Γ₂, (k_fib : ℂ) * cosetEval Γ₂ h hh q τ := by
          refine Finset.sum_congr rfl fun q _ => ?_
          have : ∑ x ∈ Finset.univ.filter (fun x => proj x = q), cosetEval Γ₂ h hh (proj x) τ =
              ∑ _x ∈ Finset.univ.filter (fun x => proj x = q), cosetEval Γ₂ h hh q τ :=
            Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
          rw [this, Finset.sum_const, hfib_card q, nsmul_eq_mul]
      _ = (k_fib : ℂ) * ∑ q : SL(2, ℤ) ⧸ Γ₂, cosetEval Γ₂ h hh q τ := by
          rw [Finset.mul_sum]
  rw [hsum, hindex_mul, Nat.cast_mul]
  have h2_ne : (Γ₂.index : ℂ) ≠ 0 := by exact_mod_cast Subgroup.FiniteIndex.index_ne_zero (H := Γ₂)
  have hk_ne : (k_fib : ℂ) ≠ 0 := by exact_mod_cast hk_fib_pos.ne'
  field_simp

/-- Finite index of `conjGL Γ αℝ` for any `α : GL (Fin 2) ℚ` and finite-index `Γ ≤ SL(2, ℤ)`. -/
instance instFiniteIndexConjGL (α : GL (Fin 2) ℚ) (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] :
    (conjGL Γ (α.map (Rat.castHom ℝ))).FiniteIndex := by
  set αℝ : GL (Fin 2) ℝ := α.map (Rat.castHom ℝ)
  have h1 : ((ConjAct.toConjAct αℝ⁻¹ • (Γ : Subgroup (GL (Fin 2) ℝ))) ⊓ 𝒮ℒ).IsArithmetic := by
    have : (ConjAct.toConjAct αℝ⁻¹ • (Γ : Subgroup (GL (Fin 2) ℝ))).IsArithmetic := by
      simpa [αℝ, map_inv] using Subgroup.IsArithmetic.conj (Γ : Subgroup (GL (Fin 2) ℝ)) α⁻¹
    infer_instance
  have hmap : (conjGL Γ αℝ : Subgroup (GL (Fin 2) ℝ)) =
      (ConjAct.toConjAct αℝ⁻¹ • (Γ : Subgroup (GL (Fin 2) ℝ))) ⊓ 𝒮ℒ := by
    ext g
    simp only [Subgroup.mem_map, Subgroup.mem_inf, MonoidHom.mem_range,
      CongruenceSubgroup.mem_conjGL, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    constructor
    · rintro ⟨γ, ⟨δ, hδ, hδeq⟩, rfl⟩
      refine ⟨⟨δ, hδ, ?_⟩, ⟨γ, rfl⟩⟩
      simpa [ConjAct.smul_def, Matrix.SpecialLinearGroup.mapGL] using hδeq
    · rintro ⟨⟨δ, hδ, hδeq⟩, ⟨γ, rfl⟩⟩
      refine ⟨γ, ⟨δ, hδ, ?_⟩, rfl⟩
      simpa [ConjAct.smul_def, Matrix.SpecialLinearGroup.mapGL] using hδeq
  exact Subgroup.isArithmetic_iff_finiteIndex.mp (hmap ▸ h1)

/-- **Core `GL₂(ℚ)` Change-of-Variables Invariance for `avgSL`:**
If `α ∈ GL₂(ℚ)` and `Γ₁, Γ₂ ≤ SL(2, ℤ)` are finite-index subgroups with `αℝ Γ₁ αℝ⁻¹ = Γ₂`,
then for any continuous bounded `Γ₂`-invariant `h`, `∫_𝒟 avgSL Γ₁ (τ ↦ h (αℝ • τ)) = ∫_𝒟 avgSL Γ₂ h`. -/
theorem avgSL_integral_conjGL_eq
    (α : GL (Fin 2) ℚ)
    {Γ₁ Γ₂ : Subgroup SL(2, ℤ)} [Γ₁.FiniteIndex] [Γ₂.FiniteIndex]
    (hconj₁ : ∀ γ ∈ Γ₁, ∃ δ ∈ Γ₂,
      (δ : GL (Fin 2) ℝ) = (α.map (Rat.castHom ℝ)) * (γ : GL (Fin 2) ℝ) * (α.map (Rat.castHom ℝ))⁻¹)
    (hconj₂ : ∀ δ ∈ Γ₂, ∃ γ ∈ Γ₁,
      (δ : GL (Fin 2) ℝ) = (α.map (Rat.castHom ℝ)) * (γ : GL (Fin 2) ℝ) * (α.map (Rat.castHom ℝ))⁻¹)
    {h : ℍ → ℂ} (hh_cont : Continuous h) (hh_bdd : ∃ C, ∀ τ, ‖h τ‖ ≤ C)
    (hh_inv : ∀ δ ∈ Γ₂, ∀ τ : ℍ, h (δ • τ) = h τ) :
    ∫ τ in 𝒟, avgSL Γ₁ (fun τ => h ((α.map (Rat.castHom ℝ)) • τ))
        (fun γ hγ τ => by
          obtain ⟨δ, hδ, hδeq⟩ := hconj₁ γ hγ
          have hstep : (α.map (Rat.castHom ℝ)) • (γ • τ) = δ • ((α.map (Rat.castHom ℝ)) • τ) := by
            change (α.map (Rat.castHom ℝ)) • ((γ : GL (Fin 2) ℝ) • τ) =
              (δ : GL (Fin 2) ℝ) • ((α.map (Rat.castHom ℝ)) • τ)
            rw [← mul_smul, ← mul_smul, hδeq, inv_mul_cancel_right]
          rw [hstep, hh_inv δ hδ]) τ =
      ∫ τ in 𝒟, avgSL Γ₂ h hh_inv τ := by
  set αℝ : GL (Fin 2) ℝ := α.map (Rat.castHom ℝ)
  let h₁ : ℍ → ℂ := fun τ => h (αℝ • τ)
  have hh₁_cont : Continuous h₁ := hh_cont.comp (continuous_const_smul αℝ)
  have hh₁_bdd : ∃ C, ∀ τ, ‖h₁ τ‖ ≤ C := by
    obtain ⟨C, hC⟩ := hh_bdd
    exact ⟨C, fun τ => hC (αℝ • τ)⟩
  have hh₁_inv : ∀ γ ∈ Γ₁, ∀ τ : ℍ, h₁ (γ • τ) = h₁ τ := by
    intro γ hγ τ
    obtain ⟨δ, hδ, hδeq⟩ := hconj₁ γ hγ
    have hstep : αℝ • (γ • τ) = δ • (αℝ • τ) := by
      change αℝ • ((γ : GL (Fin 2) ℝ) • τ) = (δ : GL (Fin 2) ℝ) • (αℝ • τ)
      rw [← mul_smul, ← mul_smul, hδeq, inv_mul_cancel_right]
    simp only [h₁, hstep, hh_inv δ hδ]
  let H₁ := pslSubgroup Γ₁
  let H₂ := pslSubgroup Γ₂
  have hex_to : ∀ x : H₂, ∃ y : H₁, ∀ τ : ℍ, (x : PSL2Z) • (αℝ • τ) = αℝ • ((y : PSL2Z) • τ) := by
    rintro ⟨p, ⟨δ, hδ, rfl⟩⟩
    obtain ⟨γ, hγ, hδeq⟩ := hconj₂ δ hδ
    refine ⟨⟨toPSL2Z γ, ⟨γ, hγ, rfl⟩⟩, fun τ => ?_⟩
    change (δ : GL (Fin 2) ℝ) • (αℝ • τ) = αℝ • ((γ : GL (Fin 2) ℝ) • τ)
    rw [← mul_smul, ← mul_smul, hδeq, inv_mul_cancel_right]
  have hex_inv : ∀ y : H₁, ∃ x : H₂, ∀ τ : ℍ, (x : PSL2Z) • (αℝ • τ) = αℝ • ((y : PSL2Z) • τ) := by
    rintro ⟨q, ⟨γ, hγ, rfl⟩⟩
    obtain ⟨δ, hδ, hδeq⟩ := hconj₁ γ hγ
    refine ⟨⟨toPSL2Z δ, ⟨δ, hδ, rfl⟩⟩, fun τ => ?_⟩
    change (δ : GL (Fin 2) ℝ) • (αℝ • τ) = αℝ • ((γ : GL (Fin 2) ℝ) • τ)
    rw [← mul_smul, ← mul_smul, hδeq, inv_mul_cancel_right]
  have hfaith : ∀ p₁ p₂ : PSL2Z, (∀ τ : ℍ, p₁ • τ = p₂ • τ) → p₁ = p₂ := by
    intro p₁ p₂ hact
    induction p₁ using QuotientGroup.induction_on with
    | H g₁ =>
      induction p₂ using QuotientGroup.induction_on with
      | H g₂ =>
        let z2i : ℍ := ⟨(2 : ℂ) * Complex.I, by simp⟩
        have h2i : (g₂⁻¹ * g₁) • z2i ∈ 𝒟 := by
          have h0 := hact z2i
          change g₁ • z2i = g₂ • z2i at h0
          rw [mul_smul, h0, inv_smul_smul]
          exact ModularGroup.fdo_subset_fd two_mul_I_mem_fdo
        have hor := ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fd two_mul_I_mem_fdo h2i
        rw [QuotientGroup.eq, ← inv_mem_iff]
        have hinv : (g₁⁻¹ * g₂)⁻¹ = g₂⁻¹ * g₁ := by group
        rw [hinv]
        rcases hor with h1 | hneg
        · rw [h1]; exact one_mem _
        · rw [hneg]; exact Subgroup.mem_zpowers _
  let e : H₂ ≃ H₁ :=
    { toFun := fun x => (hex_to x).choose
      invFun := fun y => (hex_inv y).choose
      left_inv := fun x => by
        ext
        refine hfaith _ _ fun τ => ?_
        have h1 := (hex_inv (hex_to x).choose).choose_spec (αℝ⁻¹ • τ)
        have h2 := (hex_to x).choose_spec (αℝ⁻¹ • τ)
        simpa [smul_inv_smul] using h1.trans h2.symm
      right_inv := fun y => by
        ext
        refine hfaith _ _ fun τ => ?_
        have h1 := (hex_to (hex_inv y).choose).choose_spec τ
        have h2 := (hex_inv y).choose_spec τ
        exact MulAction.injective αℝ (h1.symm.trans h2) }
  have he_semiconj : ∀ x : H₂, Function.Semiconj (fun τ : ℍ => αℝ • τ) ((e x : H₁) • ·) (x • ·) := by
    intro x τ
    exact ((hex_to x).choose_spec τ).symm
  have hFD₁ : IsFundamentalDomain H₁ (subgroupFD H₁) volume := isFundamentalDomain_subgroupFD H₁
  have hFD₂ : IsFundamentalDomain H₂ (subgroupFD H₂) volume := isFundamentalDomain_subgroupFD H₂
  have hFD_push : IsFundamentalDomain H₂ (αℝ • subgroupFD H₁) volume := by
    have hmp : MeasurePreserving (MulAction.toPerm αℝ).symm (volume : Measure ℍ) (volume : Measure ℍ) :=
      MeasureTheory.measurePreserving_smul αℝ⁻¹ (volume : Measure ℍ)
    simpa [Set.image_smul] using
      hFD₁.image_of_equiv (MulAction.toPerm αℝ) hmp.quasiMeasurePreserving e he_semiconj
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    Function.Injective.countable (f := fun M : Matrix (Fin 2) (Fin 2) ℤ =>
      ((M 0 0, M 0 1), (M 1 0, M 1 1))) fun M N h => by
      ext i j
      fin_cases i <;> fin_cases j <;> simp_all
  have : Countable SL(2, ℤ) := Subtype.countable
  have : Countable PSL2Z := Quotient.countable
  have : Countable H₂ := Subtype.countable
  have hvol_eq : volume (subgroupFD H₁) = volume (subgroupFD H₂) := by
    calc volume (subgroupFD H₁)
        = volume (αℝ • subgroupFD H₁) := (MeasureTheory.measure_smul volume αℝ _).symm
      _ = volume (subgroupFD H₂) := by
          simpa using hFD_push.measure_set_eq hFD₂ MeasurableSet.univ (fun _ => rfl)
  have hpsl_idx_eq : pslIndex Γ₁ = pslIndex Γ₂ := by
    rw [volume_subgroupFD H₁, volume_subgroupFD H₂] at hvol_eq
    have hcast : (H₁.index : ℝ≥0∞) = (H₂.index : ℝ≥0∞) :=
      (ENNReal.mul_left_inj volume_fd_pos.ne' volume_fd_lt_top.ne).mp hvol_eq
    exact_mod_cast hcast
  have hint_eq : ∫ τ in subgroupFD H₁, h₁ τ = ∫ τ in subgroupFD H₂, h τ := by
    calc ∫ τ in subgroupFD H₁, h (αℝ • τ)
        = ∫ τ in αℝ • subgroupFD H₁, h τ := (setIntegral_smul_eq αℝ (subgroupFD H₁) h).symm
      _ = ∫ τ in subgroupFD H₂, h τ :=
          hFD_push.setIntegral_eq hFD₂ (fun ⟨_, ⟨δ, hδ, rfl⟩⟩ τ => hh_inv δ hδ τ)
  rw [setIntegral_subgroupFD_eq_pslIndex_mul_avgSL hh₁_cont hh₁_bdd hh₁_inv,
      setIntegral_subgroupFD_eq_pslIndex_mul_avgSL hh_cont hh_bdd hh_inv,
      hpsl_idx_eq] at hint_eq
  have hp_ne : (pslIndex Γ₂ : ℂ) ≠ 0 := by
    have : pslIndex Γ₂ ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
    exact_mod_cast this
  exact mul_left_cancel₀ hp_ne hint_eq

/-- **General `GL₂(ℚ)` Change-of-Variables Invariance for `conjGL Γ αℝ`:**
For any `α : GL (Fin 2) ℚ`, finite-index `Γ ≤ SL(2, ℤ)`, and continuous bounded `Γ`-invariant `h`,
`∫_𝒟 avgSL (conjGL Γ αℝ) (τ ↦ h (αℝ • τ)) = ∫_𝒟 avgSL Γ h`. -/
theorem avgSL_integral_conjGL
    (α : GL (Fin 2) ℚ) (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    {h : ℍ → ℂ} (hh_cont : Continuous h) (hh_bdd : ∃ C, ∀ τ, ‖h τ‖ ≤ C)
    (hh_inv : ∀ δ ∈ Γ, ∀ τ : ℍ, h (δ • τ) = h τ) :
    ∫ τ in 𝒟, avgSL (conjGL Γ (α.map (Rat.castHom ℝ))) (fun τ => h ((α.map (Rat.castHom ℝ)) • τ))
        (fun γ hγ τ => by
          obtain ⟨δ, hδ, hδeq⟩ := CongruenceSubgroup.mem_conjGL.mp hγ
          have hstep : (α.map (Rat.castHom ℝ)) • (γ • τ) = δ • ((α.map (Rat.castHom ℝ)) • τ) := by
            change (α.map (Rat.castHom ℝ)) • ((γ : GL (Fin 2) ℝ) • τ) =
              (δ : GL (Fin 2) ℝ) • ((α.map (Rat.castHom ℝ)) • τ)
            rw [← mul_smul, ← mul_smul, hδeq, inv_mul_cancel_right]
          rw [hstep, hh_inv δ hδ]) τ =
      ∫ τ in 𝒟, avgSL Γ h hh_inv τ := by
  set αℝ : GL (Fin 2) ℝ := α.map (Rat.castHom ℝ)
  have : (conjGL ⊤ αℝ⁻¹).FiniteIndex := by
    simpa [αℝ, map_inv] using CongruenceSubgroup.finiteIndex_conjGL α⁻¹
  let Γ₂ : Subgroup SL(2, ℤ) := Γ ⊓ conjGL ⊤ αℝ⁻¹
  have hconj₁ : ∀ γ ∈ conjGL Γ αℝ, ∃ δ ∈ Γ₂,
      (δ : GL (Fin 2) ℝ) = αℝ * (γ : GL (Fin 2) ℝ) * αℝ⁻¹ := by
    intro γ hγ
    obtain ⟨δ, hδ, hδeq⟩ := CongruenceSubgroup.mem_conjGL.mp hγ
    refine ⟨δ, ⟨hδ, CongruenceSubgroup.mem_conjGL.mpr ⟨γ, trivial, ?_⟩⟩, hδeq⟩
    rw [hδeq]; group
  have hconj₂ : ∀ δ ∈ Γ₂, ∃ γ ∈ conjGL Γ αℝ,
      (δ : GL (Fin 2) ℝ) = αℝ * (γ : GL (Fin 2) ℝ) * αℝ⁻¹ := by
    rintro δ ⟨hδ, hδ'⟩
    obtain ⟨γ, _, hγeq⟩ := CongruenceSubgroup.mem_conjGL.mp hδ'
    have hδeq : (δ : GL (Fin 2) ℝ) = αℝ * (γ : GL (Fin 2) ℝ) * αℝ⁻¹ := by
      rw [hγeq]; group
    exact ⟨γ, CongruenceSubgroup.mem_conjGL.mpr ⟨δ, hδ, hδeq⟩, hδeq⟩
  calc ∫ τ in 𝒟, avgSL (conjGL Γ αℝ) (fun τ => h (αℝ • τ)) _ τ
      = ∫ τ in 𝒟, avgSL Γ₂ h (fun δ hδ => hh_inv δ hδ.1) τ :=
        avgSL_integral_conjGL_eq α hconj₁ hconj₂ hh_cont hh_bdd (fun δ hδ => hh_inv δ hδ.1)
    _ = ∫ τ in 𝒟, avgSL Γ h hh_inv τ := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_fd fun τ _ => ?_
        exact avgSL_eq_of_le (inf_le_left : Γ₂ ≤ Γ) hh_inv τ

/-- Concrete non-vacuity witness: level-independence of `avgSL` on constant functions for
`Gamma1 5 ≤ Gamma0 5`. -/
example (τ : ℍ) :
    avgSL (Gamma1 5) (fun _ => (1 : ℂ)) (fun _ _ _ => rfl) τ =
      avgSL (Gamma0 5) (fun _ => (1 : ℂ)) (fun _ _ _ => rfl) τ :=
  avgSL_eq_of_le (Gamma1_in_Gamma0 5) (fun _ _ _ => rfl) τ

end Foundations.LibGL2
