/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-GL2` :
Hyperbolic volume of `ModularGroup.fd` (`𝒟`) on `(ℍ, volume)` and `IsFundamentalDomain` for
`PSL(2, ℤ)` and all finite-index subgroups `H ≤ PSL(2, ℤ)`.
-/
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-!
# Hyperbolic Measure of `𝒟` and `PSL(2, ℤ)` Fundamental Domains

* `volume_fd_lt_top`, `volume_fdo_pos`, `volume_fd_pos`, `volume_fd_diff_fdo`: the standard
  `SL(2, ℤ)` fundamental domain `𝒟 = ModularGroup.fd` has finite strictly positive hyperbolic
  volume `dx dy / y²`, and its boundary `𝒟 \ 𝒟ᵒ` has hyperbolic measure zero.
* `PSL2Z := SL(2, ℤ) ⧸ Subgroup.zpowers (-1)` acts on `(ℍ, volume)` by measure-preserving
  homeomorphisms, with `isFundamentalDomain_fd : IsFundamentalDomain PSL2Z 𝒟 volume`.
* `subgroupFD H` and `isFundamentalDomain_subgroupFD`: every finite-index subgroup
  `H ≤ PSL(2, ℤ)` has explicit fundamental domain `⋃ q : PSL2Z ⧸ H, (q.out)⁻¹ • 𝒟` of hyperbolic
  volume `H.index * volume 𝒟`.
-/

set_option autoImplicit false

namespace Foundations.LibGL2

open MeasureTheory Complex UpperHalfPlane ModularForm ModularGroup CongruenceSubgroup
open Matrix.SpecialLinearGroup Filter Set
open scoped MatrixGroups Modular ModularForm Topology ENNReal NNReal Real Pointwise

/-! ## 1. Hyperbolic Measure of `𝒟` and `𝒟ᵒ` -/

/-- The standard `SL(2, ℤ)` fundamental domain `𝒟` is measurable in `ℍ`. -/
lemma measurableSet_fd : MeasurableSet (𝒟 : Set ℍ) :=
  ModularGroup.isClosed_fd.measurableSet

/-- The open fundamental domain `𝒟ᵒ` is measurable in `ℍ`. -/
lemma measurableSet_fdo : MeasurableSet (𝒟ᵒ : Set ℍ) :=
  ModularGroup.isOpen_fdo.measurableSet

/-- The point `2i` lies in the open fundamental domain `𝒟ᵒ`. -/
lemma two_mul_I_mem_fdo :
    (⟨(2 : ℂ) * Complex.I, by simp⟩ : ℍ) ∈ 𝒟ᵒ := by
  refine ⟨?_, ?_⟩
  · simp [Complex.normSq_apply]; norm_num
  · simp

/-- Every nonempty open set in `ℍ` has strictly positive hyperbolic volume. -/
lemma volume_pos_of_isOpen_nonempty {U : Set ℍ} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < (volume U : ℝ≥0∞) := by
  rw [UpperHalfPlane.volume_eq_lintegral]
  have hopen : IsOpen ((↑) '' U : Set ℂ) := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap U hU
  have hneC : ((↑) '' U : Set ℂ).Nonempty := hne.image _
  have hpos_lebesgue : (volume ((↑) '' U : Set ℂ)) ≠ 0 := hopen.measure_ne_zero volume hneC
  rw [MeasureTheory.lintegral_pos_iff_support (by fun_prop)]
  have hsub : ((↑) '' U : Set ℂ) ⊆ Function.support
      (fun z : ℂ ↦ (↑((1 / ‖z.im‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞)) := by
    rintro _ ⟨τ, _, rfl⟩
    simp only [Function.mem_support, ne_eq, ENNReal.coe_eq_zero, sq_eq_zero_iff,
      div_eq_zero_iff, one_ne_zero, false_or, nnNorm_eq_zero]
    exact τ.im_ne_zero
  have hmeas_supp : MeasurableSet (Function.support
      (fun z : ℂ ↦ (↑((1 / ‖z.im‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞))) :=
    measurableSet_support (by fun_prop)
  rw [Measure.restrict_apply hmeas_supp, Set.inter_eq_right.mpr hsub]
  exact pos_iff_ne_zero.mpr hpos_lebesgue

/-- The open fundamental domain `𝒟ᵒ` has strictly positive hyperbolic volume. -/
lemma volume_fdo_pos : 0 < (volume (𝒟ᵒ : Set ℍ) : ℝ≥0∞) :=
  volume_pos_of_isOpen_nonempty ModularGroup.isOpen_fdo ⟨_, two_mul_I_mem_fdo⟩

/-- The closed fundamental domain `𝒟` has strictly positive hyperbolic volume. -/
lemma volume_fd_pos : 0 < (volume (𝒟 : Set ℍ) : ℝ≥0∞) :=
  lt_of_lt_of_le volume_fdo_pos (measure_mono ModularGroup.fdo_subset_fd)

/-- The closed fundamental domain `𝒟` has finite hyperbolic volume (`≤ 2 / √3 < ∞`). -/
lemma volume_fd_lt_top : volume (𝒟 : Set ℍ) < ⊤ := by
  rw [UpperHalfPlane.volume_eq_lintegral]
  let S : Set ℂ := (Icc (-(1 / 2 : ℝ)) (1 / 2)) ×ℂ (Ici (Real.sqrt 3 / 2))
  have hsub : ((↑) '' 𝒟 : Set ℂ) ⊆ S := by
    rintro z ⟨τ, hτ, rfl⟩
    refine ⟨abs_le.mp hτ.2, ?_⟩
    show Real.sqrt 3 / 2 ≤ τ.im
    have h3 : (3 : ℝ) ≤ 4 * τ.im ^ 2 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
    have hsq : (Real.sqrt 3 / 2) ^ 2 ≤ τ.im ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      linarith
    have hmul : (Real.sqrt 3 / 2 - τ.im) * (Real.sqrt 3 / 2 + τ.im) ≤ 0 := by nlinarith
    have hpos : 0 < Real.sqrt 3 / 2 + τ.im := by linarith [τ.im_pos, Real.sqrt_nonneg 3]
    have hle0 : Real.sqrt 3 / 2 - τ.im ≤ 0 := nonpos_of_mul_nonpos_left hmul hpos
    linarith
  refine lt_of_le_of_lt (MeasureTheory.lintegral_mono_set hsub) ?_
  have hmp : MeasurePreserving Complex.measurableEquivRealProd volume volume :=
    Complex.volume_preserving_equiv_real_prod
  have hS_eq : S = Complex.measurableEquivRealProd ⁻¹'
      (Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Ici (Real.sqrt 3 / 2)) := rfl
  have hpull : ∫⁻ z : ℂ in S, (↑((1 / ‖z.im‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞) =
      ∫⁻ p : ℝ × ℝ in Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Ici (Real.sqrt 3 / 2),
        (↑((1 / ‖p.2‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [hS_eq]
    exact hmp.setLIntegral_comp_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding
      (fun p : ℝ × ℝ => (↑((1 / ‖p.2‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞)) _
  rw [hpull, Measure.volume_eq_prod, MeasureTheory.setLIntegral_prod _ (by fun_prop)]
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  have hy_lt : (∫⁻ y : ℝ in Ici (Real.sqrt 3 / 2), (↑((1 / ‖y‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞)) < ⊤ := by
    have hcongr : ∫⁻ y : ℝ in Ici (Real.sqrt 3 / 2), (↑((1 / ‖y‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞) =
        ∫⁻ y : ℝ in Ioi (Real.sqrt 3 / 2), ENNReal.ofReal (y ^ (-2 : ℝ)) := by
      rw [MeasureTheory.setLIntegral_congr Ioi_ae_eq_Ici.symm]
      refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      have hy_pos : 0 < y := lt_trans hsqrt_pos hy
      rw [ENNReal.ofReal_eq_coe_nnreal (Real.rpow_nonneg hy_pos.le _)]
      congr 1
      apply NNReal.coe_injective
      change ((1 / (‖y‖₊ : ℝ)) ^ 2 : ℝ) = y ^ (-2 : ℝ)
      rw [coe_nnNorm, Real.norm_of_nonneg hy_pos.le,
        show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two,
        one_div, inv_pow, sq]
    rw [hcongr]
    have hint : IntegrableOn (fun y : ℝ => y ^ (-2 : ℝ)) (Ioi (Real.sqrt 3 / 2)) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hsqrt_pos
    exact (MeasureTheory.hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi
      fun y hy => Real.rpow_nonneg (lt_trans hsqrt_pos hy).le _)).mp hint.hasFiniteIntegral
  change (∫⁻ _x : ℝ in Icc (-(1 / 2 : ℝ)) (1 / 2),
      ∫⁻ y : ℝ in Ici (Real.sqrt 3 / 2), (↑((1 / ‖y‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞)) < ⊤
  rw [MeasureTheory.lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
  exact ENNReal.mul_lt_top hy_lt ENNReal.ofReal_lt_top

/-- Vertical lines in `ℂ` have 2D Lebesgue measure zero. -/
private lemma volume_re_eq_zero (c : ℝ) : volume ({z : ℂ | z.re = c} : Set ℂ) = 0 := by
  have hmp : MeasurePreserving Complex.measurableEquivRealProd volume volume :=
    Complex.volume_preserving_equiv_real_prod
  have hpre : ({z : ℂ | z.re = c} : Set ℂ) =
      Complex.measurableEquivRealProd ⁻¹' ({c} ×ˢ Set.univ) := by
    ext z; simp
  rw [hpre, hmp.measure_preimage_emb Complex.measurableEquivRealProd.measurableEmbedding,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

/-- The boundary `𝒟 \ 𝒟ᵒ` of the fundamental domain has hyperbolic measure zero. -/
lemma volume_fd_diff_fdo : volume ((𝒟 \ 𝒟ᵒ : Set ℍ)) = 0 := by
  rw [UpperHalfPlane.volume_eq_lintegral]
  have hsub : ((↑) '' (𝒟 \ 𝒟ᵒ) : Set ℂ) ⊆
      ({z : ℂ | z.re = 1 / 2} ∪ {z : ℂ | z.re = -(1 / 2)}) ∪ Metric.sphere (0 : ℂ) 1 := by
    rintro z ⟨τ, ⟨hτ_fd, hτ_not_fdo⟩, rfl⟩
    by_cases hnorm : 1 < Complex.normSq (τ : ℂ)
    · left
      have hre_ge : 1 / 2 ≤ |τ.re| := by
        by_contra hlt
        exact hτ_not_fdo ⟨hnorm, lt_of_not_ge hlt⟩
      have hre_eq : |τ.re| = 1 / 2 := le_antisymm hτ_fd.2 hre_ge
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mp hre_eq with h1 | h2
      · exact Or.inl h1
      · exact Or.inr h2
    · right
      have hnorm_eq : Complex.normSq (τ : ℂ) = 1 :=
        le_antisymm (le_of_not_gt hnorm) hτ_fd.1
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖(τ : ℂ)‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq, hnorm_eq]
      nlinarith [norm_nonneg (τ : ℂ)]
  have hvol0 : volume ((↑) '' (𝒟 \ 𝒟ᵒ) : Set ℂ) = 0 := by
    refine measure_mono_null hsub ?_
    refine measure_union_null (measure_union_null (volume_re_eq_zero _) (volume_re_eq_zero _)) ?_
    exact MeasureTheory.Measure.addHaar_sphere volume (0 : ℂ) 1
  exact MeasureTheory.setLIntegral_measure_zero _ _ hvol0

/-! ## 2. `PSL(2, ℤ)` and Fundamental Domains for Finite-Index Subgroups -/

/-- `-1` lies in the center of `SL(2, ℤ)`, so `Subgroup.zpowers (-1)` is normal. -/
instance instNormalZpowersNegOne : (Subgroup.zpowers (-1 : SL(2, ℤ))).Normal := by
  constructor
  intro g hg h
  rw [Subgroup.mem_zpowers_iff] at hg ⊢
  rcases hg with ⟨k, rfl⟩
  refine ⟨k, ?_⟩
  have hcomm : h * (-1 : SL(2, ℤ)) = (-1 : SL(2, ℤ)) * h := by simp
  have hpow : h * (-1 : SL(2, ℤ)) ^ k = (-1 : SL(2, ℤ)) ^ k * h :=
    Commute.zpow_right hcomm k
  rw [hpow, mul_inv_cancel_right]

/-- The projective modular group `PSL(2, ℤ) = SL(2, ℤ) / {±1}`. -/
abbrev PSL2Z : Type := SL(2, ℤ) ⧸ Subgroup.zpowers (-1 : SL(2, ℤ))

/-- The quotient homomorphism `SL(2, ℤ) →* PSL(2, ℤ)`. -/
def toPSL2Z : SL(2, ℤ) →* PSL2Z :=
  QuotientGroup.mk' (Subgroup.zpowers (-1 : SL(2, ℤ)))

/-- Action of `PSL(2, ℤ)` on the upper half-plane `ℍ` (well-defined since `-1` acts trivially). -/
noncomputable instance instMulActionPSL2Z : MulAction PSL2Z ℍ where
  smul q τ := Quotient.liftOn' q (fun g : SL(2, ℤ) => g • τ) fun g₁ g₂ h => by
    rw [QuotientGroup.leftRel_apply, Subgroup.mem_zpowers_iff] at h
    rcases h with ⟨k, hk⟩
    have hg2 : g₂ = g₁ * (-1 : SL(2, ℤ)) ^ k := by
      rw [← mul_inv_cancel_left g₁ g₂, ← hk]
    rw [hg2, mul_smul]
    congr 1
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have : (-1 : SL(2, ℤ)) ^ (m + m) = 1 := by rw [← two_mul, zpow_mul]; norm_num
      simp [this]
    · have : (-1 : SL(2, ℤ)) ^ (2 * m + 1) = -1 := by rw [zpow_add, zpow_mul]; norm_num
      rw [this]
      exact (UpperHalfPlane.neg_smul (g := (1 : GL (Fin 2) ℝ)) (z := τ)).trans (one_smul _ _) |>.symm
  one_smul τ := by
    change (1 : SL(2, ℤ)) • τ = τ
    exact one_smul _ _
  mul_smul q₁ q₂ τ := by
    induction q₁ using QuotientGroup.induction_on with
    | H g₁ =>
      induction q₂ using QuotientGroup.induction_on with
      | H g₂ =>
        change (g₁ * g₂) • τ = g₁ • (g₂ • τ)
        exact mul_smul g₁ g₂ τ

@[simp]
lemma toPSL2Z_smul (g : SL(2, ℤ)) (τ : ℍ) : toPSL2Z g • τ = g • τ := rfl

instance instSMulInvariantMeasurePSL2Z : SMulInvariantMeasure PSL2Z ℍ volume where
  measure_preimage_smul q s hs := by
    induction q using QuotientGroup.induction_on with
    | H g =>
      change volume (((g : GL (Fin 2) ℝ) • ·) ⁻¹' s) = volume s
      exact SMulInvariantMeasure.measure_preimage_smul (g : GL (Fin 2) ℝ) hs

instance instMeasurableConstSMulPSL2Z : MeasurableConstSMul PSL2Z ℍ where
  measurable_const_smul q := by
    induction q using QuotientGroup.induction_on with
    | H g =>
      change Measurable (fun τ : ℍ => (g : GL (Fin 2) ℝ) • τ)
      exact (continuous_const_smul (g : GL (Fin 2) ℝ)).measurable

/-- The standard fundamental domain `𝒟` is a `MeasureTheory.IsFundamentalDomain` for `PSL(2, ℤ)`
acting on `(ℍ, volume)`. -/
theorem isFundamentalDomain_fd : IsFundamentalDomain PSL2Z (𝒟 : Set ℍ) volume where
  nullMeasurableSet := measurableSet_fd.nullMeasurableSet
  ae_covers := by
    refine Filter.Eventually.of_forall fun τ => ?_
    obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd τ
    exact ⟨toPSL2Z g, hg⟩
  aedisjoint := by
    intro q₁ q₂ hne
    induction q₁ using QuotientGroup.induction_on with
    | H g₁ =>
      induction q₂ using QuotientGroup.induction_on with
      | H g₂ =>
        change volume ((toPSL2Z g₁ • 𝒟) ∩ (toPSL2Z g₂ • 𝒟) : Set ℍ) = 0
        have hsub : ((toPSL2Z g₁ • 𝒟) ∩ (toPSL2Z g₂ • 𝒟) : Set ℍ) ⊆
            (toPSL2Z g₁ • (𝒟 \ 𝒟ᵒ)) ∪ (toPSL2Z g₂ • (𝒟 \ 𝒟ᵒ)) := by
          intro τ ⟨h1, h2⟩
          rcases h1 with ⟨z₁, hz₁, rfl⟩
          rcases h2 with ⟨z₂, hz₂, hzeq⟩
          by_cases hz₁o : z₁ ∈ 𝒟ᵒ
          · exfalso
            have hrel : (g₂⁻¹ * g₁) • z₁ ∈ 𝒟 := by
              have h1' : g₁ • z₁ = g₂ • z₂ := by simpa [toPSL2Z_smul] using hzeq.symm
              have : (g₂⁻¹ * g₁) • z₁ = z₂ := by rw [mul_smul, h1', inv_smul_smul]
              rwa [this]
            have hor := ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fd hz₁o hrel
            apply hne
            rw [QuotientGroup.eq, ← inv_mem_iff]
            have hinv : (g₁⁻¹ * g₂)⁻¹ = g₂⁻¹ * g₁ := by group
            rw [hinv]
            rcases hor with h1 | hneg
            · rw [h1]; exact one_mem _
            · rw [hneg]; exact Subgroup.mem_zpowers _
          · left
            exact ⟨z₁, ⟨hz₁, hz₁o⟩, rfl⟩
        refine measure_mono_null hsub (measure_union_null ?_ ?_)
        · rw [MeasureTheory.measure_smul]; exact volume_fd_diff_fdo
        · rw [MeasureTheory.measure_smul]; exact volume_fd_diff_fdo

/-- The image of `Γ ≤ SL(2, ℤ)` inside `PSL(2, ℤ)`. -/
def pslSubgroup (Γ : Subgroup SL(2, ℤ)) : Subgroup PSL2Z :=
  Γ.map toPSL2Z

instance instFiniteIndexPslSubgroup (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] :
    (pslSubgroup Γ).FiniteIndex := by
  have hfin : Finite (PSL2Z ⧸ pslSubgroup Γ) := by
    let f : SL(2, ℤ) ⧸ Γ → PSL2Z ⧸ pslSubgroup Γ :=
      Quotient.map' toPSL2Z fun a b hab => by
        rw [QuotientGroup.leftRel_apply] at hab ⊢
        rw [← map_inv, ← map_mul]
        exact ⟨a⁻¹ * b, hab, rfl⟩
    have hf : Function.Surjective f := by
      intro q
      induction q using QuotientGroup.induction_on with
      | H p =>
        induction p using QuotientGroup.induction_on with
        | H g => exact ⟨⟦g⟧, rfl⟩
    exact Finite.of_surjective f hf
  exact ⟨Nat.card_pos.ne'⟩

/-- The `PSL(2, ℤ)` index `[PSL(2, ℤ) : Γ̄]`. -/
noncomputable def pslIndex (Γ : Subgroup SL(2, ℤ)) : ℕ :=
  (pslSubgroup Γ).index

/-- For any subgroup `Γ ≤ SL(2, ℤ)` containing `-1` (such as `Gamma0 q`), `pslIndex Γ = Γ.index`. -/
lemma pslIndex_eq_index_of_neg_one_mem {Γ : Subgroup SL(2, ℤ)} (hneg : (-1 : SL(2, ℤ)) ∈ Γ) :
    pslIndex Γ = Γ.index := by
  unfold pslIndex pslSubgroup
  have hker : toPSL2Z.ker ≤ Γ := by
    intro g hg
    rw [MonoidHom.mem_ker, toPSL2Z, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
      Subgroup.mem_zpowers_iff] at hg
    rcases hg with ⟨k, rfl⟩
    exact zpow_mem hneg k
  have hbij : Function.Bijective
      (Quotient.map' toPSL2Z (fun a b hab => by
        rw [QuotientGroup.leftRel_apply] at hab ⊢
        rw [← map_inv, ← map_mul]
        exact ⟨a⁻¹ * b, hab, rfl⟩) : SL(2, ℤ) ⧸ Γ → PSL2Z ⧸ Γ.map toPSL2Z) := by
    constructor
    · intro x y hxy
      induction x using QuotientGroup.induction_on with
      | H a =>
        induction y using QuotientGroup.induction_on with
        | H b =>
          change (⟦toPSL2Z a⟧ : PSL2Z ⧸ Γ.map toPSL2Z) = ⟦toPSL2Z b⟧ at hxy
          rw [QuotientGroup.eq, ← map_inv, ← map_mul] at hxy
          rcases hxy with ⟨γ, hγ, hγeq⟩
          rw [QuotientGroup.eq]
          have hker_mem : γ⁻¹ * (a⁻¹ * b) ∈ toPSL2Z.ker := by
            rw [MonoidHom.mem_ker, map_mul, map_inv, hγeq, inv_mul_cancel]
          have hmul : γ * (γ⁻¹ * (a⁻¹ * b)) ∈ Γ := mul_mem hγ (hker hker_mem)
          simpa using hmul
    · intro q
      induction q using QuotientGroup.induction_on with
      | H p =>
        induction p using QuotientGroup.induction_on with
        | H g => exact ⟨⟦g⟧, rfl⟩
  rw [Subgroup.index_eq_card, Subgroup.index_eq_card]
  exact (Nat.card_congr (Equiv.ofBijective _ hbij)).symm

lemma pslIndex_gamma0 (q : ℕ) : pslIndex (Gamma0 q) = (Gamma0 q).index := by
  refine pslIndex_eq_index_of_neg_one_mem ?_
  rw [Gamma0_mem]
  simp

/-- Explicit fundamental domain `⋃ q : PSL2Z ⧸ H, (q.out)⁻¹ • 𝒟` for a finite-index `H ≤ PSL(2, ℤ)`. -/
noncomputable def subgroupFD (H : Subgroup PSL2Z) : Set ℍ :=
  ⋃ q : PSL2Z ⧸ H, (Quotient.out q)⁻¹ • (𝒟 : Set ℍ)

lemma measurableSet_subgroupFD (H : Subgroup PSL2Z) [H.FiniteIndex] :
    MeasurableSet (subgroupFD H) := by
  have : Countable (PSL2Z ⧸ H) := Finite.to_countable
  refine MeasurableSet.iUnion fun q => ?_
  have heq : (Quotient.out q)⁻¹ • (𝒟 : Set ℍ) = (fun τ : ℍ => Quotient.out q • τ) ⁻¹' 𝒟 := by
    ext τ
    simp [Set.mem_smul_set_iff_inv_smul_mem]
  rw [heq]
  exact measurableSet_fd.preimage (measurable_const_smul _)

/-- For any finite-index subgroup `H ≤ PSL(2, ℤ)`, `subgroupFD H` is a fundamental domain for `H`
acting on `(ℍ, volume)`. -/
theorem isFundamentalDomain_subgroupFD (H : Subgroup PSL2Z) [H.FiniteIndex] :
    IsFundamentalDomain H (subgroupFD H) volume := by
  let _ : Fintype (PSL2Z ⧸ H) := Subgroup.fintypeQuotientOfFiniteIndex
  refine ⟨(measurableSet_subgroupFD H).nullMeasurableSet, ?_, ?_⟩
  · filter_upwards [isFundamentalDomain_fd.ae_covers] with τ hτ
    rcases hτ with ⟨g, hg⟩
    let q : PSL2Z ⧸ H := ⟦g⟧
    have hrel : (Quotient.out q)⁻¹ * g ∈ H :=
      QuotientGroup.leftRel_apply.mp (Quotient.exact (Quotient.out_eq q))
    let k : H := ⟨(Quotient.out q)⁻¹ * g, hrel⟩
    refine ⟨k, Set.mem_iUnion.mpr ⟨q, ?_⟩⟩
    refine ⟨g • τ, hg, ?_⟩
    change (Quotient.out q)⁻¹ • (g • τ) = (k : PSL2Z) • τ
    rw [← mul_smul]
  · intro h₁ h₂ hne
    change volume (((h₁ : PSL2Z) • subgroupFD H) ∩ ((h₂ : PSL2Z) • subgroupFD H) : Set ℍ) = 0
    have hsub : (((h₁ : PSL2Z) • subgroupFD H) ∩ ((h₂ : PSL2Z) • subgroupFD H) : Set ℍ) ⊆
        ⋃ (p : (PSL2Z ⧸ H) × (PSL2Z ⧸ H)),
          (((h₁ : PSL2Z) * (Quotient.out p.1)⁻¹) • 𝒟) ∩
            (((h₂ : PSL2Z) * (Quotient.out p.2)⁻¹) • 𝒟) := by
      rintro τ ⟨⟨x₁, hx₁, hx₁eq⟩, ⟨x₂, hx₂, hx₂eq⟩⟩
      rcases Set.mem_iUnion.mp hx₁ with ⟨q₁, hq₁⟩
      rcases Set.mem_iUnion.mp hx₂ with ⟨q₂, hq₂⟩
      refine Set.mem_iUnion.mpr ⟨(q₁, q₂), ?_, ?_⟩
      · rcases hq₁ with ⟨z₁, hz₁, rfl⟩
        exact ⟨z₁, hz₁, by simpa [mul_smul] using hx₁eq⟩
      · rcases hq₂ with ⟨z₂, hz₂, rfl⟩
        exact ⟨z₂, hz₂, by simpa [mul_smul] using hx₂eq⟩
    refine measure_mono_null hsub (measure_iUnion_null fun ⟨q₁, q₂⟩ => ?_)
    have hne_elt : (h₁ : PSL2Z) * (Quotient.out q₁)⁻¹ ≠ (h₂ : PSL2Z) * (Quotient.out q₂)⁻¹ := by
      intro heq
      have hqeq : q₁ = q₂ := by
        rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂, QuotientGroup.eq]
        have : (Quotient.out q₁)⁻¹ * Quotient.out q₂ = (h₁ : PSL2Z)⁻¹ * (h₂ : PSL2Z) := by
          calc (Quotient.out q₁)⁻¹ * Quotient.out q₂
              = (h₁ : PSL2Z)⁻¹ * ((h₁ : PSL2Z) * (Quotient.out q₁)⁻¹) * Quotient.out q₂ := by group
            _ = (h₁ : PSL2Z)⁻¹ * ((h₂ : PSL2Z) * (Quotient.out q₂)⁻¹) * Quotient.out q₂ := by rw [heq]
            _ = (h₁ : PSL2Z)⁻¹ * (h₂ : PSL2Z) := by group
        rw [this]
        exact mul_mem (inv_mem h₁.2) h₂.2
      subst hqeq
      apply hne
      ext
      exact mul_right_cancel heq
    exact isFundamentalDomain_fd.aedisjoint hne_elt

/-- The volume of `subgroupFD H` equals `H.index * volume 𝒟`. -/
lemma volume_subgroupFD (H : Subgroup PSL2Z) [H.FiniteIndex] :
    volume (subgroupFD H) = (H.index : ℝ≥0∞) * volume (𝒟 : Set ℍ) := by
  let _ : Fintype (PSL2Z ⧸ H) := Subgroup.fintypeQuotientOfFiniteIndex
  have hpw : Pairwise (Function.onFun (AEDisjoint volume) fun q : PSL2Z ⧸ H =>
      (Quotient.out q)⁻¹ • (𝒟 : Set ℍ)) := by
    intro q₁ q₂ hne
    exact isFundamentalDomain_fd.aedisjoint fun heq =>
      hne (by rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂, inv_injective heq])
  have hmeas : ∀ q : PSL2Z ⧸ H, NullMeasurableSet ((Quotient.out q)⁻¹ • (𝒟 : Set ℍ)) volume := by
    intro q
    have heq : (Quotient.out q)⁻¹ • (𝒟 : Set ℍ) = (fun τ : ℍ => Quotient.out q • τ) ⁻¹' 𝒟 := by
      ext τ; simp [Set.mem_smul_set_iff_inv_smul_mem]
    rw [heq]
    exact (measurableSet_fd.preimage (measurable_const_smul _)).nullMeasurableSet
  rw [subgroupFD, measure_iUnion₀ hpw hmeas, tsum_fintype]
  simp only [MeasureTheory.measure_smul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  rw [← Nat.card_eq_fintype_card, Subgroup.index_eq_card]

/-- Concrete non-vacuity witness: `𝒟` has finite positive hyperbolic volume, `𝒟 \ 𝒟ᵒ` has
measure zero, and `pslIndex (Gamma0 1) = (Gamma0 1).index`. -/
example :
    0 < volume (𝒟 : Set ℍ) ∧ volume (𝒟 : Set ℍ) < ⊤ ∧
      volume ((𝒟 \ 𝒟ᵒ : Set ℍ)) = 0 ∧ pslIndex (Gamma0 1) = (Gamma0 1).index :=
  ⟨volume_fd_pos, volume_fd_lt_top, volume_fd_diff_fdo, pslIndex_gamma0 1⟩

end Foundations.LibGL2
