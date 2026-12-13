/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-GL2` :
Rankin–Selberg / fundamental-domain unfolding of the holomorphic Poincaré series `P_{m,χ}` onto
the vertical strip `S_∞ = [0, 1) × (0, ∞)` and proof of the exact Petersson reproducing identity:
`[SL(2,ℤ) : Γ₀(q)] · ⟨P_{m,χ}, f⟩_norm = ((k - 2)! / (4π m)^(k - 1)) · a_m(f)`.
-/
import Foundations.LibGL2.BesselIntegral
import Foundations.LibGL2.HeckeOperators
import Foundations.LibGL2.PoincareSeries

set_option autoImplicit false

namespace Foundations.LibGL2

open MeasureTheory Complex UpperHalfPlane ModularForm ModularGroup CongruenceSubgroup
open Matrix.SpecialLinearGroup Filter Set FormalMath.ModularForms
open scoped MatrixGroups Modular ModularForm Topology ENNReal NNReal Real ComplexConjugate
open scoped BigOperators Pointwise

/-! ## 1. `pslGammaInf`, Strip Fundamental Domain `stripInf` & Unfolded Domain `unfoldedFD` -/

/-- The parabolic subgroup `Γ̄_∞ = ⟨T⟩ ≤ PSL(2, ℤ)`. -/
def pslGammaInf : Subgroup PSL2Z :=
  Subgroup.zpowers (toPSL2Z ModularGroup.T)

lemma mem_pslGammaInf_iff (g : PSL2Z) :
    g ∈ pslGammaInf ↔ ∃ n : ℤ, g = toPSL2Z (ModularGroup.T ^ n) := by
  simp only [pslGammaInf, Subgroup.mem_zpowers_iff, map_zpow, eq_comm]

instance : Countable pslGammaInf := by
  refine Function.Surjective.countable (f := fun n : ℤ =>
    (⟨toPSL2Z (ModularGroup.T ^ n), (mem_pslGammaInf_iff _).mpr ⟨n, rfl⟩⟩ : pslGammaInf)) ?_
  intro g; obtain ⟨n, hn⟩ := (mem_pslGammaInf_iff g.1).mp g.2
  exact ⟨n, Subtype.ext hn.symm⟩

lemma pslGammaInf_le_pslGamma0 (q : ℕ) : pslGammaInf ≤ pslSubgroup (Gamma0 q) := by
  intro g hg
  obtain ⟨n, rfl⟩ := (mem_pslGammaInf_iff g).mp hg
  refine ⟨ModularGroup.T ^ n, ?_, rfl⟩
  change ModularGroup.T ^ n ∈ Gamma0 q
  rw [Gamma0_mem]; simp [ModularGroup.coe_T_zpow]

/-- Uniqueness of the `Γ̄_∞ \ Γ̄₀(q)` factorization `g = h * toPSL2Z (poincareRep r)`. -/
lemma pslGamma0_factor_unique {q : ℕ} {h₁ h₂ : pslGammaInf} {r₁ r₂ : PoincareBottomRow q}
    (heq : (h₁ : PSL2Z) * toPSL2Z (poincareRep r₁) = (h₂ : PSL2Z) * toPSL2Z (poincareRep r₂)) :
    h₁ = h₂ ∧ r₁ = r₂ := by
  obtain ⟨n₁, hn₁⟩ := (mem_pslGammaInf_iff h₁.1).mp h₁.2
  obtain ⟨n₂, hn₂⟩ := (mem_pslGammaInf_iff h₂.1).mp h₂.2
  have heq' : toPSL2Z (ModularGroup.T ^ n₁ * poincareRep r₁) =
      toPSL2Z (ModularGroup.T ^ n₂ * poincareRep r₂) := by
    simpa only [hn₁, hn₂, map_mul] using heq
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (QuotientGroup.eq.mp heq')
  have hsign : ((-1 : SL(2, ℤ)) ^ m) = 1 ∨ ((-1 : SL(2, ℤ)) ^ m) = -1 := by
    rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left; rw [← two_mul, zpow_mul]; simp
    · right; rw [zpow_add, zpow_one, zpow_mul]; simp
  have hprod : ModularGroup.T ^ n₂ * poincareRep r₂ =
      ((-1 : SL(2, ℤ)) ^ m) * (ModularGroup.T ^ n₁ * poincareRep r₁) := by
    have hcomm : ∀ g : SL(2, ℤ), g * ((-1 : SL(2, ℤ)) ^ m) = ((-1 : SL(2, ℤ)) ^ m) * g := fun g => by
      rcases hsign with h | h <;> simp [h]
    simpa [← mul_assoc, hcomm] using
      (congrArg ((ModularGroup.T ^ n₁ * poincareRep r₁) * ·) hm).symm
  have hT_mem : ∀ (n : ℤ) (r : PoincareBottomRow q), ModularGroup.T ^ n * poincareRep r ∈ Gamma0 q :=
    fun n r => mul_mem (by rw [Gamma0_mem]; simp [ModularGroup.coe_T_zpow]) (poincareRep_mem_gamma0 r)
  have hr : r₁ = r₂ := by
    have h2 : bottomRowOf (ModularGroup.T ^ n₂ * poincareRep r₂) (hT_mem n₂ r₂) = r₂ := by
      rw [bottomRowOf_T_zpow_mul n₂ (poincareRep_mem_gamma0 r₂) (hT_mem n₂ r₂), bottomRowOf_poincareRep]
    have h1 : bottomRowOf (ModularGroup.T ^ n₁ * poincareRep r₁) (hT_mem n₁ r₁) = r₁ := by
      rw [bottomRowOf_T_zpow_mul n₁ (poincareRep_mem_gamma0 r₁) (hT_mem n₁ r₁), bottomRowOf_poincareRep]
    rcases hsign with h | h
    · rw [h, one_mul] at hprod
      have hb : bottomRowOf (ModularGroup.T ^ n₂ * poincareRep r₂) (hT_mem n₂ r₂) =
          bottomRowOf (ModularGroup.T ^ n₁ * poincareRep r₁) (hT_mem n₁ r₁) := by simp only [hprod]
      exact (h1.symm.trans hb.symm).trans h2
    · rw [h] at hprod
      have hneg_mem : (-1 : SL(2, ℤ)) * (ModularGroup.T ^ n₁ * poincareRep r₁) ∈ Gamma0 q :=
        hprod ▸ hT_mem n₂ r₂
      have hb : bottomRowOf (ModularGroup.T ^ n₂ * poincareRep r₂) (hT_mem n₂ r₂) =
          bottomRowOf ((-1 : SL(2, ℤ)) * (ModularGroup.T ^ n₁ * poincareRep r₁)) hneg_mem := by
        simp only [hprod]
      rw [bottomRowOf_neg_one_mul (hT_mem n₁ r₁) hneg_mem, h1, h2] at hb
      exact hb.symm
  subst hr
  exact ⟨Subtype.ext (mul_right_cancel heq), rfl⟩

/-- Existence of the `Γ̄_∞ \ Γ̄₀(q)` factorization for every `g ∈ pslSubgroup (Gamma0 q)`. -/
lemma pslGamma0_factor_exists {q : ℕ} (g : pslSubgroup (Gamma0 q)) :
    ∃ (h : pslGammaInf) (r : PoincareBottomRow q),
      (g : PSL2Z) = (h : PSL2Z) * toPSL2Z (poincareRep r) := by
  obtain ⟨γ, hγ, hγ_eq⟩ := g.2
  obtain ⟨s, n, hfac⟩ := eq_sign_T_zpow_mul_poincareRep γ hγ
  refine ⟨⟨toPSL2Z (ModularGroup.T ^ n), (mem_pslGammaInf_iff _).mpr ⟨n, rfl⟩⟩, bottomRowOf γ hγ, ?_⟩
  have hstep : toPSL2Z γ = toPSL2Z (if s then (1 : SL(2, ℤ)) else (-1 : SL(2, ℤ))) *
      toPSL2Z (ModularGroup.T ^ n) * toPSL2Z (poincareRep (bottomRowOf γ hγ)) := by
    rw [← map_mul, ← map_mul]; exact congrArg toPSL2Z hfac
  have hs1 : toPSL2Z (if s then (1 : SL(2, ℤ)) else (-1 : SL(2, ℤ))) = 1 := by
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte]
      show (QuotientGroup.mk (-1 : SL(2, ℤ)) : PSL2Z) = 1
      exact (QuotientGroup.eq_one_iff (-1 : SL(2, ℤ))).mpr (Subgroup.mem_zpowers (-1 : SL(2, ℤ)))
    · simp
  rw [← hγ_eq, hstep, hs1, one_mul]

/-- The standard vertical strip `S_∞ = {z ∈ ℍ | 0 ≤ Re z < 1}` for `Γ̄_∞ = ⟨T⟩`. -/
def stripInf : Set ℍ := {z : ℍ | 0 ≤ z.re ∧ z.re < 1}

lemma measurableSet_stripInf : MeasurableSet stripInf :=
  measurableSet_Ico.preimage (Complex.continuous_re.comp UpperHalfPlane.continuous_coe).measurable

/-- `stripInf = [0, 1) × (0, ∞)` is a fundamental domain for `pslGammaInf` on `(ℍ, volume)`. -/
theorem isFundamentalDomain_stripInf :
    IsFundamentalDomain pslGammaInf stripInf volume := by
  refine ⟨measurableSet_stripInf.nullMeasurableSet, ?_, ?_⟩
  · refine Filter.Eventually.of_forall fun z => ?_
    let n : ℤ := -⌊z.re⌋
    refine ⟨⟨toPSL2Z (ModularGroup.T ^ n), (mem_pslGammaInf_iff _).mpr ⟨n, rfl⟩⟩, ?_⟩
    change 0 ≤ (toPSL2Z (ModularGroup.T ^ n) • z).re ∧ (toPSL2Z (ModularGroup.T ^ n) • z).re < 1
    rw [toPSL2Z_smul, UpperHalfPlane.modular_T_zpow_smul]
    have hre : ((n : ℝ) +ᵥ z : ℍ).re = Int.fract z.re := by
      rw [UpperHalfPlane.re, UpperHalfPlane.coe_vadd]
      simp only [Complex.add_re, Complex.ofReal_re, n, Int.cast_neg, Int.fract]
      change -↑⌊z.re⌋ + z.re = z.re - ↑⌊z.re⌋; ring
    rw [hre]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  · intro g₁ g₂ hne
    refine Disjoint.aedisjoint (Set.disjoint_left.mpr fun w hw₁ hw₂ => hne ?_)
    obtain ⟨z₁, hz₁, rfl⟩ := Set.mem_smul_set.mp hw₁
    obtain ⟨z₂, hz₂, heq⟩ := Set.mem_smul_set.mp hw₂
    obtain ⟨n₁, hn₁⟩ := (mem_pslGammaInf_iff g₁.1).mp g₁.2
    obtain ⟨n₂, hn₂⟩ := (mem_pslGammaInf_iff g₂.1).mp g₂.2
    have hre_eq : (n₁ : ℝ) + z₁.re = (n₂ : ℝ) + z₂.re := by
      have h := congrArg (fun u : ℍ => (u : ℂ).re) heq
      change ((g₂.1 • z₂ : ℍ) : ℂ).re = ((g₁.1 • z₁ : ℍ) : ℂ).re at h
      rw [hn₁, hn₂, toPSL2Z_smul, toPSL2Z_smul, UpperHalfPlane.modular_T_zpow_smul,
        UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_vadd] at h
      simp only [Complex.add_re, Complex.ofReal_re] at h
      exact h.symm
    have hn_eq : n₁ = n₂ := by
      have h1 : n₁ < n₂ + 1 := by exact_mod_cast (by linarith [hz₁.1, hz₂.2] : (n₁ : ℝ) < (n₂ : ℝ) + 1)
      have h2 : n₂ < n₁ + 1 := by exact_mod_cast (by linarith [hz₂.1, hz₁.2] : (n₂ : ℝ) < (n₁ : ℝ) + 1)
      omega
    exact Subtype.ext (by rw [hn₁, hn₂, hn_eq])

/-- The unfolded union `⋃_{r ∈ Γ̄_∞ \ Γ̄₀(q)} γ_r • subgroupFD (pslSubgroup (Gamma0 q))`. -/
noncomputable def unfoldedFD (q : ℕ) : Set ℍ :=
  ⋃ r : PoincareBottomRow q, toPSL2Z (poincareRep r) • subgroupFD (pslSubgroup (Gamma0 q))

private lemma subgroup_smul_set_eq {G : Type*} [Group G] {H : Subgroup G} {α : Type*}
    [MulAction G α] (g : H) (s : Set α) : g • s = g.1 • s := rfl

lemma pairwise_aedisjoint_unfoldedFD (q : ℕ) [NeZero q] :
    Pairwise (Function.onFun (AEDisjoint volume) fun r : PoincareBottomRow q =>
      toPSL2Z (poincareRep r) • subgroupFD (pslSubgroup (Gamma0 q))) := by
  intro r₁ r₂ hne
  let H := pslSubgroup (Gamma0 q)
  let γ₁ : H := ⟨toPSL2Z (poincareRep r₁), ⟨_, poincareRep_mem_gamma0 r₁, rfl⟩⟩
  let γ₂ : H := ⟨toPSL2Z (poincareRep r₂), ⟨_, poincareRep_mem_gamma0 r₂, rfl⟩⟩
  have hγ_ne : γ₁ ≠ γ₂ := fun h => hne (pslGamma0_factor_unique
    (h₁ := 1) (h₂ := 1) (by simpa [γ₁, γ₂] using congrArg Subtype.val h)).2
  have hdisj := (isFundamentalDomain_subgroupFD H).aedisjoint hγ_ne
  dsimp only [Function.onFun] at hdisj
  rwa [subgroup_smul_set_eq γ₁, subgroup_smul_set_eq γ₂] at hdisj

/-- `unfoldedFD q` is a fundamental domain for `pslGammaInf` on `(ℍ, volume)`. -/
theorem isFundamentalDomain_unfoldedFD (q : ℕ) [NeZero q] :
    IsFundamentalDomain pslGammaInf (unfoldedFD q) volume := by
  let H := pslSubgroup (Gamma0 q)
  have hmeas_piece : ∀ r : PoincareBottomRow q,
      MeasurableSet (toPSL2Z (poincareRep r) • subgroupFD H) := fun r => by
    have heq : toPSL2Z (poincareRep r) • subgroupFD H =
        (fun τ : ℍ => (toPSL2Z (poincareRep r))⁻¹ • τ) ⁻¹' subgroupFD H := by
      ext τ; simp [Set.mem_smul_set_iff_inv_smul_mem]
    rw [heq]
    exact (measurableSet_subgroupFD H).preimage (measurable_const_smul _)
  refine ⟨(MeasurableSet.iUnion hmeas_piece).nullMeasurableSet, ?_, ?_⟩
  · filter_upwards [(isFundamentalDomain_subgroupFD H).ae_covers] with w ⟨g, hg⟩
    obtain ⟨h, r, hfac⟩ := pslGamma0_factor_exists g⁻¹
    refine ⟨h⁻¹, Set.mem_iUnion.mpr ⟨r, ?_⟩⟩
    change h.1⁻¹ • w ∈ toPSL2Z (poincareRep r) • subgroupFD H
    rw [Set.mem_smul_set_iff_inv_smul_mem, ← mul_smul,
      show (toPSL2Z (poincareRep r))⁻¹ * h.1⁻¹ = g.1 by
        rw [← mul_inv_rev, ← hfac]; exact inv_inv g.1]
    exact hg
  · intro h₁ h₂ hne
    show volume ((h₁.1 • unfoldedFD q) ∩ (h₂.1 • unfoldedFD q)) = 0
    have hsub : (h₁.1 • unfoldedFD q) ∩ (h₂.1 • unfoldedFD q) ⊆
        ⋃ p : PoincareBottomRow q × PoincareBottomRow q,
          ((h₁.1 * toPSL2Z (poincareRep p.1)) • subgroupFD H) ∩
            ((h₂.1 * toPSL2Z (poincareRep p.2)) • subgroupFD H) := by
      intro w ⟨hw₁, hw₂⟩
      rw [unfoldedFD, Set.smul_set_iUnion, Set.mem_iUnion] at hw₁ hw₂
      obtain ⟨r₁, hr₁⟩ := hw₁; obtain ⟨r₂, hr₂⟩ := hw₂
      exact Set.mem_iUnion.mpr ⟨(r₁, r₂), by simpa [mul_smul] using And.intro hr₁ hr₂⟩
    refine measure_mono_null hsub (measure_iUnion_null fun p => ?_)
    let g₁ : H :=
      ⟨h₁.1 * toPSL2Z (poincareRep p.1), mul_mem (pslGammaInf_le_pslGamma0 q h₁.2) ⟨_, poincareRep_mem_gamma0 p.1, rfl⟩⟩
    let g₂ : H :=
      ⟨h₂.1 * toPSL2Z (poincareRep p.2), mul_mem (pslGammaInf_le_pslGamma0 q h₂.2) ⟨_, poincareRep_mem_gamma0 p.2, rfl⟩⟩
    have hg_ne : g₁ ≠ g₂ := fun h => hne (pslGamma0_factor_unique (congrArg Subtype.val h)).1
    have hdisj := (isFundamentalDomain_subgroupFD H).aedisjoint hg_ne
    dsimp only [Function.onFun] at hdisj
    rwa [subgroup_smul_set_eq g₁, subgroup_smul_set_eq g₂] at hdisj

/-! ## 2. Hyperbolic Strip Integration & Fubini on `stripInf = [0, 1) × (0, ∞)` -/

private lemma measurable_uhp_density :
    Measurable (fun z : ℍ => ((1 / NNReal.mk z.im z.im_pos.le) ^ 2 : ℝ≥0)) := by
  have him_cont : Continuous (fun z : ℍ => NNReal.mk z.im z.im_pos.le) :=
    Continuous.subtype_mk UpperHalfPlane.continuous_im _
  have him_ne : ∀ z : ℍ, NNReal.mk z.im z.im_pos.le ≠ 0 := fun z h =>
    z.im_pos.ne' (congrArg Subtype.val h)
  exact ((continuous_const.div him_cont him_ne).pow 2).measurable

private lemma coe_image_stripInf :
    UpperHalfPlane.coe '' stripInf =
      Complex.measurableEquivRealProd.symm '' (Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) := by
  ext w; constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨(z.re, z.im), ⟨hz, z.im_pos⟩, Complex.ext rfl rfl⟩
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩; exact ⟨⟨Complex.measurableEquivRealProd.symm (x, y), hy⟩, hx, rfl⟩

private lemma mp_uhp_coe : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
    (volume.restrict (.range UpperHalfPlane.coe)) :=
  ⟨UpperHalfPlane.measurable_coe, by rw [UpperHalfPlane.measurableEmbedding_coe.map_comap]⟩

private lemma mp_realProd_symm : MeasurePreserving Complex.measurableEquivRealProd.symm volume volume :=
  Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd

private lemma realProd_symm_eq (p : ℝ × ℝ) :
    Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I :=
  Complex.ext (by simp) (by simp)

/-- `IntegrableOn` equivalence between `(stripInf, volume)` on `ℍ` and `(Ico 0 1 ×ˢ Ioi 0, volume)`
on `ℝ × ℝ` weighted by `y⁻²`. -/
lemma integrableOn_stripInf_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℍ → E) :
    IntegrableOn F stripInf volume ↔
      IntegrableOn (fun p : ℝ × ℝ => (p.2 ^ 2)⁻¹ • F (UpperHalfPlane.ofComplex (p.1 + p.2 * Complex.I)))
        (Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) volume := by
  let ρ : ℍ → ℝ≥0 := fun z => (1 / NNReal.mk z.im z.im_pos.le) ^ 2
  have h1 : IntegrableOn F stripInf volume ↔
      IntegrableOn (fun z : ℍ => (ρ z : ℝ) • F z) stripInf (volume.comap UpperHalfPlane.coe) := by
    simp only [IntegrableOn, UpperHalfPlane.volume_def, MeasureTheory.restrict_withDensity measurableSet_stripInf]
    simpa only [NNReal.smul_def] using
      (integrable_withDensity_iff_integrable_smul₀ measurable_uhp_density.aemeasurable (g := F))
  have h2 : IntegrableOn (fun z : ℍ => (ρ z : ℝ) • F z) stripInf (volume.comap UpperHalfPlane.coe) ↔
      IntegrableOn (fun w : ℂ => (w.im ^ 2)⁻¹ • F (UpperHalfPlane.ofComplex w))
        (UpperHalfPlane.coe '' stripInf) volume := by
    have h2' := mp_uhp_coe.integrableOn_comp_preimage UpperHalfPlane.measurableEmbedding_coe
      (s := UpperHalfPlane.coe '' stripInf) (f := fun w : ℂ => (w.im ^ 2)⁻¹ • F (UpperHalfPlane.ofComplex w))
    rw [Set.preimage_image_eq _ UpperHalfPlane.coe_injective] at h2'
    simp only [IntegrableOn, Measure.restrict_restrict_of_subset (Set.image_subset_range _ _)] at h2'
    refine Iff.trans (integrableOn_congr_fun (fun z _ => ?_) measurableSet_stripInf) h2'
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos z.im_pos, ρ]; simp [one_div]
  have h3 : IntegrableOn (fun w : ℂ => (w.im ^ 2)⁻¹ • F (UpperHalfPlane.ofComplex w))
      (UpperHalfPlane.coe '' stripInf) volume ↔
      IntegrableOn (fun p : ℝ × ℝ => (p.2 ^ 2)⁻¹ • F (UpperHalfPlane.ofComplex (p.1 + p.2 * Complex.I)))
        (Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) volume := by
    rw [coe_image_stripInf, ← mp_realProd_symm.integrableOn_comp_preimage
      Complex.measurableEquivRealProd.symm.measurableEmbedding,
      Set.preimage_image_eq _ Complex.measurableEquivRealProd.symm.injective]
    refine integrableOn_congr_fun (fun p _ => ?_) (measurableSet_Ico.prod measurableSet_Ioi)
    simp only [Function.comp_apply, realProd_symm_eq, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
  exact h1.trans (h2.trans h3)

/-- Exact hyperbolic-to-iterated-integral formula on `stripInf = [0, 1) × (0, ∞)`. -/
lemma setIntegral_stripInf_eq_iterated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℍ → E) (hF : IntegrableOn F stripInf volume) :
    ∫ z in stripInf, F z =
      ∫ y in Ioi (0 : ℝ), ∫ x in Ico (0 : ℝ) 1,
        (y ^ 2)⁻¹ • F (UpperHalfPlane.ofComplex (x + y * Complex.I)) := by
  let ρ : ℍ → ℝ≥0 := fun z => (1 / NNReal.mk z.im z.im_pos.le) ^ 2
  have h1 : ∫ z in stripInf, F z = ∫ z in stripInf, (ρ z : ℝ) • F z ∂(volume.comap UpperHalfPlane.coe) := by
    rw [UpperHalfPlane.volume_def]
    exact setIntegral_withDensity_eq_setIntegral_smul measurable_uhp_density F measurableSet_stripInf
  have h2 : ∫ z in stripInf, (ρ z : ℝ) • F z ∂(volume.comap UpperHalfPlane.coe) =
      ∫ w in UpperHalfPlane.coe '' stripInf, (w.im ^ 2)⁻¹ • F (UpperHalfPlane.ofComplex w) := by
    have hstep := mp_uhp_coe.setIntegral_image_emb UpperHalfPlane.measurableEmbedding_coe
      (fun w : ℂ => (w.im ^ 2)⁻¹ • F (UpperHalfPlane.ofComplex w)) stripInf
    rw [Measure.restrict_restrict_of_subset (Set.image_subset_range _ _)] at hstep
    rw [hstep]
    refine setIntegral_congr_fun measurableSet_stripInf fun z _ => ?_
    simp only [UpperHalfPlane.ofComplex_apply_of_im_pos z.im_pos, ρ]; simp [one_div]
  have h3 : ∫ w in UpperHalfPlane.coe '' stripInf, (w.im ^ 2)⁻¹ • F (UpperHalfPlane.ofComplex w) =
      ∫ p in (Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)),
        (p.2 ^ 2)⁻¹ • F (UpperHalfPlane.ofComplex (p.1 + p.2 * Complex.I)) := by
    rw [coe_image_stripInf, mp_realProd_symm.setIntegral_image_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding]
    refine setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioi) fun p _ => ?_
    simp only [realProd_symm_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
  have hprod_int := (integrableOn_stripInf_iff F).mp hF
  have hvol_prod : (volume : Measure (ℝ × ℝ)).restrict (Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) =
      (volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ))) := by
    rw [Measure.prod_restrict]; rfl
  rw [IntegrableOn, hvol_prod] at hprod_int
  rw [h1, h2, h3, hvol_prod]
  exact integral_prod_symm _ hprod_int

/-! ## 3. Exact Petersson Reproducing Formula for `P_{m,χ}` and `P_m` -/

private lemma isUnit_gamma0_11 {q : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 q) :
    IsUnit ((γ 1 1 : ℤ) : ZMod q) := by
  have hdet := γ.2
  rw [Matrix.det_fin_two] at hdet
  have hcast := congrArg (Int.cast (R := ZMod q)) hdet
  have hc0 : ((γ 1 0 : ℤ) : ZMod q) = 0 := Gamma0_mem.mp hγ
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_one, hc0, mul_zero, sub_zero] at hcast
  exact isUnit_iff_exists_inv.mpr ⟨((γ 0 0 : ℤ) : ZMod q), by rw [mul_comm]; exact hcast⟩

private lemma chi_mul_conj_eq_one {q : ℕ} {χ : DirichletCharacter ℂ q} {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 q) :
    χ ((γ 1 1 : ℤ) : ZMod q) * conj (χ ((γ 1 1 : ℤ) : ZMod q)) = 1 := by
  rw [mul_comm, Complex.conj_mul', show ‖χ ((γ 1 1 : ℤ) : ZMod q)‖ = 1 from by
    simpa using χ.unit_norm_eq_one (isUnit_gamma0_11 hγ).unit]
  norm_num

/-- The Petersson integrand `conj(f(τ)) g(τ) Im(τ)^k` of two cusp forms with the SAME nebentypus
`χ` is `Γ₀(q)`-invariant. -/
lemma petersson_gamma0_inv_of_nebentypus {q : ℕ} [NeZero q] {k : ℤ} {χ : DirichletCharacter ℂ q}
    (f g : nebentypusSubmodule q k χ) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 q) (τ : ℍ) :
    UpperHalfPlane.petersson k f.1 g.1 (γ • τ) = UpperHalfPlane.petersson k f.1 g.1 τ := by
  have hinv : ∀ (g : SL(2, ℤ)) (hγ : g ∈ Gamma0 q),
      ∀ (τ : ℍ) (fn : nebentypusSubmodule q k χ),
        fn.1 (g • τ) = χ ((g 1 1 : ℤ) : ZMod q) * (UpperHalfPlane.denom (g : GL (Fin 2) ℝ) τ) ^ k * fn.1 τ := by
    intro g hγ' τ fn
    have hf := congrFun (fn.2 g hγ') τ
    rw [ModularForm.SL_slash_apply, Pi.smul_apply, smul_eq_mul] at hf
    have hden_ne : UpperHalfPlane.denom (g : GL (Fin 2) ℝ) τ ≠ 0 := UpperHalfPlane.denom_ne_zero _ τ
    have := congrArg (· * (UpperHalfPlane.denom (g : GL (Fin 2) ℝ) τ) ^ k) hf
    rw [mul_assoc, ← zpow_add₀ hden_ne, neg_add_cancel, zpow_zero, mul_one] at this
    rw [this]; ring
  have hchi_sq : conj (χ ((γ 1 1 : ℤ) : ZMod q)) * χ ((γ 1 1 : ℤ) : ZMod q) = 1 := by
    rw [mul_comm]; exact chi_mul_conj_eq_one hγ
  have hden_ne : UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ ≠ 0 := UpperHalfPlane.denom_ne_zero _ τ
  have him : (γ • τ).im = τ.im / Complex.normSq (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ) := by
    simpa using UpperHalfPlane.im_smul_eq_div_normSq (γ : GL (Fin 2) ℝ) τ
  have hnormSq : ((Complex.normSq (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ) : ℝ) : ℂ) =
      conj (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ) * UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ := by
    rw [mul_comm, Complex.mul_conj]
  simp only [UpperHalfPlane.petersson, hinv γ hγ τ f, hinv γ hγ τ g, him, map_mul, map_zpow₀,
    Complex.ofReal_div, div_zpow, hnormSq]
  have hcancel : (conj (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ) ^ k *
      UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ ^ k) /
      (conj (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ) * UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ) ^ k = 1 := by
    rw [mul_zpow, div_self (mul_ne_zero (zpow_ne_zero k ((map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hden_ne))
      (zpow_ne_zero k hden_ne))]
  calc (conj (χ ((γ 1 1 : ℤ) : ZMod q)) * conj (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ) ^ k * conj (f.1 τ)) *
        (χ ((γ 1 1 : ℤ) : ZMod q) * UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ ^ k * g.1 τ) *
        ((τ.im : ℂ) ^ k / (conj (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ) * UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ) ^ k)
      = (conj (χ ((γ 1 1 : ℤ) : ZMod q)) * χ ((γ 1 1 : ℤ) : ZMod q)) *
        ((conj (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ) ^ k * UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ ^ k) /
          (conj (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ) * UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ) ^ k) *
        (conj (f.1 τ) * g.1 τ * (τ.im : ℂ) ^ k) := by ring
    _ = conj (f.1 τ) * g.1 τ * (τ.im : ℂ) ^ k := by rw [hchi_sq, hcancel, one_mul, one_mul]

/-- Pointwise unfolding identity for a single Poincaré summand `γ ∈ Γ₀(q)`. -/
private lemma conj_poincareTerm_mul_petersson {q : ℕ} [NeZero q] {k m : ℕ}
    {χ : DirichletCharacter ℂ q} (f : nebentypusSubmodule q (k : ℤ) χ)
    (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 q) (τ : ℍ) :
    conj (poincareTerm q k χ m γ τ) * f.1 τ * ((τ.im : ℝ) : ℂ) ^ (k : ℤ) =
      Complex.exp (-2 * π * Complex.I * (m : ℂ) * conj (((γ • τ : ℍ) : ℂ))) *
        f.1 (γ • τ) * (((γ • τ : ℍ).im : ℝ) : ℂ) ^ (k : ℤ) := by
  have hfγ := congrFun (f.2 γ hγ) τ
  rw [ModularForm.SL_slash_apply, Pi.smul_apply, smul_eq_mul] at hfγ
  have hchi_sq := chi_mul_conj_eq_one (χ := χ) hγ
  have hf_eq : f.1 τ = conj (χ ((γ 1 1 : ℤ) : ZMod q)) *
      (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ) ^ (-(k : ℤ)) * f.1 (γ • τ) := by
    have hmul := congrArg (conj (χ ((γ 1 1 : ℤ) : ZMod q)) * ·) hfγ
    have h1 : conj (χ ((γ 1 1 : ℤ) : ZMod q)) * (χ ((γ 1 1 : ℤ) : ZMod q) * f.1 τ) = f.1 τ := by
      rw [← mul_assoc, mul_comm (conj _), hchi_sq, one_mul]
    rw [h1] at hmul
    rw [← hmul]; ring
  have him : (((γ • τ : ℍ).im : ℝ) : ℂ) ^ (k : ℤ) =
      conj (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ) ^ (-(k : ℤ)) *
        (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ) ^ (-(k : ℤ)) * ((τ.im : ℝ) : ℂ) ^ (k : ℤ) := by
    have h1 : (γ • τ).im = τ.im / Complex.normSq (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ) := by
      simpa using UpperHalfPlane.im_smul_eq_div_normSq (γ : GL (Fin 2) ℝ) τ
    have hnormSq : ((Complex.normSq (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ) : ℝ) : ℂ) =
        conj (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ) * UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ := by
      rw [mul_comm, Complex.mul_conj]
    rw [h1, Complex.ofReal_div, div_zpow, hnormSq, div_eq_mul_inv, ← zpow_neg, mul_zpow]
    ring
  have hexp : conj (Complex.exp (2 * π * Complex.I * (m : ℂ) * ((γ • τ : ℍ) : ℂ))) =
      Complex.exp (-2 * π * Complex.I * (m : ℂ) * conj (((γ • τ : ℍ) : ℂ))) := by
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.conj_natCast]
    ring
  rw [poincareTerm, map_mul, map_mul, Complex.conj_conj, map_zpow₀, hexp, hf_eq, him]
  calc (χ ((γ 1 1 : ℤ) : ZMod q) * conj (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ) ^ (-(k : ℤ)) *
        Complex.exp (-2 * π * Complex.I * (m : ℂ) * conj (((γ • τ : ℍ) : ℂ)))) *
        (conj (χ ((γ 1 1 : ℤ) : ZMod q)) * (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ) ^ (-(k : ℤ)) * f.1 (γ • τ)) *
        ((τ.im : ℝ) : ℂ) ^ (k : ℤ)
      = (χ ((γ 1 1 : ℤ) : ZMod q) * conj (χ ((γ 1 1 : ℤ) : ZMod q))) *
        (Complex.exp (-2 * π * Complex.I * (m : ℂ) * conj (((γ • τ : ℍ) : ℂ))) * f.1 (γ • τ) *
          (conj (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ) ^ (-(k : ℤ)) *
            (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ) ^ (-(k : ℤ)) * ((τ.im : ℝ) : ℂ) ^ (k : ℤ))) := by ring
    _ = _ := by rw [hchi_sq, one_mul]

/-- Strip integrability of the unfolded Poincaré–Petersson integrand. -/
private lemma integrableOn_stripInf_poincareIntegrand {q : ℕ} [NeZero q] {k : ℕ} (hk : 3 ≤ k)
    {χ : DirichletCharacter ℂ q} {m : ℕ} (hm : 1 ≤ m) (f : nebentypusSubmodule q (k : ℤ) χ) :
    IntegrableOn (fun w : ℍ =>
      Complex.exp (-2 * π * Complex.I * (m : ℂ) * conj (w : ℂ)) * f.1 w * ((w.im : ℝ) : ℂ) ^ (k : ℤ))
      stripInf volume := by
  let h : ℍ → ℂ := fun w =>
    Complex.exp (-2 * π * Complex.I * (m : ℂ) * conj (w : ℂ)) * f.1 w * ((w.im : ℝ) : ℂ) ^ (k : ℤ)
  have hh_cont : Continuous h := by
    have h1 : Continuous fun w : ℍ => Complex.exp (-2 * π * Complex.I * (m : ℂ) * conj (w : ℂ)) :=
      Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_conj.comp UpperHalfPlane.continuous_coe))
    have h2 : Continuous fun w : ℍ => ((w.im : ℝ) : ℂ) ^ (k : ℤ) := by
      simp_rw [zpow_natCast]
      exact (Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im).pow k
    exact (h1.mul f.1.holo'.continuous).mul h2
  rw [integrableOn_stripInf_iff]
  obtain ⟨M, hM⟩ := CuspFormClass.petersson_bounded_left (k : ℤ) (Gamma1 q : Subgroup (GL (Fin 2) ℝ)) f.1 f.1
  let M₀ : ℝ := max M 0
  have hf_bd : ∀ w : ℍ, ‖f.1 w‖ * w.im ^ ((k : ℝ) / 2) ≤ Real.sqrt M₀ := by
    intro w
    have h1 : ‖f.1 w‖ ^ 2 * w.im ^ k ≤ M₀ := by
      have h' := hM w
      rw [petersson_self_eq_ofReal, Complex.norm_real, Real.norm_of_nonneg
        (mul_nonneg (sq_nonneg _) (zpow_nonneg w.im_pos.le _)), zpow_natCast] at h'
      exact h'.trans (le_max_left _ _)
    have hsq : (‖f.1 w‖ * w.im ^ ((k : ℝ) / 2)) ^ 2 = ‖f.1 w‖ ^ 2 * w.im ^ k := by
      rw [mul_pow, ← Real.rpow_natCast (w.im ^ ((k : ℝ) / 2)) 2, ← Real.rpow_mul w.im_pos.le,
        show ((k : ℝ) / 2) * (2 : ℕ) = (k : ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [← Real.sqrt_sq (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg w.im_pos.le _)), hsq]
    exact Real.sqrt_le_sqrt h1
  have hy_int : IntegrableOn (fun y : ℝ => Real.sqrt M₀ * (Real.exp (-(2 * π * (m : ℝ) * y)) *
      y ^ ((k : ℝ) / 2 - 2))) (Ioi (0 : ℝ)) volume := by
    have ha : (0 : ℝ) < 2 * π * (m : ℝ) := by
      have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      positivity
    have hs : (0 : ℝ) < (k : ℝ) / 2 - 1 := by
      have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hG : Integrable ((Ioi (0 : ℝ)).indicator fun t : ℝ =>
        Real.exp (-t) * t ^ (((k : ℝ) / 2 - 1) - 1)) volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr (Real.GammaIntegral_convergent hs)
    have hsc : IntegrableOn (fun y : ℝ =>
        Real.exp (-(2 * π * (m : ℝ) * y)) * (2 * π * (m : ℝ) * y) ^ (((k : ℝ) / 2 - 1) - 1))
        (Ioi (0 : ℝ)) volume := by
      rw [← integrable_indicator_iff measurableSet_Ioi]
      refine (hG.comp_mul_left' ha.ne').congr (Filter.Eventually.of_forall fun y => ?_)
      by_cases hy : 0 < y
      · simp [Set.indicator_of_mem (Set.mem_Ioi.mpr hy), Set.indicator_of_mem (Set.mem_Ioi.mpr (mul_pos ha hy))]
      · have hay : ¬ (0 < 2 * π * (m : ℝ) * y) := by rwa [mul_pos_iff_of_pos_left ha]
        simp [Set.indicator_of_notMem (by simpa [Set.mem_Ioi] using hy : y ∉ Ioi (0 : ℝ)),
          Set.indicator_of_notMem (by simpa [Set.mem_Ioi] using hay : 2 * π * (m : ℝ) * y ∉ Ioi (0 : ℝ))]
    refine IntegrableOn.congr_fun (hsc.const_mul (Real.sqrt M₀ * ((2 * π * (m : ℝ)) ^ ((k : ℝ) / 2 - 2))⁻¹))
      (fun y hy => ?_) measurableSet_Ioi
    rw [show ((k : ℝ) / 2 - 1) - 1 = (k : ℝ) / 2 - 2 by ring, Real.mul_rpow ha.le (Set.mem_Ioi.mp hy).le]
    have ha_ne : (2 * π * (m : ℝ)) ^ ((k : ℝ) / 2 - 2) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
    field_simp [ha_ne]
  have hdom : IntegrableOn (fun p : ℝ × ℝ =>
      (1 : ℝ) * (Real.sqrt M₀ * (Real.exp (-(2 * π * (m : ℝ) * p.2)) * p.2 ^ ((k : ℝ) / 2 - 2))))
      (Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) volume := by
    rw [IntegrableOn, show (volume : Measure (ℝ × ℝ)).restrict (Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) =
      (volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ))) from by rw [Measure.prod_restrict]; rfl]
    exact (integrableOn_const (hs := measure_Ico_lt_top.ne)).mul_prod hy_int
  have hmeas_p : AEStronglyMeasurable
      (fun p : ℝ × ℝ => (p.2 ^ 2)⁻¹ • h (UpperHalfPlane.ofComplex (p.1 + p.2 * Complex.I)))
      (volume.restrict (Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ))) := by
    have hc0 : ContinuousOn (fun p : ℝ × ℝ => (p.2 ^ 2)⁻¹) (Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) :=
      (continuousOn_snd.pow 2).inv₀ fun p hp => pow_ne_zero 2 (Set.mem_Ioi.mp hp.2).ne'
    have hc1 : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by fun_prop
    have hmaps : Set.MapsTo (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
        (Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) UpperHalfPlane.ofComplex.source := fun p hp =>
      ⟨⟨(p.1 : ℂ) + (p.2 : ℂ) * Complex.I, by simpa using Set.mem_Ioi.mp hp.2⟩, trivial, rfl⟩
    have hcomp := hh_cont.comp_continuousOn (UpperHalfPlane.ofComplex.continuousOn.comp hc1.continuousOn hmaps)
    exact (hc0.smul hcomp).aestronglyMeasurable (measurableSet_Ico.prod measurableSet_Ioi)
  refine Integrable.mono' hdom hmeas_p ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ioi)] with p hp
  have hy0 : 0 < p.2 := Set.mem_Ioi.mp hp.2
  let w : ℍ := ⟨(p.1 : ℂ) + (p.2 : ℂ) * Complex.I, by simpa using hy0⟩
  have hw_eq : UpperHalfPlane.ofComplex ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) = w :=
    UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using hy0)
  have hw_im : w.im = p.2 := by simp [w]
  rw [hw_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hnorm_h : ‖h w‖ ≤ Real.sqrt M₀ * (Real.exp (-(2 * π * (m : ℝ) * p.2)) * p.2 ^ ((k : ℝ) / 2)) := by
    simp only [h, norm_mul, Complex.norm_exp, norm_zpow, Complex.norm_real, hw_im,
      Real.norm_of_nonneg hy0.le]
    rw [show (-2 * π * Complex.I * (m : ℂ) * conj (w : ℂ)).re = -(2 * π * (m : ℝ) * p.2) by
      simp [w, Complex.mul_re, Complex.mul_im]]
    rw [show p.2 ^ (k : ℤ) = p.2 ^ ((k : ℝ) / 2) * p.2 ^ ((k : ℝ) / 2) by
      rw [← Real.rpow_add hy0, show (k : ℝ) / 2 + (k : ℝ) / 2 = (k : ℝ) by ring,
        Real.rpow_natCast, zpow_natCast]]
    have hfw := hf_bd w; rw [hw_im] at hfw
    calc Real.exp (-(2 * π * (m : ℝ) * p.2)) * ‖f.1 w‖ * (p.2 ^ ((k : ℝ) / 2) * p.2 ^ ((k : ℝ) / 2))
        = Real.exp (-(2 * π * (m : ℝ) * p.2)) * (‖f.1 w‖ * p.2 ^ ((k : ℝ) / 2)) * p.2 ^ ((k : ℝ) / 2) := by ring
      _ ≤ Real.exp (-(2 * π * (m : ℝ) * p.2)) * Real.sqrt M₀ * p.2 ^ ((k : ℝ) / 2) := by gcongr
      _ = _ := by ring
  have hpow2 : (p.2 ^ 2)⁻¹ * p.2 ^ ((k : ℝ) / 2) = p.2 ^ ((k : ℝ) / 2 - 2) := by
    rw [← Real.rpow_natCast p.2 2, ← Real.rpow_neg hy0.le, ← Real.rpow_add hy0]
    congr 1; push_cast; ring
  calc (p.2 ^ 2)⁻¹ * ‖h w‖
      ≤ (p.2 ^ 2)⁻¹ * (Real.sqrt M₀ * (Real.exp (-(2 * π * (m : ℝ) * p.2)) * p.2 ^ ((k : ℝ) / 2))) := by gcongr
    _ = 1 * (Real.sqrt M₀ * (Real.exp (-(2 * π * (m : ℝ) * p.2)) * ((p.2 ^ 2)⁻¹ * p.2 ^ ((k : ℝ) / 2)))) := by ring
    _ = _ := by rw [hpow2]

/-- **Exact Petersson Reproducing Property for `P_{m,χ} ∈ S_k(Γ₁(q), χ)`:**
`[SL(2, ℤ) : Γ₀(q)] · ⟨P_{m,χ}, f⟩_norm = ((k - 2)! / (4π m)^(k - 1)) · a_m(f)`
for every `q ≥ 1`, `k ≥ 3`, `χ(-1) = (-1)^k`, `m ≥ 1`, and `f ∈ S_k(Γ₁(q), χ)`. -/
theorem peterssonInner_poincareSeriesChi_eq (q : ℕ) [NeZero q] {k : ℕ} (hk : 3 ≤ k)
    {χ : DirichletCharacter ℂ q} (hχ : χ (-1) = (-1 : ℂ) ^ k) {m : ℕ} (hm : 1 ≤ m)
    (f : nebentypusSubmodule q (k : ℤ) χ) :
    ((Gamma0 q).index : ℂ) *
        peterssonInnerNorm (Gamma1 q) (k : ℤ) (poincareSeriesChi q k hk χ hχ m hm).1 f.1 =
      (((k - 2).factorial : ℂ) / (4 * π * (m : ℂ)) ^ (k - 1)) *
        RamanujanPeterssonNebentypus.coeff f.1 m := by
  let P := poincareSeriesChi q k hk χ hχ m hm
  have hinv0 := petersson_gamma0_inv_of_nebentypus P f
  have hLHS : ((Gamma0 q).index : ℂ) * peterssonInnerNorm (Gamma1 q) (k : ℤ) P.1 f.1 =
      ∫ τ in subgroupFD (pslSubgroup (Gamma0 q)), UpperHalfPlane.petersson (k : ℤ) P.1 f.1 τ := by
    have havg : peterssonInnerNorm (Gamma1 q) (k : ℤ) P.1 f.1 =
        ∫ τ in 𝒟, avgSL (Gamma0 q) (UpperHalfPlane.petersson (k : ℤ) P.1 f.1) hinv0 τ := by
      unfold peterssonInnerNorm
      exact setIntegral_congr_fun measurableSet_fd fun τ _ => avgSL_eq_of_le (Gamma1_in_Gamma0 q) hinv0 τ
    rw [havg, ← pslIndex_gamma0 q]
    exact (setIntegral_subgroupFD_eq_pslIndex_mul_avgSL
      (UpperHalfPlane.petersson_continuous (k : ℤ) P.1.holo'.continuous f.1.holo'.continuous)
      (CuspFormClass.petersson_bounded_left (k : ℤ) (Gamma1 q : Subgroup (GL (Fin 2) ℝ)) P.1 f.1)
      hinv0).symm
  rw [hLHS]
  let h : ℍ → ℂ := fun w =>
    Complex.exp (-2 * π * Complex.I * (m : ℂ) * conj (w : ℂ)) * f.1 w * ((w.im : ℝ) : ℂ) ^ (k : ℤ)
  have hh_inv : ∀ (g : pslGammaInf) (w : ℍ), h (g • w) = h w := by
    intro g w
    obtain ⟨n, hn⟩ := (mem_pslGammaInf_iff g.1).mp g.2
    change h (g.1 • w) = h w
    rw [hn, toPSL2Z_smul]
    have hT_mem : ModularGroup.T ^ n ∈ Gamma1 q := by
      rw [Gamma1_mem]; simp [ModularGroup.coe_T_zpow]
    have hf_per : f.1 (ModularGroup.T ^ n • w) = f.1 w := by
      have h1 := congrFun (f.1.slash_action_eq' _ ⟨ModularGroup.T ^ n, hT_mem, rfl⟩) w
      have hden : UpperHalfPlane.denom ((ModularGroup.T ^ n : SL(2, ℤ)) : GL (Fin 2) ℝ) w = 1 := by
        rw [denom_sl2z_apply]; simp [ModularGroup.coe_T_zpow]
      change (f.1.toFun ∣[(k : ℤ)] (ModularGroup.T ^ n : SL(2, ℤ))) w = f.1 w at h1
      rw [ModularForm.SL_slash_apply, hden, one_zpow, mul_one] at h1
      exact h1
    have him : (ModularGroup.T ^ n • w).im = w.im := by
      rw [UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.vadd_im]
    have hexp : Complex.exp (-2 * π * Complex.I * (m : ℂ) * conj (((ModularGroup.T ^ n • w : ℍ) : ℂ))) =
        Complex.exp (-2 * π * Complex.I * (m : ℂ) * conj (w : ℂ)) := by
      rw [UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.coe_vadd, map_add, Complex.conj_ofReal,
        Complex.ofReal_intCast, mul_add, Complex.exp_add]
      have h1 : Complex.exp (-2 * π * Complex.I * (m : ℂ) * (n : ℂ)) = 1 := by
        rw [show -2 * π * Complex.I * (m : ℂ) * (n : ℂ) = (((-(m : ℤ) * n) : ℤ) : ℂ) * (2 * π * Complex.I) by
          push_cast; ring]
        exact Complex.exp_int_mul_two_pi_mul_I (-(m : ℤ) * n)
      rw [h1, one_mul]
    simp only [h, hf_per, him, hexp]
  have hpt_unfold : ∀ τ : ℍ, UpperHalfPlane.petersson (k : ℤ) P.1 f.1 τ =
      ∑' r : PoincareBottomRow q, h (toPSL2Z (poincareRep r) • τ) := by
    intro τ
    simp only [UpperHalfPlane.petersson, P, poincareSeriesChi_apply, poincareSeriesFun]
    rw [Complex.conj_tsum, ← tsum_mul_right, ← tsum_mul_right]
    refine tsum_congr fun r => ?_
    rw [toPSL2Z_smul]
    exact conj_poincareTerm_mul_petersson f (poincareRep r) (poincareRep_mem_gamma0 r) τ
  have hh_int_strip : IntegrableOn h stripInf volume :=
    integrableOn_stripInf_poincareIntegrand hk hm f
  have hh_int_unfold : IntegrableOn h (unfoldedFD q) volume :=
    ((isFundamentalDomain_unfoldedFD q).integrableOn_iff isFundamentalDomain_stripInf hh_inv).mpr hh_int_strip
  have hmeas_piece : ∀ r : PoincareBottomRow q,
      MeasurableSet (toPSL2Z (poincareRep r) • subgroupFD (pslSubgroup (Gamma0 q))) := fun r => by
    rw [show toPSL2Z (poincareRep r) • subgroupFD (pslSubgroup (Gamma0 q)) =
      (fun τ : ℍ => (toPSL2Z (poincareRep r))⁻¹ • τ) ⁻¹' subgroupFD (pslSubgroup (Gamma0 q)) by
      ext τ; simp [Set.mem_smul_set_iff_inv_smul_mem]]
    exact (measurableSet_subgroupFD _).preimage (measurable_const_smul _)
  have hsmul_int : ∀ (r : PoincareBottomRow q) (G : ℍ → ℂ),
      ∫ τ in subgroupFD (pslSubgroup (Gamma0 q)), G (toPSL2Z (poincareRep r) • τ) =
        ∫ w in toPSL2Z (poincareRep r) • subgroupFD (pslSubgroup (Gamma0 q)), G w := fun r G => by
    rw [← Set.image_smul]
    exact ((MeasureTheory.measurePreserving_smul (toPSL2Z (poincareRep r)) volume).setIntegral_image_emb
      (MeasurableEquiv.smul (toPSL2Z (poincareRep r))).measurableEmbedding G _).symm
  have hh_piece_int : ∀ r : PoincareBottomRow q,
      IntegrableOn (fun τ => h (toPSL2Z (poincareRep r) • τ)) (subgroupFD (pslSubgroup (Gamma0 q))) volume := fun r => by
    have h2 := ((MeasureTheory.measurePreserving_smul (toPSL2Z (poincareRep r)) volume).integrableOn_comp_preimage
      (MeasurableEquiv.smul (toPSL2Z (poincareRep r))).measurableEmbedding
      (s := toPSL2Z (poincareRep r) • subgroupFD (pslSubgroup (Gamma0 q))) (f := h)).mpr
        (hh_int_unfold.mono_set (by
          rw [unfoldedFD]
          exact Set.subset_iUnion (fun r' : PoincareBottomRow q =>
            toPSL2Z (poincareRep r') • subgroupFD (pslSubgroup (Gamma0 q))) r))
    rwa [← Set.image_smul, Set.preimage_image_eq _ (MulAction.injective _)] at h2
  have hsum_norm : (∑' r : PoincareBottomRow q,
      ∫⁻ τ in subgroupFD (pslSubgroup (Gamma0 q)), ‖h (toPSL2Z (poincareRep r) • τ)‖ₑ) ≠ ⊤ := by
    have hlin : ∀ r : PoincareBottomRow q,
        ∫⁻ τ in subgroupFD (pslSubgroup (Gamma0 q)), ‖h (toPSL2Z (poincareRep r) • τ)‖ₑ =
          ∫⁻ w in toPSL2Z (poincareRep r) • subgroupFD (pslSubgroup (Gamma0 q)), ‖h w‖ₑ := fun r => by
      have h' := (MeasureTheory.measurePreserving_smul (toPSL2Z (poincareRep r)) (volume : Measure ℍ)).setLIntegral_comp_preimage_emb
        (MeasurableEquiv.smul (toPSL2Z (poincareRep r))).measurableEmbedding (fun w => ‖h w‖ₑ)
        (toPSL2Z (poincareRep r) • subgroupFD (pslSubgroup (Gamma0 q)))
      rwa [← Set.image_smul, Set.preimage_image_eq _ (MulAction.injective _)] at h'
    simp_rw [hlin]
    rw [← MeasureTheory.lintegral_sum_measure,
      ← MeasureTheory.Measure.restrict_iUnion_ae (pairwise_aedisjoint_unfoldedFD q)
        (fun r => (hmeas_piece r).nullMeasurableSet)]
    exact hh_int_unfold.2.ne
  have hunfold_eq : (∫ τ in subgroupFD (pslSubgroup (Gamma0 q)), UpperHalfPlane.petersson (k : ℤ) P.1 f.1 τ) =
      ∫ w in stripInf, h w := by
    rw [setIntegral_congr_fun (measurableSet_subgroupFD _) fun τ _ => hpt_unfold τ]
    rw [MeasureTheory.integral_tsum (fun r => (hh_piece_int r).aestronglyMeasurable) hsum_norm]
    simp_rw [hsmul_int]
    rw [← MeasureTheory.integral_iUnion_ae (fun r => (hmeas_piece r).nullMeasurableSet)
      (pairwise_aedisjoint_unfoldedFD q) hh_int_unfold]
    exact (isFundamentalDomain_unfoldedFD q).setIntegral_eq isFundamentalDomain_stripInf hh_inv
  rw [hunfold_eq, setIntegral_stripInf_eq_iterated h hh_int_strip]
  have hinner : ∀ y ∈ Ioi (0 : ℝ),
      (∫ x in Ico (0 : ℝ) 1, (y ^ 2)⁻¹ • h (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * Complex.I))) =
        (((y : ℂ) ^ (k - 2)) * Complex.exp (-((4 * π * (m : ℝ) : ℝ) : ℂ) * (y : ℂ))) *
          RamanujanPeterssonNebentypus.coeff f.1 m := by
    intro y hy
    have hy0 : 0 < y := Set.mem_Ioi.mp hy
    have hcoeff := ModularFormClass.qExpansion_coeff_eq_intervalIntegral (f := f.1) one_pos
      (one_mem_strictPeriods_gamma1 q) m hy0
    rw [Complex.ofReal_one, one_div_one, one_mul, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Ico_eq_integral_Ioo] at hcoeff
    have hfactor : ∀ x ∈ Ico (0 : ℝ) 1,
        (y ^ 2)⁻¹ • h (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * Complex.I)) =
          (((y : ℂ) ^ (k - 2)) * Complex.exp (-((4 * π * (m : ℝ) : ℝ) : ℂ) * (y : ℂ))) *
            (1 / Function.Periodic.qParam 1 ((x : ℂ) + (y : ℂ) * Complex.I) ^ m *
              f.1 ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simpa using hy0⟩) := by
      intro x _
      let w : ℍ := ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simpa using hy0⟩
      have hw_eq : UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * Complex.I) = w :=
        UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using hy0)
      rw [hw_eq, Complex.real_smul]
      simp only [h, show w.im = y by simp [w], Complex.ofReal_inv, Complex.ofReal_pow,
        Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul, one_div,
        ← Complex.exp_neg]
      have hpow_y : ((y : ℂ) ^ 2)⁻¹ * (y : ℂ) ^ (k : ℤ) = (y : ℂ) ^ (k - 2) := by
        rw [← zpow_natCast (y : ℂ) 2, ← zpow_neg, ← zpow_add₀ (Complex.ofReal_ne_zero.mpr hy0.ne'),
          ← zpow_natCast]; congr 1; omega
      have hexp_eq : Complex.exp (-2 * π * Complex.I * (m : ℂ) * conj (w : ℂ)) =
          Complex.exp (-((4 * π * (m : ℝ) : ℝ) : ℂ) * (y : ℂ)) *
            Complex.exp (-((m : ℂ) * (2 * π * Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I)))) := by
        rw [← Complex.exp_add]; congr 1
        simp only [w, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
        push_cast; linear_combination (4 * π * (m : ℂ) * (y : ℂ)) * Complex.I_sq
      rw [hexp_eq, ← hpow_y]; ring
    rw [setIntegral_congr_fun measurableSet_Ico hfactor, integral_const_mul,
      show RamanujanPeterssonNebentypus.coeff f.1 m = (qExpansion 1 f.1).coeff m from rfl, hcoeff]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_mul_const]
  have hlap := integral_Ioi_pow_mul_exp_neg (k - 1) (by omega)
    (z := ((4 * π * (m : ℝ) : ℝ) : ℂ)) (by
      simp only [Complex.ofReal_re]
      have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      positivity)
  rw [show k - 1 - 1 = k - 2 by omega] at hlap
  rw [hlap]; push_cast; rfl

/-- Index-normalized form of the Petersson reproducing formula for `P_{m,χ} ∈ S_k(Γ₁(q), χ)`. -/
theorem peterssonInnerNorm_poincareSeriesChi_eq (q : ℕ) [NeZero q] {k : ℕ} (hk : 3 ≤ k)
    {χ : DirichletCharacter ℂ q} (hχ : χ (-1) = (-1 : ℂ) ^ k) {m : ℕ} (hm : 1 ≤ m)
    (f : nebentypusSubmodule q (k : ℤ) χ) :
    peterssonInnerNorm (Gamma1 q) (k : ℤ) (poincareSeriesChi q k hk χ hχ m hm).1 f.1 =
      (((Gamma0 q).index : ℂ)⁻¹ * (((k - 2).factorial : ℂ) / (4 * π * (m : ℂ)) ^ (k - 1))) *
        RamanujanPeterssonNebentypus.coeff f.1 m := by
  have hidx : ((Gamma0 q).index : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Subgroup.FiniteIndex.index_ne_zero
  have hmul := congrArg (((Gamma0 q).index : ℂ)⁻¹ * ·) (peterssonInner_poincareSeriesChi_eq q hk hχ hm f)
  rwa [← mul_assoc, inv_mul_cancel₀ hidx, one_mul, ← mul_assoc] at hmul

/-- **Exact Petersson Reproducing Property for `P_m ∈ S_k(Γ₀(q))`** (unnormalized `peterssonInner`):
`⟨P_m, f⟩_{Γ₀(q)} = ((k - 2)! / (4π m)^(k - 1)) · a_m(f)` for even `k ≥ 4`, `m ≥ 1`. -/
theorem peterssonInner_poincareSeriesGamma0_eq (q : ℕ) [NeZero q] {k : ℕ} (hk : 3 ≤ k)
    (heven : Even k) {m : ℕ} (hm : 1 ≤ m) (f : CuspForm (Gamma0 q) (k : ℤ)) :
    peterssonInner (Gamma0 q) (k : ℤ) (poincareSeriesGamma0 q k hk heven m hm) f =
      (((k - 2).factorial : ℂ) / (4 * π * (m : ℂ)) ^ (k - 1)) *
        RamanujanPeterssonGeneral.coeff f m := by
  rw [peterssonInner_gamma0_eq_index_mul]
  have h := peterssonInner_poincareSeriesChi_eq q hk
    (χ := (1 : DirichletCharacter ℂ q)) (by rw [heven.neg_one_pow, MulChar.one_apply isUnit_one.neg])
    hm (gamma0EquivNebentypusOne q (k : ℤ) f)
  have hnorm : peterssonInnerNorm (Gamma0 q) (k : ℤ) (poincareSeriesGamma0 q k hk heven m hm) f =
      peterssonInnerNorm (Gamma1 q) (k : ℤ)
        (poincareSeriesChi q k hk 1 (by rw [heven.neg_one_pow, MulChar.one_apply isUnit_one.neg]) m hm).1
        (gamma0EquivNebentypusOne q (k : ℤ) f).1 := by
    rw [← peterssonInnerNorm_restrict (Gamma1_in_Gamma0 q)]
    exact peterssonInnerNorm_congr (fun _ => rfl) (fun _ => rfl)
  rw [hnorm]; exact h

/-! ## 4. Concrete Non-Vacuity Witness (`non-vacuity witness check`) -/

/-- Witness: exact reproducing formula on `Δ ∈ S₁₂(Γ₀(1))` gives `⟨P_1, Δ⟩_{Γ₀(1)} = (10! / (4π)^11) a_1(Δ)`. -/
example :
    peterssonInner (Gamma0 1) 12 (poincareSeriesGamma0 1 12 (by omega) ⟨6, rfl⟩ 1 le_rfl)
        discriminantGamma0 =
      (((10 : ℕ).factorial : ℂ) / (4 * π : ℂ) ^ 11) *
        RamanujanPeterssonGeneral.coeff discriminantGamma0 1 := by
  simpa using peterssonInner_poincareSeriesGamma0_eq 1 (k := 12) (by omega) ⟨6, rfl⟩ (m := 1) le_rfl
    discriminantGamma0

end Foundations.LibGL2
