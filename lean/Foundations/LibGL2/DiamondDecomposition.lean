/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-GL2` :
Unitary diamond operators `⟨d⟩` on `CuspForm (Gamma1 q) k`, orthogonal nebentypus projections
`π_χ : S_k(Γ₁(q)) → S_k(Γ₁(q), χ)`, pairwise orthogonality `S_k(Γ₁(q), χ₁) ⊥ S_k(Γ₁(q), χ₂)`,
completeness `∑_χ π_χ(f) = f`, parity vanishing (`χ(-1) ≠ (-1)^k ⇒ S_k(Γ₁(q), χ) = 0`), and
the total `Γ₁(q)` Poincaré series `poincareSeriesGamma1`.
-/
import Foundations.LibGL2.PoincareSeries
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

set_option autoImplicit false

namespace Foundations.LibGL2

open MeasureTheory Complex UpperHalfPlane ModularForm ModularGroup CongruenceSubgroup
open Matrix.SpecialLinearGroup Filter Set FormalMath.ModularForms
open scoped MatrixGroups Modular ModularForm Topology ENNReal NNReal Real ComplexConjugate
open scoped BigOperators InnerProductSpace

/-! ## 1. Normality of `Γ₁(q)` in `Γ₀(q)` & Diamond Operators `⟨d⟩` -/

lemma gamma0_conj_gamma1 {q : ℕ} {σ γ : SL(2, ℤ)} (hσ : σ ∈ Gamma0 q) (hγ : γ ∈ Gamma1 q) :
    σ * γ * σ⁻¹ ∈ Gamma1 q := by
  have hσ10 : ((σ 1 0 : ℤ) : ZMod q) = 0 := Gamma0_mem.mp hσ
  have hγ00 : ((γ 0 0 : ℤ) : ZMod q) = 1 := ((Gamma1_mem q γ).mp hγ).1
  have hγ11 : ((γ 1 1 : ℤ) : ZMod q) = 1 := ((Gamma1_mem q γ).mp hγ).2.1
  have hγ10 : ((γ 1 0 : ℤ) : ZMod q) = 0 := ((Gamma1_mem q γ).mp hγ).2.2
  have hdetσ : ((σ 0 0 : ℤ) : ZMod q) * ((σ 1 1 : ℤ) : ZMod q) = 1 := by
    have h := σ.2; rw [Matrix.det_fin_two] at h
    simpa [hσ10] using congrArg (Int.cast (R := ZMod q)) h
  have hmul : ∀ i j : Fin 2, (((σ * γ * σ⁻¹) i j : ℤ) : ZMod q) =
      ((σ.1.map (Int.castRingHom (ZMod q)) * γ.1.map (Int.castRingHom (ZMod q)) *
        σ.1.adjugate.map (Int.castRingHom (ZMod q))) i j) := fun i j => by
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_inv]
  rw [Gamma1_mem]
  refine ⟨?_, ?_, ?_⟩
  · rw [hmul]; simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, hσ10, hγ00, hγ11, hγ10, hdetσ]
  · rw [hmul]; simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, hσ10, hγ11, hγ10, mul_comm, hdetσ]
  · rw [hmul]; simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, hσ10, hγ11, hγ10]

/-- Lift `d ∈ (ℤ/qℤ)ˣ` to a matrix `σ_d ∈ Γ₀(q)` with `σ_d(1, 1) ≡ d (mod q)`. -/
noncomputable def liftDiamondMatrix (q : ℕ) [NeZero q] (d : (ZMod q)ˣ) : SL(2, ℤ) :=
  have hcop : IsCoprime (d.val.val : ℤ) (q : ℤ) := by
    have hu : IsUnit ((d.val.val : ℕ) : ZMod q) := by simpa only [ZMod.natCast_zmod_val] using d.isUnit
    exact_mod_cast ((ZMod.isUnit_iff_coprime _ _).mp hu).isCoprime
  let a : ℤ := Classical.choose hcop
  let b : ℤ := -(Classical.choose (Classical.choose_spec hcop))
  ⟨!![a, b; (q : ℤ), (d.val.val : ℤ)], by
    have hspec : a * (d.val.val : ℤ) + (-b) * (q : ℤ) = 1 := by
      simpa [a, b, neg_neg] using Classical.choose_spec (Classical.choose_spec hcop)
    rw [Matrix.det_fin_two_of]; linarith⟩

lemma liftDiamondMatrix_mem_gamma0 (q : ℕ) [NeZero q] (d : (ZMod q)ˣ) :
    liftDiamondMatrix q d ∈ Gamma0 q := by
  rw [Gamma0_mem]; simp [liftDiamondMatrix]

lemma liftDiamondMatrix_11 (q : ℕ) [NeZero q] (d : (ZMod q)ˣ) :
    (((liftDiamondMatrix q d) 1 1 : ℤ) : ZMod q) = d.val := by
  simp [liftDiamondMatrix]

/-- The slash action of `σ ∈ Γ₀(q)` on `CuspForm (Gamma1 q) k`. -/
noncomputable def gamma0SlashGamma1 {q : ℕ} [NeZero q] {k : ℤ}
    (σ : SL(2, ℤ)) (hσ : σ ∈ Gamma0 q) (f : CuspForm (Gamma1 q) k) : CuspForm (Gamma1 q) k where
  toFun := (f : ℍ → ℂ) ∣[k] σ
  slash_action_eq' g hg := by
    rcases hg with ⟨γ, hγ, rfl⟩
    change ((f : ℍ → ℂ) ∣[k] σ) ∣[k] γ = (f : ℍ → ℂ) ∣[k] σ
    rw [← SlashAction.slash_mul, show σ * γ = (σ * γ * σ⁻¹) * σ by group, SlashAction.slash_mul]
    have h1 := f.slash_action_eq' _ ⟨σ * γ * σ⁻¹, gamma0_conj_gamma1 hσ hγ, rfl⟩
    change ((f : ℍ → ℂ) ∣[k] (σ * γ * σ⁻¹)) = (f : ℍ → ℂ) at h1
    rw [h1]
  holo' := f.holo'.slash k _
  zero_at_cusps' {c} hc γ hγ := by
    change UpperHalfPlane.IsZeroAtImInfty (((f : ℍ → ℂ) ∣[k] (σ : GL (Fin 2) ℝ)) ∣[k] γ)
    rw [← SlashAction.slash_mul]
    have hc' : IsCusp ((σ : GL (Fin 2) ℝ) • c) (Gamma1 q : Subgroup (GL (Fin 2) ℝ)) := by
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc ⊢
      exact hc.smul_of_mem ⟨σ, rfl⟩
    exact f.zero_at_cusps' hc' ((σ : GL (Fin 2) ℝ) * γ) (by rw [mul_smul, hγ])

@[simp]
lemma gamma0SlashGamma1_coe {q : ℕ} [NeZero q] {k : ℤ}
    (σ : SL(2, ℤ)) (hσ : σ ∈ Gamma0 q) (f : CuspForm (Gamma1 q) k) :
    (gamma0SlashGamma1 σ hσ f : ℍ → ℂ) = (f : ℍ → ℂ) ∣[k] σ := rfl

/-- If `σ₁, σ₂ ∈ Γ₀(q)` have the same lower-right entry mod `q`, their slash actions agree on `S_k(Γ₁(q))`. -/
lemma gamma0SlashGamma1_eq_of_11 {q : ℕ} [NeZero q] {k : ℤ}
    {σ₁ σ₂ : SL(2, ℤ)} (hσ₁ : σ₁ ∈ Gamma0 q) (hσ₂ : σ₂ ∈ Gamma0 q)
    (h11 : ((σ₁ 1 1 : ℤ) : ZMod q) = ((σ₂ 1 1 : ℤ) : ZMod q))
    (f : CuspForm (Gamma1 q) k) :
    gamma0SlashGamma1 σ₁ hσ₁ f = gamma0SlashGamma1 σ₂ hσ₂ f := by
  have hmem : σ₁ * σ₂⁻¹ ∈ Gamma1 q := by
    have h1 : ((σ₁ 1 0 : ℤ) : ZMod q) = 0 := Gamma0_mem.mp hσ₁
    have h2 : ((σ₂ 1 0 : ℤ) : ZMod q) = 0 := Gamma0_mem.mp hσ₂
    have hdet2 : ((σ₂ 0 0 : ℤ) : ZMod q) * ((σ₂ 1 1 : ℤ) : ZMod q) = 1 := by
      have h := σ₂.2; rw [Matrix.det_fin_two] at h
      simpa [h2] using congrArg (Int.cast (R := ZMod q)) h
    have hdet1 : ((σ₁ 0 0 : ℤ) : ZMod q) * ((σ₁ 1 1 : ℤ) : ZMod q) = 1 := by
      have h := σ₁.2; rw [Matrix.det_fin_two] at h
      simpa [h1] using congrArg (Int.cast (R := ZMod q)) h
    have h00 : ((σ₁ 0 0 : ℤ) : ZMod q) = ((σ₂ 0 0 : ℤ) : ZMod q) := by
      calc ((σ₁ 0 0 : ℤ) : ZMod q)
          = ((σ₁ 0 0 : ℤ) : ZMod q) * (((σ₂ 1 1 : ℤ) : ZMod q) * ((σ₂ 0 0 : ℤ) : ZMod q)) := by
              rw [mul_comm ((σ₂ 1 1 : ℤ) : ZMod q), hdet2, mul_one]
        _ = (((σ₁ 0 0 : ℤ) : ZMod q) * ((σ₁ 1 1 : ℤ) : ZMod q)) * ((σ₂ 0 0 : ℤ) : ZMod q) := by
              rw [← h11]; ring
        _ = ((σ₂ 0 0 : ℤ) : ZMod q) := by rw [hdet1, one_mul]
    have hmul : ∀ i j : Fin 2, (((σ₁ * σ₂⁻¹) i j : ℤ) : ZMod q) =
        ((σ₁.1.map (Int.castRingHom (ZMod q)) * σ₂.1.adjugate.map (Int.castRingHom (ZMod q))) i j) :=
      fun i j => by simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_inv]
    rw [Gamma1_mem]
    refine ⟨?_, ?_, ?_⟩
    · rw [hmul]; simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, h2, h00, hdet2]
    · rw [hmul]; simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, h1, h11, mul_comm, hdet2]
    · rw [hmul]; simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, h1, h2]
  ext z
  change ((f : ℍ → ℂ) ∣[k] σ₁) z = ((f : ℍ → ℂ) ∣[k] σ₂) z
  rw [show σ₁ = (σ₁ * σ₂⁻¹) * σ₂ by group, SlashAction.slash_mul]
  have hf := f.slash_action_eq' _ ⟨σ₁ * σ₂⁻¹, hmem, rfl⟩
  change ((f : ℍ → ℂ) ∣[k] (σ₁ * σ₂⁻¹)) = (f : ℍ → ℂ) at hf
  rw [hf]

/-- The diamond operator `⟨d⟩` on `CuspForm (Gamma1 q) k` for `d ∈ (ℤ/qℤ)ˣ`. -/
noncomputable def diamondOp (q : ℕ) [NeZero q] (k : ℤ) (d : (ZMod q)ˣ) :
    CuspForm (Gamma1 q) k →ₗ[ℂ] CuspForm (Gamma1 q) k where
  toFun f := gamma0SlashGamma1 (liftDiamondMatrix q d) (liftDiamondMatrix_mem_gamma0 q d) f
  map_add' f g := by
    ext z
    change ((⇑f + ⇑g) ∣[k] liftDiamondMatrix q d) z =
      (⇑f ∣[k] liftDiamondMatrix q d) z + (⇑g ∣[k] liftDiamondMatrix q d) z
    simp
  map_smul' c f := by
    ext z
    change ((c • ⇑f) ∣[k] liftDiamondMatrix q d) z = c * (⇑f ∣[k] liftDiamondMatrix q d) z
    simp

@[simp]
lemma diamondOp_coe (q : ℕ) [NeZero q] (k : ℤ) (d : (ZMod q)ˣ) (f : CuspForm (Gamma1 q) k) :
    (diamondOp q k d f : ℍ → ℂ) = (f : ℍ → ℂ) ∣[k] liftDiamondMatrix q d := rfl

/-! ## 2. Unitarity, Orthogonal Projections `π_χ`, Completeness & Parity Vanishing -/

/-- Unitarity of `diamondOp q k d` with respect to `peterssonInnerNorm (Gamma1 q)`. -/
theorem peterssonInnerNorm_diamondOp {q : ℕ} [NeZero q] {k : ℤ} (d : (ZMod q)ˣ)
    (f g : CuspForm (Gamma1 q) k) :
    peterssonInnerNorm (Gamma1 q) k (diamondOp q k d f) (diamondOp q k d g) =
      peterssonInnerNorm (Gamma1 q) k f g := by
  let σ := liftDiamondMatrix q d
  have hσ := liftDiamondMatrix_mem_gamma0 q d
  have hp_eq : ∀ τ : ℍ, UpperHalfPlane.petersson k (diamondOp q k d f) (diamondOp q k d g) τ =
      UpperHalfPlane.petersson k f g (σ • τ) := fun τ => by
    have h := UpperHalfPlane.petersson_slash k (f : ℍ → ℂ) (g : ℍ → ℂ) (σ : GL (Fin 2) ℝ) τ
    have hdet : (Matrix.GeneralLinearGroup.det (σ : GL (Fin 2) ℝ) : ℝ) = 1 := by simp
    rw [diamondOp_coe, diamondOp_coe]
    simpa [ModularForm.SL_slash, UpperHalfPlane.σ, hdet] using h
  unfold peterssonInnerNorm
  refine MeasureTheory.setIntegral_congr_fun measurableSet_fd fun τ _ => ?_
  let _ : Fintype (SL(2, ℤ) ⧸ Gamma1 q) := Subgroup.fintypeQuotientOfFiniteIndex
  unfold avgSL
  congr 1
  let e : (SL(2, ℤ) ⧸ Gamma1 q) ≃ (SL(2, ℤ) ⧸ Gamma1 q) :=
    { toFun := Quotient.map' (fun a => a * σ⁻¹) fun a b hab => by
        rw [QuotientGroup.leftRel_apply] at hab ⊢
        rw [show (a * σ⁻¹)⁻¹ * (b * σ⁻¹) = σ * (a⁻¹ * b) * σ⁻¹ by group]
        exact gamma0_conj_gamma1 hσ hab
      invFun := Quotient.map' (fun a => a * σ) fun a b hab => by
        rw [QuotientGroup.leftRel_apply] at hab ⊢
        rw [show (a * σ)⁻¹ * (b * σ) = σ⁻¹ * (a⁻¹ * b) * σ⁻¹⁻¹ by group]
        exact gamma0_conj_gamma1 (inv_mem hσ) hab
      left_inv := fun x => by induction x using QuotientGroup.induction_on with | H a => simp [mul_assoc]
      right_inv := fun x => by induction x using QuotientGroup.induction_on with | H a => simp [mul_assoc] }
  refine Fintype.sum_equiv e _ _ fun x => ?_
  induction x using QuotientGroup.induction_on with
  | H a =>
    change UpperHalfPlane.petersson k (diamondOp q k d f) (diamondOp q k d g) (a⁻¹ • τ) =
      UpperHalfPlane.petersson k f g ((a * σ⁻¹)⁻¹ • τ)
    rw [hp_eq, mul_inv_rev, inv_inv, mul_smul]

/-- Orthogonal projection `π_χ : S_k(Γ₁(q)) → S_k(Γ₁(q), χ)`. -/
noncomputable def nebentypusProj (q : ℕ) [NeZero q] (k : ℤ) (χ : DirichletCharacter ℂ q)
    (f : CuspForm (Gamma1 q) k) : nebentypusSubmodule q k χ :=
  ⟨((q.totient : ℂ)⁻¹) • ∑ d : (ZMod q)ˣ, conj (χ d.val) • diamondOp q k d f, by
    intro γ hγ
    have hunit : IsUnit ((γ 1 1 : ℤ) : ZMod q) := by
      have h := γ.2; rw [Matrix.det_fin_two] at h
      have hc := congrArg (Int.cast (R := ZMod q)) h
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_one, Gamma0_mem.mp hγ, mul_zero, sub_zero] at hc
      exact isUnit_iff_exists_inv.mpr ⟨((γ 0 0 : ℤ) : ZMod q), by rw [mul_comm]; exact hc⟩
    let u : (ZMod q)ˣ := hunit.unit
    have hu_val : (u.val : ZMod q) = ((γ 1 1 : ℤ) : ZMod q) := IsUnit.unit_spec hunit
    have hchi_sq : conj (χ u.val) * χ u.val = 1 := by
      rw [Complex.conj_mul', show ‖χ u.val‖ = 1 from χ.unit_norm_eq_one u]; norm_num
    have hstep : ∀ d : (ZMod q)ˣ,
        ((diamondOp q k d f : ℍ → ℂ) ∣[k] γ) = (diamondOp q k (d * u) f : ℍ → ℂ) := fun d => by
      have h1 : (liftDiamondMatrix q d * γ : SL(2, ℤ)) ∈ Gamma0 q :=
        mul_mem (liftDiamondMatrix_mem_gamma0 q d) hγ
      have h11 : (((liftDiamondMatrix q d * γ) 1 1 : ℤ) : ZMod q) =
          ((liftDiamondMatrix q (d * u) 1 1 : ℤ) : ZMod q) := by
        rw [liftDiamondMatrix_11]
        have hc0 : ((liftDiamondMatrix q d 1 0 : ℤ) : ZMod q) = 0 :=
          Gamma0_mem.mp (liftDiamondMatrix_mem_gamma0 q d)
        have hmul : (((liftDiamondMatrix q d * γ) 1 1 : ℤ) : ZMod q) =
            ((liftDiamondMatrix q d 1 0 : ℤ) : ZMod q) * ((γ 0 1 : ℤ) : ZMod q) +
              ((liftDiamondMatrix q d 1 1 : ℤ) : ZMod q) * ((γ 1 1 : ℤ) : ZMod q) := by
          simp [Matrix.mul_apply, Fin.sum_univ_two]
        rw [hmul, hc0, zero_mul, zero_add, liftDiamondMatrix_11, ← hu_val]; rfl
      have heq := gamma0SlashGamma1_eq_of_11 h1 (liftDiamondMatrix_mem_gamma0 q (d * u)) h11 f
      have hcoe := congrArg (fun g : CuspForm (Gamma1 q) k => (g : ℍ → ℂ)) heq
      simpa only [diamondOp_coe, gamma0SlashGamma1_coe, SlashAction.slash_mul] using hcoe
    ext z
    have hcoe_sum : ∀ (s : Finset (ZMod q)ˣ) (w : ℍ),
        ((∑ d ∈ s, conj (χ d.val) • diamondOp q k d f : CuspForm (Gamma1 q) k) : ℍ → ℂ) w =
          ∑ d ∈ s, conj (χ d.val) * diamondOp q k d f w := fun s w => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    simp only [ModularForm.SL_slash_apply, Pi.smul_apply, smul_eq_mul, smul_apply,
      hcoe_sum, Finset.sum_mul, Finset.mul_sum]
    have hterm : ∀ d : (ZMod q)ˣ,
        (q.totient : ℂ)⁻¹ * (conj (χ d.val) * diamondOp q k d f (γ • z)) *
            UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z ^ (-k) =
          χ ((γ 1 1 : ℤ) : ZMod q) * ((q.totient : ℂ)⁻¹ *
            (conj (χ (d * u).val) * diamondOp q k (d * u) f z)) := fun d => by
      have hd := congrFun (hstep d) z
      rw [ModularForm.SL_slash_apply] at hd
      simp only [Units.val_mul, map_mul, ← hu_val]
      calc (q.totient : ℂ)⁻¹ * (conj (χ d.val) * diamondOp q k d f (γ • z)) *
            UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z ^ (-k)
          = (q.totient : ℂ)⁻¹ * (conj (χ d.val) * (conj (χ u.val) * χ u.val)) *
            (diamondOp q k d f (γ • z) * UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z ^ (-k)) := by
              rw [hchi_sq, mul_one]; ring
        _ = χ u.val * ((q.totient : ℂ)⁻¹ * (conj (χ d.val) * conj (χ u.val) *
            diamondOp q k (d * u) f z)) := by rw [hd]; ring
    refine Fintype.sum_equiv (Equiv.mulRight u) _ _ fun d => ?_
    simpa only [Equiv.coe_mulRight, mul_assoc] using hterm d⟩

/-- Orthogonality of distinct nebentypus subspaces `S_k(Γ₁(q), χ₁) ⊥ S_k(Γ₁(q), χ₂)`. -/
theorem peterssonInnerNorm_nebentypus_eq_zero_of_ne {q : ℕ} [NeZero q] {k : ℤ}
    {χ₁ χ₂ : DirichletCharacter ℂ q} (hne : χ₁ ≠ χ₂)
    (f : nebentypusSubmodule q k χ₁) (g : nebentypusSubmodule q k χ₂) :
    peterssonInnerNorm (Gamma1 q) k f.1 g.1 = 0 := by
  have hex : ∃ d : (ZMod q)ˣ, χ₁ d.val ≠ χ₂ d.val := by
    by_contra hall; push Not at hall
    apply hne; ext x; exact hall x
  obtain ⟨d, hd⟩ := hex
  have hdf : diamondOp q k d f.1 = χ₁ d.val • f.1 := by
    ext z
    have h := congrFun (f.2 (liftDiamondMatrix q d) (liftDiamondMatrix_mem_gamma0 q d)) z
    change (diamondOp q k d f.1 : ℍ → ℂ) z = χ₁ d.val * f.1 z
    rw [diamondOp_coe]; simpa [liftDiamondMatrix_11] using h
  have hdg : diamondOp q k d g.1 = χ₂ d.val • g.1 := by
    ext z
    have h := congrFun (g.2 (liftDiamondMatrix q d) (liftDiamondMatrix_mem_gamma0 q d)) z
    change (diamondOp q k d g.1 : ℍ → ℂ) z = χ₂ d.val * g.1 z
    rw [diamondOp_coe]; simpa [liftDiamondMatrix_11] using h
  have heq : peterssonInnerNorm (Gamma1 q) k f.1 g.1 =
      (conj (χ₁ d.val) * χ₂ d.val) * peterssonInnerNorm (Gamma1 q) k f.1 g.1 := by
    have h := peterssonInnerNorm_diamondOp d f.1 g.1
    rw [hdf, hdg] at h
    change ⟪χ₁ d.val • f.1, χ₂ d.val • g.1⟫_ℂ = ⟪f.1, g.1⟫_ℂ at h
    rw [inner_smul_left, inner_smul_right, ← mul_assoc] at h
    exact h.symm
  have hne1 : conj (χ₁ d.val) * χ₂ d.val ≠ 1 := by
    intro h1
    have hsq : χ₁ d.val * conj (χ₁ d.val) = 1 := by
      rw [mul_comm, Complex.conj_mul', show ‖χ₁ d.val‖ = 1 from χ₁.unit_norm_eq_one d]; norm_num
    apply hd
    calc χ₁ d.val = χ₁ d.val * (conj (χ₁ d.val) * χ₂ d.val) := by rw [h1, mul_one]
      _ = (χ₁ d.val * conj (χ₁ d.val)) * χ₂ d.val := by ring
      _ = χ₂ d.val := by rw [hsq, one_mul]
  have h0 : (1 - conj (χ₁ d.val) * χ₂ d.val) * peterssonInnerNorm (Gamma1 q) k f.1 g.1 = 0 := by
    linear_combination heq
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne1.symm)

/-- Completeness of the nebentypus decomposition: `∑_χ (nebentypusProj q k χ f).1 = f`. -/
theorem sum_nebentypusProj_eq {q : ℕ} [NeZero q] {k : ℤ} (f : CuspForm (Gamma1 q) k) :
    ∑ χ : DirichletCharacter ℂ q, (nebentypusProj q k χ f).1 = f := by
  have htot_ne : (q.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
  simp only [nebentypusProj, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ d : (ZMod q)ˣ,
      (∑ χ : DirichletCharacter ℂ q, conj (χ d.val) • diamondOp q k d f) =
        (if d = 1 then (q.totient : ℂ) else 0) • diamondOp q k d f := fun d => by
    rw [← Finset.sum_smul]; congr 1
    have hconj : ∀ χ : DirichletCharacter ℂ q, conj (χ d.val) = χ (d⁻¹ : (ZMod q)ˣ).val := fun χ => by
      have hsq : χ d.val * conj (χ d.val) = 1 := by
        rw [mul_comm, Complex.conj_mul', show ‖χ d.val‖ = 1 from χ.unit_norm_eq_one d]; norm_num
      have hinv : χ (d⁻¹ : (ZMod q)ˣ).val * χ d.val = 1 := by rw [← map_mul, Units.inv_mul, map_one]
      calc conj (χ d.val) = (χ (d⁻¹ : (ZMod q)ˣ).val * χ d.val) * conj (χ d.val) := by rw [hinv, one_mul]
        _ = χ (d⁻¹ : (ZMod q)ˣ).val * (χ d.val * conj (χ d.val)) := by ring
        _ = χ (d⁻¹ : (ZMod q)ˣ).val := by rw [hsq, mul_one]
    simp_rw [hconj]
    rw [DirichletCharacter.sum_characters_eq ℂ (d⁻¹ : (ZMod q)ˣ).val]
    have hiff : (d⁻¹ : (ZMod q)ˣ).val = (1 : ZMod q) ↔ d = 1 := by
      rw [← Units.val_one, Units.val_inj, inv_eq_one]
    simp [hiff]
  simp_rw [hinner, ite_smul, zero_smul]
  rw [Finset.sum_ite_eq' Finset.univ (1 : (ZMod q)ˣ)]
  simp only [Finset.mem_univ, ↓reduceIte, smul_smul, inv_mul_cancel₀ htot_ne, one_smul]
  have h := gamma0SlashGamma1_eq_of_11 (liftDiamondMatrix_mem_gamma0 q 1) (one_mem (Gamma0 q))
    (by simp [liftDiamondMatrix_11]) f
  rw [show diamondOp q k 1 f = gamma0SlashGamma1 (liftDiamondMatrix q 1) (liftDiamondMatrix_mem_gamma0 q 1) f from rfl, h]
  ext z
  change (gamma0SlashGamma1 1 (one_mem (Gamma0 q)) f : ℍ → ℂ) z = f z
  rw [gamma0SlashGamma1_coe]; simp

/-- Parity vanishing: `S_k(Γ₁(q), χ) = {0}` whenever `χ (-1) ≠ (-1)^k`. -/
theorem eq_zero_of_nebentypus_parity_ne {q : ℕ} [NeZero q] {k : ℕ} {χ : DirichletCharacter ℂ q}
    (hχ : χ (-1) ≠ (-1 : ℂ) ^ k) (f : nebentypusSubmodule q (k : ℤ) χ) : f.1 = 0 := by
  have hneg_mem : (-1 : SL(2, ℤ)) ∈ Gamma0 q := by rw [Gamma0_mem]; simp
  ext z
  have h := congrFun (f.2 (-1 : SL(2, ℤ)) hneg_mem) z
  rw [ModularForm.SL_slash_apply, Pi.smul_apply, smul_eq_mul] at h
  have hden : UpperHalfPlane.denom ((-1 : SL(2, ℤ)) : GL (Fin 2) ℝ) z = -1 := by
    rw [denom_sl2z_apply]; simp
  have hsmul : ((-1 : SL(2, ℤ)) • z : ℍ) = z := by
    change (((-1 : SL(2, ℤ)) : GL (Fin 2) ℝ) • z) = z
    ext; rw [UpperHalfPlane.coe_smul_of_det_pos (by simp)]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom]
  have hpow : (-1 : ℂ) ^ (-(k : ℤ)) = (-1 : ℂ) ^ k := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
  rw [hden, hsmul, hpow] at h
  have h11 : (((-1 : SL(2, ℤ)) 1 1 : ℤ) : ZMod q) = -1 := by simp
  rw [h11] at h
  have h0 : (χ (-1) - (-1 : ℂ) ^ k) * f.1 z = 0 := by linear_combination -h
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hχ)

/-- Total `Γ₁(q)` Poincaré series `P_m^{Γ₁} = ∑_{χ : χ(-1) = (-1)^k} P_{m,χ} ∈ S_k(Γ₁(q))`. -/
noncomputable def poincareSeriesGamma1 (q : ℕ) [NeZero q] (k : ℕ) (hk : 3 ≤ k)
    (m : ℕ) (hm : 1 ≤ m) : CuspForm (Gamma1 q) (k : ℤ) :=
  ∑ χ : DirichletCharacter ℂ q,
    if hχ : χ (-1) = (-1 : ℂ) ^ k then (poincareSeriesChi q k hk χ hχ m hm).1 else 0

/-! ## 3. Concrete Non-Vacuity Witness (`non-vacuity witness check`) -/

/-- Witness: diamond operator `⟨1⟩` is unitary and fixes `Δ ∈ S₁₂(Γ₁(1))`. -/
example :
    peterssonInnerNorm (Gamma1 1) 12 (diamondOp 1 12 1 discriminantGamma1)
        (diamondOp 1 12 1 discriminantGamma1) =
      peterssonInnerNorm (Gamma1 1) 12 discriminantGamma1 discriminantGamma1 ∧
      ∑ χ : DirichletCharacter ℂ 1, (nebentypusProj 1 12 χ discriminantGamma1).1 =
        discriminantGamma1 :=
  ⟨peterssonInnerNorm_diamondOp 1 discriminantGamma1 discriminantGamma1,
    sum_nebentypusProj_eq discriminantGamma1⟩

end Foundations.LibGL2
