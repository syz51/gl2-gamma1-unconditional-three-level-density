/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-GL2` :
Holomorphic Poincaré series `P_{m,χ}(z)` for `Γ₀(q)` (even `k ≥ 4`) and `Γ₁(q)` with nebentypus
`χ` (`k ≥ 3`, `χ(-1) = (-1)^k`): local uniform convergence on compacta, holomorphicity
(`MDifferentiable`), exact nebentypus slash invariance, and cusp vanishing at every cusp.
-/
import Foundations.LibGL2.PoincareCosets
import Mathlib.Analysis.Complex.LocallyUniformLimit

set_option autoImplicit false

namespace Foundations.LibGL2

open Complex UpperHalfPlane ModularForm ModularGroup CongruenceSubgroup Matrix.SpecialLinearGroup
open EisensteinSeries Filter Set Topology FormalMath.ModularForms
open scoped MatrixGroups ModularForm Real ComplexConjugate BigOperators Manifold

/-! ## 1. Poincaré Series Summand, Convergence & Holomorphicity -/

/-- Individual term of the holomorphic Poincaré series `P_{m,χ}(z)`:
`conj (χ (γ 1 1)) * (denom γ z)^(-k) * exp(2πi m (γ • z))`. -/
noncomputable def poincareTerm (q k : ℕ) (χ : DirichletCharacter ℂ q) (m : ℕ)
    (γ : SL(2, ℤ)) (z : ℍ) : ℂ :=
  conj (χ ((γ 1 1 : ℤ) : ZMod q)) * (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z) ^ (-(k : ℤ)) *
    Complex.exp (2 * π * Complex.I * (m : ℂ) * ((γ • z : ℍ) : ℂ))

/-- The raw holomorphic Poincaré series `P_{m,χ}(z)` summed over `Γ̄_∞ \ Γ̄₀(q)`. -/
noncomputable def poincareSeriesFun (q k : ℕ) (χ : DirichletCharacter ℂ q) (m : ℕ) (z : ℍ) : ℂ :=
  ∑' r : PoincareBottomRow q, poincareTerm q k χ m (poincareRep r) z

lemma poincareTerm_T_zpow_mul (q k : ℕ) (χ : DirichletCharacter ℂ q) (m : ℕ)
    (n : ℤ) (γ : SL(2, ℤ)) (z : ℍ) :
    poincareTerm q k χ m (ModularGroup.T ^ n * γ) z = poincareTerm q k χ m γ z := by
  have hc : (ModularGroup.T ^ n * γ) 1 0 = γ 1 0 := by
    change ((ModularGroup.T ^ n).1 * γ.1) 1 0 = γ 1 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T_zpow]
  have hd : (ModularGroup.T ^ n * γ) 1 1 = γ 1 1 := by
    change ((ModularGroup.T ^ n).1 * γ.1) 1 1 = γ 1 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T_zpow]
  have hden : UpperHalfPlane.denom ((ModularGroup.T ^ n * γ : SL(2, ℤ)) : GL (Fin 2) ℝ) z =
      UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z := by
    rw [denom_sl2z_apply, denom_sl2z_apply, hc, hd]
  have hsmul : (((ModularGroup.T ^ n * γ) • z : ℍ) : ℂ) = (n : ℂ) + ((γ • z : ℍ) : ℂ) := by
    rw [mul_smul, UpperHalfPlane.modular_T_zpow_smul]
    simp
  have hexp : Complex.exp (2 * π * Complex.I * (m : ℂ) * ((n : ℂ) + ((γ • z : ℍ) : ℂ))) =
      Complex.exp (2 * π * Complex.I * (m : ℂ) * ((γ • z : ℍ) : ℂ)) := by
    rw [mul_add, Complex.exp_add]
    have h1 : Complex.exp (2 * π * Complex.I * (m : ℂ) * (n : ℂ)) = 1 := by
      have : 2 * π * Complex.I * (m : ℂ) * (n : ℂ) = (((m : ℤ) * n : ℤ) : ℂ) * (2 * π * Complex.I) := by
        push_cast; ring
      rw [this]; exact Complex.exp_int_mul_two_pi_mul_I ((m : ℤ) * n)
    rw [h1, one_mul]
  unfold poincareTerm
  rw [hd, hden, hsmul, hexp]

lemma poincareTerm_neg_one_mul {q k : ℕ} {χ : DirichletCharacter ℂ q}
    (hχ : χ (-1) = (-1 : ℂ) ^ k) (m : ℕ) (γ : SL(2, ℤ)) (z : ℍ) :
    poincareTerm q k χ m ((-1 : SL(2, ℤ)) * γ) z = poincareTerm q k χ m γ z := by
  have hc : ((-1 : SL(2, ℤ)) * γ) 1 0 = -(γ 1 0) := by simp
  have hd : ((-1 : SL(2, ℤ)) * γ) 1 1 = -(γ 1 1) := by simp
  have hden : UpperHalfPlane.denom (((-1 : SL(2, ℤ)) * γ : SL(2, ℤ)) : GL (Fin 2) ℝ) z =
      -(UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z) := by
    rw [denom_sl2z_apply, denom_sl2z_apply, hc, hd]; push_cast; ring
  have hsmul : ((-1 : SL(2, ℤ)) * γ) • z = γ • z := by
    rw [mul_smul]
    apply UpperHalfPlane.ext
    simp
  have hchi : conj (χ (((-(γ 1 1) : ℤ) : ZMod q))) = (-1 : ℂ) ^ k * conj (χ ((γ 1 1 : ℤ) : ZMod q)) := by
    rw [Int.cast_neg, show -((γ 1 1 : ℤ) : ZMod q) = (-1 : ZMod q) * ((γ 1 1 : ℤ) : ZMod q) by ring,
      map_mul, hχ, map_mul, map_pow, map_neg, map_one]
  have hpow : (-(UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z)) ^ (-(k : ℤ)) =
      (-1 : ℂ) ^ (-(k : ℤ)) * (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z) ^ (-(k : ℤ)) := by
    rw [show -(UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z) = (-1 : ℂ) * UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z by ring,
      mul_zpow]
  have hcancel : (-1 : ℂ) ^ k * (-1 : ℂ) ^ (-(k : ℤ)) = 1 := by
    rw [← zpow_natCast (-1 : ℂ) k, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), add_neg_cancel, zpow_zero]
  unfold poincareTerm
  rw [hd, hden, hsmul, hchi, hpow]
  calc (-1 : ℂ) ^ k * conj (χ ((γ 1 1 : ℤ) : ZMod q)) *
        ((-1 : ℂ) ^ (-(k : ℤ)) * (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z) ^ (-(k : ℤ))) *
        Complex.exp (2 * π * Complex.I * (m : ℂ) * ((γ • z : ℍ) : ℂ))
      = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ (-(k : ℤ))) *
        (conj (χ ((γ 1 1 : ℤ) : ZMod q)) * (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z) ^ (-(k : ℤ)) *
          Complex.exp (2 * π * Complex.I * (m : ℂ) * ((γ • z : ℍ) : ℂ))) := by ring
    _ = _ := by rw [hcancel, one_mul]

lemma poincareTerm_mul_right {q k : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (m : ℕ)
    {γ σ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 q) (hσ : σ ∈ Gamma0 q) (z : ℍ) :
    poincareTerm q k χ m γ (σ • z) * (UpperHalfPlane.denom (σ : GL (Fin 2) ℝ) z) ^ (-(k : ℤ)) =
      χ ((σ 1 1 : ℤ) : ZMod q) * poincareTerm q k χ m (γ * σ) z := by
  have hden := denom_sl2z_mul γ σ z
  have hd_mul : (((γ * σ) 1 1 : ℤ) : ZMod q) = ((γ 1 1 : ℤ) : ZMod q) * ((σ 1 1 : ℤ) : ZMod q) := by
    change (((γ.1 * σ.1) 1 1 : ℤ) : ZMod q) = _
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul, Gamma0_mem.mp hγ,
      zero_mul, zero_add]
  have hunit : IsUnit ((σ 1 1 : ℤ) : ZMod q) := by
    have hdet := σ.2; rw [Matrix.det_fin_two] at hdet
    have hcast := congrArg (Int.cast (R := ZMod q)) hdet
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_one, Gamma0_mem.mp hσ, mul_zero, sub_zero] at hcast
    exact isUnit_iff_exists_inv.mpr ⟨((σ 0 0 : ℤ) : ZMod q), by rw [mul_comm]; exact hcast⟩
  have hchi_unit : χ ((σ 1 1 : ℤ) : ZMod q) * conj (χ ((σ 1 1 : ℤ) : ZMod q)) = 1 := by
    rw [mul_comm, Complex.conj_mul',
      show ‖χ ((σ 1 1 : ℤ) : ZMod q)‖ = 1 from by simpa using χ.unit_norm_eq_one hunit.unit]
    norm_num
  unfold poincareTerm
  rw [hd_mul, map_mul, map_mul, hden, mul_zpow, mul_smul]
  calc conj (χ ((γ 1 1 : ℤ) : ZMod q)) * (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) ((σ • z : ℍ) : ℂ)) ^ (-(k : ℤ)) *
        Complex.exp (2 * π * Complex.I * (m : ℂ) * ((γ • (σ • z) : ℍ) : ℂ)) *
        (UpperHalfPlane.denom (σ : GL (Fin 2) ℝ) z) ^ (-(k : ℤ))
      = (χ ((σ 1 1 : ℤ) : ZMod q) * conj (χ ((σ 1 1 : ℤ) : ZMod q))) *
        (conj (χ ((γ 1 1 : ℤ) : ZMod q)) *
          ((UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) ((σ • z : ℍ) : ℂ)) ^ (-(k : ℤ)) *
            (UpperHalfPlane.denom (σ : GL (Fin 2) ℝ) z) ^ (-(k : ℤ))) *
          Complex.exp (2 * π * Complex.I * (m : ℂ) * ((γ • (σ • z) : ℍ) : ℂ))) := by
          rw [hchi_unit, one_mul]; ring
    _ = _ := by ring

/-- Pointwise exponential + denominator bound for `poincareTerm`. -/
lemma norm_poincareTerm_le_exp (q k : ℕ) (χ : DirichletCharacter ℂ q) (m : ℕ)
    (γ : SL(2, ℤ)) (z : ℍ) :
    ‖poincareTerm q k χ m γ z‖ ≤
      ‖UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z‖ ^ (-(k : ℤ)) *
        Real.exp (-2 * π * (m : ℝ) * (γ • z).im) := by
  unfold poincareTerm
  rw [norm_mul, norm_mul, RCLike.norm_conj, norm_zpow, Complex.norm_exp]
  have hchi : ‖χ ((γ 1 1 : ℤ) : ZMod q)‖ ≤ 1 := χ.norm_le_one _
  have hre : (2 * π * Complex.I * (m : ℂ) * ((γ • z : ℍ) : ℂ)).re = -2 * π * (m : ℝ) * (γ • z).im := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre]
  calc ‖χ ((γ 1 1 : ℤ) : ZMod q)‖ * ‖UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z‖ ^ (-(k : ℤ)) *
        Real.exp (-2 * π * (m : ℝ) * (γ • z).im)
      ≤ 1 * ‖UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z‖ ^ (-(k : ℤ)) *
        Real.exp (-2 * π * (m : ℝ) * (γ • z).im) := by gcongr
    _ = _ := by ring

lemma norm_poincareTerm_le (q k : ℕ) (χ : DirichletCharacter ℂ q) (m : ℕ)
    (γ : SL(2, ℤ)) (z : ℍ) :
    ‖poincareTerm q k χ m γ z‖ ≤ ‖UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z‖ ^ (-(k : ℤ)) := by
  refine (norm_poincareTerm_le_exp q k χ m γ z).trans ?_
  have hnonpos : -2 * π * (m : ℝ) * (γ • z).im ≤ 0 := by
    have h1 : (0 : ℝ) ≤ 2 * π * (m : ℝ) * (γ • z).im := by
      have := (γ • z).im_pos; positivity
    linarith
  exact mul_le_of_le_one_right (zpow_nonneg (norm_nonneg _) _) (Real.exp_le_one_iff.mpr hnonpos)

/-- Local uniform convergence of the Poincaré series on compacta of `ℍ` for `k ≥ 3`. -/
theorem poincareSeriesFun_tendstoLocallyUniformly (q : ℕ) {k : ℕ} (hk : 3 ≤ k)
    (χ : DirichletCharacter ℂ q) (m : ℕ) :
    TendstoLocallyUniformly
      (fun (s : Finset (PoincareBottomRow q)) z => ∑ r ∈ s, poincareTerm q k χ m (poincareRep r) z)
      (poincareSeriesFun q k χ m) atTop := by
  have hk' : (2 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 2 < k)
  have hbase : Summable fun r : PoincareBottomRow q =>
      ‖(![(poincareRep r * (1 : SL(2, ℤ))) 1 0, (poincareRep r * (1 : SL(2, ℤ))) 1 1] : Fin 2 → ℤ)‖ ^
        (-(k : ℝ)) := by
    refine (summable_bottomRowVec_rpow (1 : SL(2, ℤ)) hk').congr fun r => ?_
    rw [Real.rpow_neg (norm_nonneg _)]
  simp only [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨A, B, hB, HABK⟩ := subset_verticalStrip_of_isCompact hK
  refine (tendstoUniformlyOn_tsum
    (hu := hbase.mul_left (EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ^ (-(k : ℝ))))
    (fun r z hz => ?_)).mono HABK
  refine (norm_poincareTerm_le q k χ m (poincareRep r) z).trans ?_
  let v : Fin 2 → ℤ := ![(poincareRep r * (1 : SL(2, ℤ))) 1 0, (poincareRep r * (1 : SL(2, ℤ))) 1 1]
  have hden : ‖UpperHalfPlane.denom (poincareRep r : GL (Fin 2) ℝ) z‖ =
      ‖(v 0 : ℂ) * (z : ℂ) + (v 1 : ℂ)‖ := by
    rw [denom_sl2z_apply]; simp [v]
  rw [hden]
  have hbd := EisensteinSeries.summand_bound_of_mem_verticalStrip (k := (k : ℝ)) (by positivity) v hB hz
  have hzpow : ‖(v 0 : ℂ) * (z : ℂ) + (v 1 : ℂ)‖ ^ (-(k : ℤ)) =
      (‖(v 0 : ℂ) * (z : ℂ) + (v 1 : ℂ)‖ ^ (k : ℝ))⁻¹ := by
    rw [zpow_neg, zpow_natCast, Real.rpow_natCast]
  rw [hzpow, Real.rpow_neg (EisensteinSeries.r_pos _).le, Real.rpow_neg (norm_nonneg _), ← mul_inv]
  simpa [one_div, v, mul_comm, Real.mul_rpow (EisensteinSeries.r_pos _).le (norm_nonneg _)] using hbd

lemma summable_poincareTerm (q : ℕ) {k : ℕ} (hk : 3 ≤ k)
    (χ : DirichletCharacter ℂ q) (m : ℕ) (z : ℍ) :
    Summable fun r : PoincareBottomRow q => poincareTerm q k χ m (poincareRep r) z := by
  have hk' : (2 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 2 < k)
  have hbase : Summable fun r : PoincareBottomRow q =>
      (EisensteinSeries.r z ^ (k : ℝ))⁻¹ *
        (‖(![(poincareRep r * (1 : SL(2, ℤ))) 1 0,
          (poincareRep r * (1 : SL(2, ℤ))) 1 1] : Fin 2 → ℤ)‖ ^ (k : ℝ))⁻¹ :=
    (summable_bottomRowVec_rpow (1 : SL(2, ℤ)) hk').mul_left _
  refine Summable.of_norm_bounded hbase fun r => ?_
  refine (norm_poincareTerm_le q k χ m (poincareRep r) z).trans ?_
  let v : Fin 2 → ℤ := ![(poincareRep r * (1 : SL(2, ℤ))) 1 0, (poincareRep r * (1 : SL(2, ℤ))) 1 1]
  have hne : v ≠ 0 := bottomRowVec_mul_ne_zero (1 : SL(2, ℤ)) r
  have hden : ‖UpperHalfPlane.denom (poincareRep r : GL (Fin 2) ℝ) z‖ =
      ‖(v 0 : ℂ) * (z : ℂ) + (v 1 : ℂ)‖ := by
    rw [denom_sl2z_apply]; simp [v]
  rw [hden, zpow_neg, zpow_natCast, ← Real.rpow_natCast, ← mul_inv,
    ← Real.mul_rpow (EisensteinSeries.r_pos z).le (norm_nonneg v)]
  exact inv_anti₀ (Real.rpow_pos_of_pos (mul_pos (EisensteinSeries.r_pos z) (norm_pos_iff.mpr hne)) _)
    (Real.rpow_le_rpow (mul_nonneg (EisensteinSeries.r_pos z).le (norm_nonneg v))
      (EisensteinSeries.r_mul_max_le z hne) (by positivity))

/-- Holomorphicity (`MDifferentiable`) of `poincareSeriesFun q k χ m` for `k ≥ 3`. -/
theorem poincareSeriesFun_mdifferentiable (q : ℕ) {k : ℕ} (hk : 3 ≤ k)
    (χ : DirichletCharacter ℂ q) (m : ℕ) :
    MDiff (poincareSeriesFun q k χ m) := by
  have htlu : TendstoLocallyUniformlyOn
      (fun (s : Finset (PoincareBottomRow q)) =>
        ↑ₕ(fun z : ℍ => ∑ r ∈ s, poincareTerm q k χ m (poincareRep r) z))
      (↑ₕ(poincareSeriesFun q k χ m)) atTop {z : ℂ | 0 < z.im} := by
    rw [← upperHalfPlaneSet, ← range_coe, ← image_univ]
    apply TendstoLocallyUniformlyOn.comp (s := ⊤) _ _ _ (OpenPartialHomeomorph.continuousOn_symm _)
    · simp only [Set.top_eq_univ, tendstoLocallyUniformlyOn_univ]
      exact poincareSeriesFun_tendstoLocallyUniformly q hk χ m
    · simp only [IsOpenEmbedding.toOpenPartialHomeomorph_target, Set.top_eq_univ, mapsTo_range_iff,
        Set.mem_univ, forall_const]
  have hterm_diff : ∀ r : PoincareBottomRow q,
      DifferentiableOn ℂ (↑ₕ(poincareTerm q k χ m (poincareRep r))) {z : ℂ | 0 < z.im} := fun r => by
    let γ := poincareRep r
    let F : ℂ → ℂ := fun z =>
      conj (χ ((γ 1 1 : ℤ) : ZMod q)) * ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) ^ (-(k : ℤ)) *
        Complex.exp (2 * π * Complex.I * (m : ℂ) *
          (((γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ))))
    have hF_diff : DifferentiableOn ℂ F {z : ℂ | 0 < z.im} := by
      have hden_ne : ∀ z ∈ {w : ℂ | 0 < w.im}, (γ 1 0 : ℂ) * z + (γ 1 1 : ℂ) ≠ 0 := fun z hz => by
        have h := UpperHalfPlane.denom_ne_zero (γ : GL (Fin 2) ℝ) ⟨z, hz⟩
        rwa [denom_sl2z_apply] at h
      have hlin_num : DifferentiableOn ℂ (fun z : ℂ => (γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)) {z : ℂ | 0 < z.im} :=
        ((differentiableOn_const _).mul differentiableOn_id).add (differentiableOn_const _)
      have hlin_den : DifferentiableOn ℂ (fun z : ℂ => (γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) {z : ℂ | 0 < z.im} :=
        ((differentiableOn_const _).mul differentiableOn_id).add (differentiableOn_const _)
      have hzpow : DifferentiableOn ℂ (fun z : ℂ => ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) ^ (-(k : ℤ)))
          {z : ℂ | 0 < z.im} :=
        fun z hz => (hlin_den z hz).zpow (Or.inl (hden_ne z hz))
      refine ((differentiableOn_const _).mul hzpow).mul ?_
      exact DifferentiableOn.cexp ((differentiableOn_const _).mul (hlin_num.div hlin_den hden_ne))
    refine hF_diff.congr fun z hz => ?_
    lift z to ℍ using hz
    rw [comp_ofComplex]
    simp only [F, poincareTerm, denom_sl2z_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
    rfl
  have hdiff : DifferentiableOn ℂ (↑ₕ(poincareSeriesFun q k χ m)) {z : ℂ | 0 < z.im} := by
    refine htlu.differentiableOn (Eventually.of_forall fun s => ?_) isOpen_upperHalfPlaneSet
    have hsum_eq : (↑ₕ(fun z : ℍ => ∑ r ∈ s, poincareTerm q k χ m (poincareRep r) z)) =
        fun z : ℂ => ∑ r ∈ s, (↑ₕ(poincareTerm q k χ m (poincareRep r))) z := by
      ext z; simp [Function.comp_apply]
    rw [hsum_eq]
    exact DifferentiableOn.fun_sum fun r _ => hterm_diff r
  intro τ
  suffices DifferentiableAt ℂ (↑ₕ(poincareSeriesFun q k χ m)) τ.1 by
    convert MDifferentiableAt.comp τ (DifferentiableAt.mdifferentiableAt this) τ.mdifferentiable_coe
    exact funext fun z => (comp_ofComplex (poincareSeriesFun q k χ m) z).symm
  exact hdiff.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds τ.2)

/-! ## 2. Nebentypus Transformation Law & Cusp Vanishing -/

/-- Exact `Γ₀(q)` nebentypus slash transformation law for `poincareSeriesFun q k χ m`:
`P_{m,χ} ∣[k] σ = χ(σ 1 1) • P_{m,χ}` for all `σ ∈ Γ₀(q)`. -/
theorem poincareSeriesFun_slash_gamma0 {q : ℕ} [NeZero q] {k : ℕ} (_hk : 3 ≤ k)
    {χ : DirichletCharacter ℂ q} (hχ : χ (-1) = (-1 : ℂ) ^ k) (m : ℕ)
    {σ : SL(2, ℤ)} (hσ : σ ∈ Gamma0 q) :
    (poincareSeriesFun q k χ m ∣[(k : ℤ)] σ) =
      χ ((σ 1 1 : ℤ) : ZMod q) • poincareSeriesFun q k χ m := by
  ext z
  have hterm : ∀ r : PoincareBottomRow q,
      poincareTerm q k χ m (poincareRep ((bottomRowMulEquiv σ hσ).symm r)) (σ • z) *
        (UpperHalfPlane.denom (σ : GL (Fin 2) ℝ) z) ^ (-(k : ℤ)) =
      χ ((σ 1 1 : ℤ) : ZMod q) * poincareTerm q k χ m (poincareRep r) z := by
    intro r
    let r' := (bottomRowMulEquiv σ hσ).symm r
    have hr_eq : bottomRowOf (poincareRep r' * σ) (mul_mem (poincareRep_mem_gamma0 r') hσ) = r :=
      (bottomRowMulEquiv σ hσ).apply_symm_apply r
    rw [poincareTerm_mul_right m (poincareRep_mem_gamma0 r') hσ z]
    refine congrArg (χ ((σ 1 1 : ℤ) : ZMod q) * ·) ?_
    obtain ⟨s, n, hfac⟩ := eq_sign_T_zpow_mul_poincareRep
      (poincareRep r' * σ) (mul_mem (poincareRep_mem_gamma0 r') hσ)
    rw [hfac, hr_eq, mul_assoc]
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [poincareTerm_neg_one_mul hχ, poincareTerm_T_zpow_mul]
    · simp only [↓reduceIte, one_mul]
      rw [poincareTerm_T_zpow_mul]
  rw [ModularForm.SL_slash_apply, Pi.smul_apply, smul_eq_mul, poincareSeriesFun,
    ← tsum_mul_right, poincareSeriesFun, ← tsum_mul_left]
  refine (Equiv.tsum_eq (bottomRowMulEquiv σ hσ).symm _).symm.trans ?_
  exact tsum_congr hterm

/-- `Γ₁(q)` invariance of `poincareSeriesFun q k χ m`. -/
theorem poincareSeriesFun_slash_gamma1 {q : ℕ} [NeZero q] {k : ℕ} (hk : 3 ≤ k)
    {χ : DirichletCharacter ℂ q} (hχ : χ (-1) = (-1 : ℂ) ^ k) (m : ℕ)
    {σ : SL(2, ℤ)} (hσ : σ ∈ Gamma1 q) :
    (poincareSeriesFun q k χ m ∣[(k : ℤ)] σ) = poincareSeriesFun q k χ m := by
  have h0 : σ ∈ Gamma0 q := RamanujanPeterssonNebentypus.gamma1_le_gamma0 q hσ
  have hd : ((σ 1 1 : ℤ) : ZMod q) = 1 := ((Gamma1_mem q σ).mp hσ).2.1
  rw [poincareSeriesFun_slash_gamma0 hk hχ m h0, hd, map_one, one_smul]

/-- Vanishing of `poincareSeriesFun q k χ m ∣[k] α` at `i∞` for EVERY `α : SL(2, ℤ)`. -/
theorem poincareSeriesFun_isZeroAtImInfty_slash {q : ℕ} [NeZero q] {k : ℕ} (hk : 3 ≤ k)
    {χ : DirichletCharacter ℂ q} (hχ : χ (-1) = (-1 : ℂ) ^ k) {m : ℕ} (hm : 1 ≤ m)
    (α : SL(2, ℤ)) :
    IsZeroAtImInfty (poincareSeriesFun q k χ m ∣[(k : ℤ)] α) := by
  -- Step 1: `P ∣[k] α` is `q`-periodic because `α * T^(q * n) * α⁻¹ ∈ Γ(q) ≤ Γ₁(q)`.
  have hq_per : ∀ (n : ℤ) (z : ℍ),
      (poincareSeriesFun q k χ m ∣[(k : ℤ)] α) (ModularGroup.T ^ ((q : ℤ) * n) • z) =
        (poincareSeriesFun q k χ m ∣[(k : ℤ)] α) z := by
    intro n z
    have hmemG : α * ModularGroup.T ^ ((q : ℤ) * n) * α⁻¹ ∈ CongruenceSubgroup.Gamma q := by
      have hTn : ModularGroup.T ^ ((q : ℤ) * n) ∈ CongruenceSubgroup.Gamma q := by
        simpa [Int.natAbs_natCast] using
          ModularGroup_T_pow_mem_Gamma (q : ℤ) ((q : ℤ) * n) (dvd_mul_right _ _)
      exact (CongruenceSubgroup.Gamma_normal q).conj_mem _ hTn α
    have hmem1 : α * ModularGroup.T ^ ((q : ℤ) * n) * α⁻¹ ∈ Gamma1 q := by
      rw [CongruenceSubgroup.Gamma_mem] at hmemG
      rw [Gamma1_mem]
      exact ⟨hmemG.1, hmemG.2.2.2, hmemG.2.2.1⟩
    have hslash_eq : (poincareSeriesFun q k χ m ∣[(k : ℤ)] α) ∣[(k : ℤ)] (ModularGroup.T ^ ((q : ℤ) * n)) =
        poincareSeriesFun q k χ m ∣[(k : ℤ)] α := by
      calc (poincareSeriesFun q k χ m ∣[(k : ℤ)] α) ∣[(k : ℤ)] (ModularGroup.T ^ ((q : ℤ) * n))
          = poincareSeriesFun q k χ m ∣[(k : ℤ)] (α * ModularGroup.T ^ ((q : ℤ) * n)) :=
              (SlashAction.slash_mul (k : ℤ) _ _ _).symm
        _ = poincareSeriesFun q k χ m ∣[(k : ℤ)] ((α * ModularGroup.T ^ ((q : ℤ) * n) * α⁻¹) * α) := by
              congr 1; group
        _ = (poincareSeriesFun q k χ m ∣[(k : ℤ)] (α * ModularGroup.T ^ ((q : ℤ) * n) * α⁻¹)) ∣[(k : ℤ)] α :=
              SlashAction.slash_mul (k : ℤ) _ _ _
        _ = poincareSeriesFun q k χ m ∣[(k : ℤ)] α := by
              rw [poincareSeriesFun_slash_gamma1 hk hχ m hmem1]
    have hpt := congrFun hslash_eq z
    have hden1 : UpperHalfPlane.denom ((ModularGroup.T ^ ((q : ℤ) * n) : SL(2, ℤ)) : GL (Fin 2) ℝ) z = 1 := by
      rw [denom_sl2z_apply]; simp [ModularGroup.coe_T_zpow]
    rw [ModularForm.SL_slash_apply, hden1, one_zpow, mul_one] at hpt
    exact hpt
  -- Step 2: Uniform bound on `verticalStrip q 1`: `‖(P ∣[k] α) z‖ ≤ exp(-2π m y) + C * y^(-1/2)`.
  have hk_half : (2 : ℝ) < (k : ℝ) - 1 / 2 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hsum_v := summable_bottomRowVec_rpow (q := q) α hk_half
  let c₀ : ℝ := EisensteinSeries.r ⟨⟨(q : ℝ), 1⟩, zero_lt_one⟩
  have hc₀_pos : 0 < c₀ := EisensteinSeries.r_pos _
  let C : ℝ := (c₀ ^ ((k : ℝ) - 1 / 2))⁻¹ *
    ∑' r : PoincareBottomRow q,
      (‖(![(poincareRep r * α) 1 0, (poincareRep r * α) 1 1] : Fin 2 → ℤ)‖ ^ ((k : ℝ) - 1 / 2))⁻¹
  have hbound_strip : ∀ z : ℍ, z ∈ verticalStrip (q : ℝ) 1 →
      ‖(poincareSeriesFun q k χ m ∣[(k : ℤ)] α) z‖ ≤
        Real.exp (-2 * π * (m : ℝ) * z.im) + C * (z.im ^ (-(1 / 2 : ℝ))) := by
    intro z hz
    rw [ModularForm.SL_slash_apply, poincareSeriesFun, ← tsum_mul_right]
    have hterm_bd : ∀ r : PoincareBottomRow q,
        ‖poincareTerm q k χ m (poincareRep r) (α • z) *
            (UpperHalfPlane.denom (α : GL (Fin 2) ℝ) z) ^ (-(k : ℤ))‖ ≤
          if (poincareRep r * α) 1 0 = 0 then Real.exp (-2 * π * (m : ℝ) * z.im)
          else (c₀ ^ ((k : ℝ) - 1 / 2))⁻¹ *
            (‖(![(poincareRep r * α) 1 0, (poincareRep r * α) 1 1] : Fin 2 → ℤ)‖ ^
              ((k : ℝ) - 1 / 2))⁻¹ * (z.im ^ (-(1 / 2 : ℝ))) := by
      intro r
      have hden := denom_sl2z_mul (poincareRep r) α z
      have h1 : ‖poincareTerm q k χ m (poincareRep r) (α • z) *
            (UpperHalfPlane.denom (α : GL (Fin 2) ℝ) z) ^ (-(k : ℤ))‖ ≤
          ‖UpperHalfPlane.denom ((poincareRep r * α : SL(2, ℤ)) : GL (Fin 2) ℝ) z‖ ^ (-(k : ℤ)) *
            Real.exp (-2 * π * (m : ℝ) * ((poincareRep r * α) • z).im) := by
        rw [norm_mul, norm_zpow]
        calc ‖poincareTerm q k χ m (poincareRep r) (α • z)‖ *
              ‖UpperHalfPlane.denom (α : GL (Fin 2) ℝ) z‖ ^ (-(k : ℤ))
            ≤ (‖UpperHalfPlane.denom (poincareRep r : GL (Fin 2) ℝ) ((α • z : ℍ) : ℂ)‖ ^ (-(k : ℤ)) *
                Real.exp (-2 * π * (m : ℝ) * (poincareRep r • (α • z)).im)) *
                ‖UpperHalfPlane.denom (α : GL (Fin 2) ℝ) z‖ ^ (-(k : ℤ)) := by
              gcongr; exact norm_poincareTerm_le_exp q k χ m (poincareRep r) (α • z)
          _ = (‖UpperHalfPlane.denom (poincareRep r : GL (Fin 2) ℝ) ((α • z : ℍ) : ℂ)‖ *
                ‖UpperHalfPlane.denom (α : GL (Fin 2) ℝ) z‖) ^ (-(k : ℤ)) *
                Real.exp (-2 * π * (m : ℝ) * ((poincareRep r * α) • z).im) := by
              rw [mul_zpow, mul_smul]; ring
          _ = _ := by rw [← norm_mul, ← hden]
      split_ifs with hc0
      · have hden1 : ‖UpperHalfPlane.denom ((poincareRep r * α : SL(2, ℤ)) : GL (Fin 2) ℝ) z‖ = 1 := by
          have hdet := (poincareRep r * α).2
          rw [Matrix.det_fin_two, hc0, mul_zero, sub_zero] at hdet
          have hd1 : |(poincareRep r * α) 1 1| = 1 := by
            rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
          rw [denom_sl2z_apply, hc0]
          simp only [Int.cast_zero, zero_mul, zero_add, Complex.norm_intCast]
          exact_mod_cast hd1
        have him : ((poincareRep r * α) • z).im = z.im := by
          have h := UpperHalfPlane.im_smul_eq_div_normSq
            (((poincareRep r * α : SL(2, ℤ)) : GL (Fin 2) ℝ)) z
          rw [Complex.normSq_eq_norm_sq, hden1] at h
          simpa using h
        rw [hden1, one_zpow, one_mul, him] at h1
        exact h1
      · refine h1.trans ?_
        have hnonpos : -2 * π * (m : ℝ) * ((poincareRep r * α) • z).im ≤ 0 := by
          have hpos : (0 : ℝ) ≤ 2 * π * (m : ℝ) * ((poincareRep r * α) • z).im := by
            have := ((poincareRep r * α) • z).im_pos; positivity
          linarith
        refine (mul_le_of_le_one_right (zpow_nonneg (norm_nonneg _) _)
          (Real.exp_le_one_iff.mpr hnonpos)).trans ?_
        let v : Fin 2 → ℤ := ![(poincareRep r * α) 1 0, (poincareRep r * α) 1 1]
        have hne : v ≠ 0 := bottomRowVec_mul_ne_zero α r
        have hden_v : ‖UpperHalfPlane.denom ((poincareRep r * α : SL(2, ℤ)) : GL (Fin 2) ℝ) z‖ =
            ‖(v 0 : ℂ) * (z : ℂ) + (v 1 : ℂ)‖ := by
          rw [denom_sl2z_apply]; simp [v]
        have hden_pos : 0 < ‖UpperHalfPlane.denom ((poincareRep r * α : SL(2, ℤ)) : GL (Fin 2) ℝ) z‖ :=
          norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero ((poincareRep r * α : SL(2, ℤ)) : GL (Fin 2) ℝ) z)
        have him_le : z.im ≤ ‖UpperHalfPlane.denom ((poincareRep r * α : SL(2, ℤ)) : GL (Fin 2) ℝ) z‖ := by
          have hc_ge : (1 : ℝ) ≤ |((poincareRep r * α) 1 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hc0
          calc z.im = 1 * z.im := (one_mul _).symm
            _ ≤ |((poincareRep r * α) 1 0 : ℝ)| * z.im := by gcongr
            _ = |(UpperHalfPlane.denom ((poincareRep r * α : SL(2, ℤ)) : GL (Fin 2) ℝ) z).im| := by
                rw [denom_sl2z_apply]; simp [abs_mul, abs_of_pos z.im_pos]
            _ ≤ ‖UpperHalfPlane.denom ((poincareRep r * α : SL(2, ℤ)) : GL (Fin 2) ℝ) z‖ :=
                Complex.abs_im_le_norm _
        have hr_le : c₀ * ‖v‖ ≤ ‖UpperHalfPlane.denom ((poincareRep r * α : SL(2, ℤ)) : GL (Fin 2) ℝ) z‖ := by
          rw [hden_v]
          have h1' := EisensteinSeries.r_mul_max_le z hne
          have h2' := EisensteinSeries.r_lower_bound_on_verticalStrip z (A := (q : ℝ)) (B := 1) zero_lt_one hz
          exact (mul_le_mul_of_nonneg_right h2' (norm_nonneg v)).trans h1'
        have hsplit : ‖UpperHalfPlane.denom ((poincareRep r * α : SL(2, ℤ)) : GL (Fin 2) ℝ) z‖ ^ (-(k : ℤ)) =
            (‖UpperHalfPlane.denom ((poincareRep r * α : SL(2, ℤ)) : GL (Fin 2) ℝ) z‖ ^ ((k : ℝ) - 1 / 2))⁻¹ *
              (‖UpperHalfPlane.denom ((poincareRep r * α : SL(2, ℤ)) : GL (Fin 2) ℝ) z‖ ^ (1 / 2 : ℝ))⁻¹ := by
          rw [← Real.rpow_intCast, ← Real.rpow_neg hden_pos.le, ← Real.rpow_neg hden_pos.le,
            ← Real.rpow_add hden_pos]
          congr 1; push_cast; ring
        rw [hsplit, Real.rpow_neg z.im_pos.le]
        have hle1 : (‖UpperHalfPlane.denom ((poincareRep r * α : SL(2, ℤ)) : GL (Fin 2) ℝ) z‖ ^ ((k : ℝ) - 1 / 2))⁻¹ ≤
            (c₀ ^ ((k : ℝ) - 1 / 2))⁻¹ * (‖v‖ ^ ((k : ℝ) - 1 / 2))⁻¹ := by
          rw [← mul_inv, ← Real.mul_rpow hc₀_pos.le (norm_nonneg v)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (mul_pos hc₀_pos (norm_pos_iff.mpr hne)) _)
            (Real.rpow_le_rpow (mul_nonneg hc₀_pos.le (norm_nonneg v)) hr_le (by linarith))
        have hle2 : (‖UpperHalfPlane.denom ((poincareRep r * α : SL(2, ℤ)) : GL (Fin 2) ℝ) z‖ ^ (1 / 2 : ℝ))⁻¹ ≤
            (z.im ^ (1 / 2 : ℝ))⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos z.im_pos _)
            (Real.rpow_le_rpow z.im_pos.le him_le (by norm_num))
        exact mul_le_mul hle1 hle2 (by positivity) (by positivity)
    have huniq : ∀ r₁ r₂ : PoincareBottomRow q,
        (poincareRep r₁ * α) 1 0 = 0 → (poincareRep r₂ * α) 1 0 = 0 → r₁ = r₂ := by
      intro r₁ r₂ h1 h2
      have hd1 : (poincareRep r₁ * α) 1 1 = 1 ∨ (poincareRep r₁ * α) 1 1 = -1 := by
        have hdet := (poincareRep r₁ * α).2
        rw [Matrix.det_fin_two, h1, mul_zero, sub_zero] at hdet
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
      have hd2 : (poincareRep r₂ * α) 1 1 = 1 ∨ (poincareRep r₂ * α) 1 1 = -1 := by
        have hdet := (poincareRep r₂ * α).2
        rw [Matrix.det_fin_two, h2, mul_zero, sub_zero] at hdet
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
      have hpm : (poincareRep r₁ * α) 1 1 = (poincareRep r₂ * α) 1 1 ∨
          (poincareRep r₁ * α) 1 1 = -((poincareRep r₂ * α) 1 1) := by
        rcases hd1 with h | h <;> rcases hd2 with h' | h' <;> simp [h, h']
      rcases hpm with heq | hneg
      · obtain ⟨n, hn⟩ := sl2z_eq_T_zpow_mul_of_bottomRow (h1.trans h2.symm) heq
        have hrep : poincareRep r₁ = ModularGroup.T ^ n * poincareRep r₂ := by
          have := congrArg (· * α⁻¹) hn; simpa [mul_assoc] using this
        have hmem2 : ModularGroup.T ^ n * poincareRep r₂ ∈ Gamma0 q := hrep ▸ poincareRep_mem_gamma0 r₁
        have hbot : bottomRowOf (poincareRep r₁) (poincareRep_mem_gamma0 r₁) =
            bottomRowOf (ModularGroup.T ^ n * poincareRep r₂) hmem2 := by simp only [hrep]
        rw [bottomRowOf_T_zpow_mul n (poincareRep_mem_gamma0 r₂) hmem2,
          bottomRowOf_poincareRep, bottomRowOf_poincareRep] at hbot
        exact hbot
      · have h1' : ((-1 : SL(2, ℤ)) * (poincareRep r₁ * α)) 1 0 = (poincareRep r₂ * α) 1 0 := by
          rw [neg_one_mul]; change -((poincareRep r₁ * α) 1 0) = _; rw [h1, h2, neg_zero]
        have h2' : ((-1 : SL(2, ℤ)) * (poincareRep r₁ * α)) 1 1 = (poincareRep r₂ * α) 1 1 := by
          rw [neg_one_mul]; change -((poincareRep r₁ * α) 1 1) = _; rw [hneg, neg_neg]
        obtain ⟨n, hn⟩ := sl2z_eq_T_zpow_mul_of_bottomRow h1' h2'
        have hrep : (-1 : SL(2, ℤ)) * poincareRep r₁ = ModularGroup.T ^ n * poincareRep r₂ := by
          have := congrArg (· * α⁻¹) hn; simpa [mul_assoc] using this
        have hmem1 : (-1 : SL(2, ℤ)) * poincareRep r₁ ∈ Gamma0 q :=
          mul_mem (by rw [Gamma0_mem]; simp) (poincareRep_mem_gamma0 r₁)
        have hmem2 : ModularGroup.T ^ n * poincareRep r₂ ∈ Gamma0 q := hrep ▸ hmem1
        have hbot : bottomRowOf ((-1 : SL(2, ℤ)) * poincareRep r₁) hmem1 =
            bottomRowOf (ModularGroup.T ^ n * poincareRep r₂) hmem2 := by simp only [hrep]
        rw [bottomRowOf_neg_one_mul (poincareRep_mem_gamma0 r₁) hmem1,
          bottomRowOf_T_zpow_mul n (poincareRep_mem_gamma0 r₂) hmem2,
          bottomRowOf_poincareRep, bottomRowOf_poincareRep] at hbot
        exact hbot
    let b0 (r : PoincareBottomRow q) : ℝ :=
      if (poincareRep r * α) 1 0 = 0 then Real.exp (-2 * π * (m : ℝ) * z.im) else 0
    let b1 (r : PoincareBottomRow q) : ℝ :=
      (c₀ ^ ((k : ℝ) - 1 / 2))⁻¹ *
        (‖(![(poincareRep r * α) 1 0, (poincareRep r * α) 1 1] : Fin 2 → ℤ)‖ ^
          ((k : ℝ) - 1 / 2))⁻¹ * (z.im ^ (-(1 / 2 : ℝ)))
    have hb0_sum : Summable b0 ∧ ∑' r, b0 r ≤ Real.exp (-2 * π * (m : ℝ) * z.im) := by
      by_cases hex : ∃ r₀ : PoincareBottomRow q, (poincareRep r₀ * α) 1 0 = 0
      · obtain ⟨r₀, hr₀⟩ := hex
        have heq : b0 = Function.update (fun _ => (0 : ℝ)) r₀ (Real.exp (-2 * π * (m : ℝ) * z.im)) := by
          ext r
          by_cases hr : r = r₀
          · subst hr; simp only [b0, hr₀, ↓reduceIte, Function.update_self]
          · have hne : (poincareRep r * α) 1 0 ≠ 0 := fun h => hr (huniq r r₀ h hr₀)
            simp only [b0, hne, ↓reduceIte, Function.update_of_ne hr]
        rw [heq]
        exact ⟨summable_of_ne_finset_zero (s := {r₀}) fun r hr => by simp_all,
          by rw [tsum_eq_single r₀ (fun r hr => by simp [hr])]; simp⟩
      · push Not at hex
        have heq : b0 = fun _ => (0 : ℝ) := by ext r; simp only [b0, hex r, ↓reduceIte]
        rw [heq]
        exact ⟨summable_zero, by rw [tsum_zero]; exact (Real.exp_pos _).le⟩
    have hb1_sum : Summable b1 :=
      (hsum_v.mul_left (c₀ ^ ((k : ℝ) - 1 / 2))⁻¹).mul_right (z.im ^ (-(1 / 2 : ℝ)))
    have hmaj_sum : Summable fun r => b0 r + b1 r := hb0_sum.1.add hb1_sum
    have hterm_le : ∀ r,
        ‖poincareTerm q k χ m (poincareRep r) (α • z) *
            (UpperHalfPlane.denom (α : GL (Fin 2) ℝ) z) ^ (-(k : ℤ))‖ ≤
          b0 r + b1 r := fun r => by
      refine (hterm_bd r).trans ?_
      by_cases hc0 : (poincareRep r * α) 1 0 = 0
      · simp only [hc0, ↓reduceIte, b0]
        have hb1_nn : 0 ≤ b1 r := by positivity
        linarith
      · simp only [hc0, ↓reduceIte, b0, zero_add]; exact le_rfl
    have hnorm_sum : Summable fun r =>
        ‖poincareTerm q k χ m (poincareRep r) (α • z) *
            (UpperHalfPlane.denom (α : GL (Fin 2) ℝ) z) ^ (-(k : ℤ))‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hmaj_sum
    calc ‖∑' r : PoincareBottomRow q,
            poincareTerm q k χ m (poincareRep r) (α • z) *
              (UpperHalfPlane.denom (α : GL (Fin 2) ℝ) z) ^ (-(k : ℤ))‖
        ≤ ∑' r : PoincareBottomRow q,
            ‖poincareTerm q k χ m (poincareRep r) (α • z) *
              (UpperHalfPlane.denom (α : GL (Fin 2) ℝ) z) ^ (-(k : ℤ))‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' r : PoincareBottomRow q, (b0 r + b1 r) :=
          hnorm_sum.tsum_le_tsum hterm_le hmaj_sum
      _ = (∑' r, b0 r) + (∑' r, b1 r) := hb0_sum.1.tsum_add hb1_sum
      _ ≤ Real.exp (-2 * π * (m : ℝ) * z.im) + C * (z.im ^ (-(1 / 2 : ℝ))) := by
          have hb1_eq : ∑' r, b1 r = C * (z.im ^ (-(1 / 2 : ℝ))) := by
            simp only [b1, C, tsum_mul_right, tsum_mul_left]
          rw [hb1_eq]; linarith [hb0_sum.2]
  -- Step 3: Shift any `z` with `1 ≤ z.im` into `verticalStrip q 1` via `ModularGroup_T_zpow_mem_verticalStrip`.
  rw [IsZeroAtImInfty, Filter.ZeroAtFilter, tendsto_zero_iff_norm_tendsto_zero]
  have htend_rhs : Tendsto (fun z : ℍ => Real.exp (-2 * π * (m : ℝ) * z.im) + C * (z.im ^ (-(1 / 2 : ℝ))))
      atImInfty (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ => Real.exp (-2 * π * (m : ℝ) * y)) atTop (𝓝 0) := by
      have hm_pos : (0 : ℝ) < 2 * π * (m : ℝ) := by
        have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        positivity
      have hlin : Tendsto (fun y : ℝ => -(2 * π * (m : ℝ) * y)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop hm_pos tendsto_id)
      refine (Real.tendsto_exp_atBot.comp hlin).congr fun y => ?_
      dsimp only [Function.comp_apply]; congr 1; ring
    have h2 : Tendsto (fun y : ℝ => C * (y ^ (-(1 / 2 : ℝ)))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C
    have hsum : Tendsto (fun y : ℝ => Real.exp (-2 * π * (m : ℝ) * y) + C * (y ^ (-(1 / 2 : ℝ))))
        atTop (𝓝 0) := by
      simpa only [add_zero] using h1.add h2
    exact hsum.comp tendsto_comap
  refine squeeze_zero_norm' ?_ htend_rhs
  have hev : ∀ᶠ z : ℍ in atImInfty, (1 : ℝ) ≤ z.im :=
    preimage_mem_comap (Ici_mem_atTop (1 : ℝ))
  filter_upwards [hev] with z hz1
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  obtain ⟨n, hn⟩ := UpperHalfPlane.ModularGroup_T_zpow_mem_verticalStrip z
    (Nat.pos_of_ne_zero (NeZero.ne q))
  let z' : ℍ := ModularGroup.T ^ ((q : ℤ) * n) • z
  have hz'_im : z'.im = z.im := by
    simp only [z', UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.vadd_im]
  have hz'_strip : z' ∈ verticalStrip (q : ℝ) 1 := ⟨hn.1, by simpa [hz'_im] using hz1⟩
  rw [← hq_per n z, ← hz'_im]
  exact hbound_strip z' hz'_strip

/-! ## 3. Packaged Poincaré Series in `S_k(Γ₁(q), χ)` and `S_k(Γ₀(q))` -/

/-- Holomorphic Poincaré series `P_{m,χ} ∈ S_k(Γ₁(q), χ)` for `q ≥ 1`, `k ≥ 3`,
`χ(-1) = (-1)^k`, and `m ≥ 1`. -/
noncomputable def poincareSeriesChi (q : ℕ) [NeZero q] (k : ℕ) (hk : 3 ≤ k)
    (χ : DirichletCharacter ℂ q) (hχ : χ (-1) = (-1 : ℂ) ^ k) (m : ℕ) (hm : 1 ≤ m) :
    nebentypusSubmodule q (k : ℤ) χ :=
  ⟨{ toFun := poincareSeriesFun q k χ m
     slash_action_eq' := fun g hg => by
       rcases hg with ⟨σ, hσ, rfl⟩
       exact poincareSeriesFun_slash_gamma1 hk hχ m hσ
     holo' := poincareSeriesFun_mdifferentiable q hk χ m
     zero_at_cusps' := fun {c} hc => by
       have hcSL : IsCusp c 𝒮ℒ := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc
       exact (OnePoint.isZeroAt_iff_forall_SL2Z hcSL).mpr fun α _ =>
         poincareSeriesFun_isZeroAtImInfty_slash hk hχ hm α },
   fun σ hσ => poincareSeriesFun_slash_gamma0 hk hχ m hσ⟩

@[simp]
lemma poincareSeriesChi_apply (q : ℕ) [NeZero q] (k : ℕ) (hk : 3 ≤ k)
    (χ : DirichletCharacter ℂ q) (hχ : χ (-1) = (-1 : ℂ) ^ k) (m : ℕ) (hm : 1 ≤ m) (z : ℍ) :
    (poincareSeriesChi q k hk χ hχ m hm).1 z = poincareSeriesFun q k χ m z := rfl

/-- Holomorphic Poincaré series `P_m ∈ S_k(Γ₀(q))` for `q ≥ 1`, even `k ≥ 4`, and `m ≥ 1`. -/
noncomputable def poincareSeriesGamma0 (q : ℕ) [NeZero q] (k : ℕ) (hk : 3 ≤ k) (heven : Even k)
    (m : ℕ) (hm : 1 ≤ m) : CuspForm (Gamma0 q) (k : ℤ) :=
  (gamma0EquivNebentypusOne q (k : ℤ)).symm
    (poincareSeriesChi q k hk 1 (by rw [heven.neg_one_pow, MulChar.one_apply isUnit_one.neg]) m hm)

@[simp]
lemma poincareSeriesGamma0_apply (q : ℕ) [NeZero q] (k : ℕ) (hk : 3 ≤ k) (heven : Even k)
    (m : ℕ) (hm : 1 ≤ m) (z : ℍ) :
    poincareSeriesGamma0 q k hk heven m hm z = poincareSeriesFun q k 1 m z := rfl

/-! ## 4. Concrete Non-Vacuity Witness (`non-vacuity witness check`) -/

/-- Witness: `P_1` at level `1`, weight `12` is a genuine cusp form in `S₁₂(Γ₀(1))`. -/
example :
    (poincareSeriesGamma0 1 12 (by omega) ⟨6, rfl⟩ 1 le_rfl : ℍ → ℂ) =
      poincareSeriesFun 1 12 1 1 :=
  funext (poincareSeriesGamma0_apply 1 12 (by omega) ⟨6, rfl⟩ 1 le_rfl)

end Foundations.LibGL2
