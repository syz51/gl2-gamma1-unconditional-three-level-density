/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Foundations.LibGL2.DeshouillersIwaniec
import Foundations.LibGL2.LFunctionFE

set_option autoImplicit false

namespace Foundations.LibGL2Gamma1.ExplicitFormula

open Complex UpperHalfPlane ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open Filter Asymptotics MeasureTheory Set
open FormalMath.ModularForms Foundations.LibGL2
open scoped MatrixGroups ModularForm Real Pointwise ComplexConjugate Topology

/-! ## 1. Conjugate Cusp Form `f̄` on `Gamma1 q` and Nebentypus `χ ↦ χ⁻¹` -/

lemma reflectionGL_det_neg : (reflectionGL.det : ℝ) < 0 := by
  change (!![(-1 : ℝ), 0; 0, 1]).det < 0
  rw [Matrix.det_fin_two_of]; norm_num

lemma reflectionGL_sigma : UpperHalfPlane.σ reflectionGL = Complex.conjCAE := by
  unfold UpperHalfPlane.σ
  exact ite_eq_right (not_lt.mpr reflectionGL_det_neg.le)

lemma reflectionGL_inv_eq : reflectionGL⁻¹ = reflectionGL := by
  apply mul_left_cancel (a := reflectionGL); rw [mul_inv_cancel]
  apply Units.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp [reflectionGL, Matrix.mul_apply]

lemma reflectionGL_conj_gamma1 (q : ℕ) :
    (Gamma1 q : Subgroup (GL (Fin 2) ℝ)) ≤
      ConjAct.toConjAct reflectionGL⁻¹ • (Gamma1 q : Subgroup (GL (Fin 2) ℝ)) := by
  intro g hg
  rcases hg with ⟨γ, hγ, rfl⟩
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, map_inv, inv_inv, ConjAct.toConjAct_smul]
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h := γ.2; rw [Matrix.det_fin_two] at h; exact h
  let δ : SL(2, ℤ) := ⟨!![γ 0 0, -γ 0 1; -γ 1 0, γ 1 1], by rw [Matrix.det_fin_two_of]; linarith⟩
  have hγm := (Gamma1_mem q γ).mp hγ
  have hδ : δ ∈ Gamma1 q := by
    rw [Gamma1_mem]; simp [δ, hγm.1, hγm.2.1, hγm.2.2]
  refine ⟨δ, hδ, ?_⟩
  rw [reflectionGL_inv_eq]
  have hval : ∀ (τ : SL(2, ℤ)) r s, ((Matrix.SpecialLinearGroup.mapGL ℝ τ).val) r s = (τ.1 r s : ℝ) :=
    fun _ _ _ => rfl
  apply Units.ext; ext i j
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hval]
  fin_cases i <;> fin_cases j <;> simp [reflectionGL, δ]

/-- Conjugate cusp form `f̄(τ) = conj (f (-conj τ))` on `CuspForm (Gamma1 q) k`. -/
noncomputable def conjCuspFormGamma1 {q : ℕ} {k : ℤ} (f : CuspForm (Gamma1 q) k) :
    CuspForm (Gamma1 q) k :=
  CuspForm.restrict (reflectionGL_conj_gamma1 q) (CuspForm.translate f reflectionGL)

lemma reflectionGL_smul_coe (τ : ℍ) : ((reflectionGL • τ : ℍ) : ℂ) = -conj (τ : ℂ) := by
  rw [UpperHalfPlane.coe_smul, reflectionGL_sigma]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, reflectionGL]

lemma conjCuspFormGamma1_apply {q : ℕ} {k : ℤ} (f : CuspForm (Gamma1 q) k) (τ : ℍ) :
    conjCuspFormGamma1 f τ = conj (f (reflectionGL • τ)) := by
  change ((f : ℍ → ℂ) ∣[k] reflectionGL) τ = _
  rw [ModularForm.slash_apply, reflectionGL_sigma]
  have hdet : |(reflectionGL.det : ℝ)| = 1 := by
    change |(!![(-1 : ℝ), 0; 0, 1]).det| = 1
    rw [Matrix.det_fin_two_of]; norm_num
  have hden : UpperHalfPlane.denom reflectionGL τ = 1 := by
    simp [UpperHalfPlane.denom, reflectionGL]
  rw [hdet, hden]; simp

/-- Exact `q`-expansion conjugation: `a_n(f̄) = conj (a_n(f))` for all `n : ℕ`. -/
theorem coeff_conjCuspFormGamma1 {q : ℕ} {k : ℤ} (f : CuspForm (Gamma1 q) k) (n : ℕ) :
    RamanujanPeterssonNebentypus.coeff (conjCuspFormGamma1 f) n =
      conj (RamanujanPeterssonNebentypus.coeff f n) := by
  let c : ℕ → ℂ := fun m => conj (RamanujanPeterssonNebentypus.coeff f m)
  suffices hsum : ∀ τ : ℍ,
      HasSum (fun m => c m • Function.Periodic.qParam 1 τ ^ m) (conjCuspFormGamma1 f τ) by
    exact (ModularFormClass.qExpansion_coeff_unique one_pos (one_mem_strictPeriods_gamma1 q) hsum n).symm
  intro τ
  rw [conjCuspFormGamma1_apply]
  have hq := ModularForm.hasSum_qExpansion f one_pos (one_mem_strictPeriods_gamma1 q) (reflectionGL • τ)
  have hqparam : conj (Function.Periodic.qParam 1 ((reflectionGL • τ : ℍ) : ℂ)) =
      Function.Periodic.qParam 1 (τ : ℂ) := by
    unfold Function.Periodic.qParam
    rw [← Complex.exp_conj, reflectionGL_smul_coe]
    congr 1
    simp only [Complex.ofReal_one, div_one, map_mul, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I, map_neg, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  have hconj : HasSum (fun m => conj ((qExpansion 1 f).coeff m •
      Function.Periodic.qParam 1 ((reflectionGL • τ : ℍ) : ℂ) ^ m))
      (conj (f (reflectionGL • τ))) :=
    hq.map (starRingEnd ℂ).toAddMonoidHom Complex.continuous_conj
  refine hconj.congr_fun fun m => ?_
  simp only [c, RamanujanPeterssonNebentypus.coeff, smul_eq_mul, map_mul, map_pow, hqparam]

lemma normHeckeCoeffGamma1_conj {q : ℕ} {k : ℤ} (f : CuspForm (Gamma1 q) k) (n : ℕ) :
    normHeckeCoeffGamma1 (conjCuspFormGamma1 f) n = conj (normHeckeCoeffGamma1 f n) := by
  unfold normHeckeCoeffGamma1
  split_ifs with hn
  · simp
  · rw [coeff_conjCuspFormGamma1, map_div₀, Complex.conj_ofReal]

/-- `conjCuspFormGamma1` maps `nebentypusSubmodule q k χ` into `nebentypusSubmodule q k χ⁻¹`. -/
lemma hasNebentypus_conjCuspFormGamma1 {q : ℕ} [NeZero q] {k : ℤ} {χ : DirichletCharacter ℂ q}
    (f : nebentypusSubmodule q k χ) :
    HasNebentypus χ⁻¹ (conjCuspFormGamma1 f.1) := by
  intro σ hσ
  have hdet : σ 0 0 * σ 1 1 - σ 0 1 * σ 1 0 = 1 := by
    have h := σ.2; rw [Matrix.det_fin_two] at h; exact h
  let δ : SL(2, ℤ) := ⟨!![σ 0 0, -σ 0 1; -σ 1 0, σ 1 1], by rw [Matrix.det_fin_two_of]; linarith⟩
  have hδ : δ ∈ Gamma0 q := by rw [Gamma0_mem]; simp [δ, Gamma0_mem.mp hσ]
  have hGL : reflectionGL * (σ : GL (Fin 2) ℝ) = (δ : GL (Fin 2) ℝ) * reflectionGL := by
    have hval : ∀ (τ : SL(2, ℤ)) r s, ((τ : GL (Fin 2) ℝ).val) r s = (τ.1 r s : ℝ) :=
      fun _ _ _ => rfl
    apply Units.ext; ext i j
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hval]
    fin_cases i <;> fin_cases j <;> simp [reflectionGL, δ]
  have h11 : ((δ 1 1 : ℤ) : ZMod q) = ((σ 1 1 : ℤ) : ZMod q) := by simp [δ]
  have hchi : χ⁻¹ ((σ 1 1 : ℤ) : ZMod q) = conj (χ ((σ 1 1 : ℤ) : ZMod q)) := by
    rw [← RCLike.star_def, MulChar.star_apply' χ]
  change ((f.1 : ℍ → ℂ) ∣[k] reflectionGL) ∣[k] (σ : GL (Fin 2) ℝ) =
    χ⁻¹ ((σ 1 1 : ℤ) : ZMod q) • ((f.1 : ℍ → ℂ) ∣[k] reflectionGL)
  rw [← SlashAction.slash_mul, hGL, SlashAction.slash_mul]
  have hfδ : ((f.1 : ℍ → ℂ) ∣[k] (δ : GL (Fin 2) ℝ)) = χ ((σ 1 1 : ℤ) : ZMod q) • (f.1 : ℍ → ℂ) := by
    rw [← h11]; exact f.2 δ hδ
  rw [hfδ, ModularForm.smul_slash, reflectionGL_sigma, hchi]; rfl

/-- Bundled conjugate form `f̄ ∈ nebentypusSubmodule q k χ⁻¹`. -/
noncomputable def conjNebentypus {q : ℕ} [NeZero q] {k : ℤ} {χ : DirichletCharacter ℂ q}
    (f : nebentypusSubmodule q k χ) : nebentypusSubmodule q k χ⁻¹ :=
  ⟨conjCuspFormGamma1 f.1, hasNebentypus_conjCuspFormGamma1 f⟩

/-! ## 2. Fricke Operator `W_q` on `CuspForm (Gamma1 q) k` & Imaginary-Axis Law -/

/-- `frickeMat q` normalizes `Gamma1 q`: `conjGL (Gamma1 q) w_q = Gamma1 q`. -/
lemma conjGL_gamma1_frickeMat (q : ℕ) [NeZero q] :
    conjGL (Gamma1 q) ((frickeMat q).map (Rat.castHom ℝ)) = Gamma1 q := by
  have hsub : ∀ γ ∈ Gamma1 q,
      ∃ δ ∈ Gamma1 q, (δ : GL (Fin 2) ℝ) * ((frickeMat q).map (Rat.castHom ℝ)) =
        ((frickeMat q).map (Rat.castHom ℝ)) * (γ : GL (Fin 2) ℝ) := by
    intro γ hγ
    have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      have h := γ.2; rw [Matrix.det_fin_two] at h; exact h
    have hγm := (Gamma1_mem q γ).mp hγ
    obtain ⟨c', hc'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hγm.2.2
    let δ : SL(2, ℤ) := ⟨!![γ 1 1, -c'; -(q : ℤ) * γ 0 1, γ 0 0], by
      rw [Matrix.det_fin_two_of]; linear_combination hdet + γ 0 1 * hc'⟩
    have hδ : δ ∈ Gamma1 q := by
      rw [Gamma1_mem]; simp [δ, hγm.1, hγm.2.1]
    refine ⟨δ, hδ, ?_⟩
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
    exact ⟨δ, hδ, eq_mul_inv_of_mul_eq hδeq⟩

/-- Fricke operator `W_q : CuspForm (Gamma1 q) k →ₗ[ℂ] CuspForm (Gamma1 q) k`,
`(W_q f) τ = q^(1 - k/2) · (f ∣[k] [[0, -1], [q, 0]]) τ`. -/
noncomputable def frickeOpGamma1 (q : ℕ) [NeZero q] (k : ℤ) :
    CuspForm (Gamma1 q) k →ₗ[ℂ] CuspForm (Gamma1 q) k where
  toFun f :=
    frickeScale q k • CuspForm.restrict
      (Subgroup.map_mono (conjGL_gamma1_frickeMat q).symm.le)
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
    rw [ModularForm.smul_slash, hσ, ContinuousAlgEquiv.refl_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma frickeOpGamma1_apply (q : ℕ) [NeZero q] (k : ℤ) (f : CuspForm (Gamma1 q) k) (τ : ℍ) :
    (frickeOpGamma1 q k f) τ =
      frickeScale q k * ((f : ℍ → ℂ) ∣[k] ((frickeMat q).map (Rat.castHom ℝ))) τ := rfl

/-- Exact imaginary-axis Fricke transformation law on `CuspForm (Gamma1 q) k`:
for `u > 0`, `f (i u⁻¹ / √q) = I^k * u^k * (W_q f) (i u / √q)`. -/
theorem frickeOpGamma1_imag_axis (q : ℕ) [NeZero q] (k : ℤ) (f : CuspForm (Gamma1 q) k)
    {u : ℝ} (hu : 0 < u) :
    f (UpperHalfPlane.ofComplex (Complex.I * ((u⁻¹ / Real.sqrt q : ℝ) : ℂ))) =
      Complex.I ^ k * (u : ℂ) ^ k *
        (frickeOpGamma1 q k f) (UpperHalfPlane.ofComplex (Complex.I * ((u / Real.sqrt q : ℝ) : ℂ))) := by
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
    field_simp [hsqC]; rw [← hsq_mul]; ring
  have hsmul : g • τ = τ' := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_smul_of_det_pos hdet_pos, hdenom, hτ'_coe]
    have hnum : UpperHalfPlane.num g τ = -1 := by rw [UpperHalfPlane.num, hg00, hg01]; simp
    rw [hnum]
    have hsqC : (Real.sqrt q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq_pos.ne'
    have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    field_simp [hsqC, huC, Complex.I_ne_zero]; exact Complex.I_sq.symm
  rw [frickeOpGamma1_apply]
  change f τ' = Complex.I ^ k * (u : ℂ) ^ k * (frickeScale q k * ((f : ℍ → ℂ) ∣[k] g) τ)
  rw [ModularForm.slash_apply, hσ, ContinuousAlgEquiv.refl_apply, hsmul, hdet_eq, abs_of_pos hqpos,
    hdenom]
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have hpow_denom : (Complex.I * (Real.sqrt q : ℂ) * (u : ℂ)) ^ (-k) =
      Complex.I ^ (-k) * (Real.sqrt q : ℂ) ^ (-k) * (u : ℂ) ^ (-k) := by rw [mul_zpow, mul_zpow]
  have hq_pow : frickeScale q k * ((q : ℝ) : ℂ) ^ (k - 1) * (Real.sqrt q : ℂ) ^ (-k) = 1 := by
    unfold frickeScale
    rw [← Complex.ofReal_zpow, ← Complex.ofReal_zpow, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp]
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

/-! ## 3. Completed `L`-Function `completedLStdGamma1`, Dual FE, Dirichlet Series & Strip Bound -/

private lemma tendsto_ofComplex_I_mul_div_sqrt_gamma1 (q : ℕ) [NeZero q] :
    Tendsto (fun t : ℝ => UpperHalfPlane.ofComplex (Complex.I * ((t / Real.sqrt q : ℝ) : ℂ)))
      atTop UpperHalfPlane.atImInfty := by
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q)))
  rw [UpperHalfPlane.atImInfty, tendsto_comap_iff]
  refine (tendsto_id.atTop_div_const hsq).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have him : 0 < (Complex.I * ((t / Real.sqrt q : ℝ) : ℂ)).im := by
    simpa [Complex.mul_im] using div_pos ht hsq
  change t / Real.sqrt q = (UpperHalfPlane.ofComplex (Complex.I * ((t / Real.sqrt q : ℝ) : ℂ))).im
  rw [← UpperHalfPlane.coe_im, UpperHalfPlane.ofComplex_apply_of_im_pos him]
  simp [Complex.mul_im]

private lemma isBigO_cuspForm_gamma1_imag_axis {q : ℕ} [NeZero q] {k : ℤ}
    (f : CuspForm (Gamma1 q) k) (r : ℝ) :
    (fun t : ℝ => f (UpperHalfPlane.ofComplex (Complex.I * ((t / Real.sqrt q : ℝ) : ℂ))))
      =O[atTop] fun t : ℝ => t ^ r := by
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q)))
  obtain ⟨C, hCpos, hCO⟩ := ModularFormClass.exp_decay_sub_atImInfty' f
  have hval0 : valueAtInfty f = 0 := (CuspFormClass.zero_at_infty f).valueAtInfty_eq_zero
  have hCO' : (fun z : ℍ => f z) =O[UpperHalfPlane.atImInfty] fun z : ℍ => Real.exp (-C * z.im) := by
    simpa [hval0] using hCO
  refine (hCO'.comp_tendsto (tendsto_ofComplex_I_mul_div_sqrt_gamma1 q)).trans ?_
  refine (EventuallyEq.isBigO ?_).trans (isLittleO_exp_neg_mul_rpow_atTop (div_pos hCpos hsq) r).isBigO
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have him : 0 < (Complex.I * ((t / Real.sqrt q : ℝ) : ℂ)).im := by
    simpa [Complex.mul_im] using div_pos ht hsq
  simp only [Function.comp_apply, ← UpperHalfPlane.coe_im,
    UpperHalfPlane.ofComplex_apply_of_im_pos him, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add]
  congr 1; ring

private lemma continuousOn_gamma1_imag_axis {q : ℕ} [NeZero q] {k : ℤ}
    (h : CuspForm (Gamma1 q) k) :
    ContinuousOn
      (fun t : ℝ => h (UpperHalfPlane.ofComplex (Complex.I * ((t / Real.sqrt q : ℝ) : ℂ))))
      (Ioi 0) := by
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q)))
  have hbase : ContinuousOn (fun u : ℝ => h (UpperHalfPlane.ofComplex (Complex.I * (u : ℂ)))) (Ioi 0) :=
    h.holo'.continuous.comp_continuousOn UpperHalfPlane.continuousOn_ofComplex_I_mul
  exact hbase.comp (continuousOn_id.div_const (Real.sqrt q)) fun t ht => div_pos ht hsq

/-- Mathlib `WeakFEPair` for a level-`Γ₁(q)` cusp form `f ∈ S_k(Γ₁(q))` (`0 < k`). -/
@[simps] noncomputable def levelQGamma1FEPair (q : ℕ) [NeZero q] {k : ℤ} (hk : 0 < k)
    (f : CuspForm (Gamma1 q) k) : WeakFEPair ℂ where
  f t := f (UpperHalfPlane.ofComplex (Complex.I * ((t / Real.sqrt q : ℝ) : ℂ)))
  g t := (frickeOpGamma1 q k f) (UpperHalfPlane.ofComplex (Complex.I * ((t / Real.sqrt q : ℝ) : ℂ)))
  k := k
  hk := mod_cast hk
  ε := Complex.I ^ k
  hε := zpow_ne_zero _ Complex.I_ne_zero
  f₀ := 0
  g₀ := 0
  hf_int := (continuousOn_gamma1_imag_axis f).locallyIntegrableOn measurableSet_Ioi
  hg_int := (continuousOn_gamma1_imag_axis (frickeOpGamma1 q k f)).locallyIntegrableOn measurableSet_Ioi
  h_feq t ht := by simpa [smul_eq_mul] using frickeOpGamma1_imag_axis q k f ht
  hf_top r := by simpa using isBigO_cuspForm_gamma1_imag_axis f r
  hg_top r := by simpa using isBigO_cuspForm_gamma1_imag_axis (frickeOpGamma1 q k f) r

lemma isStrongFEPair_levelQGamma1 (q : ℕ) [NeZero q] {k : ℤ} (hk : 0 < k)
    (f : CuspForm (Gamma1 q) k) : IsStrongFEPair (levelQGamma1FEPair q hk f) where
  hf₀ := rfl
  hg₀ := rfl

/-- Level-`Γ₁(q)` completed `L`-function `Λ(s, f) = ∫₀^∞ f(i t / √q) t^(s - 1) dt`. -/
noncomputable def completedLGamma1 (q : ℕ) [NeZero q] {k : ℤ} (hk : 0 < k)
    (f : CuspForm (Gamma1 q) k) : ℂ → ℂ :=
  (levelQGamma1FEPair q hk f).Λ

/-- Analytically normalized completed `L`-function `Λ_std(s, f) := Λ(s + (k - 1)/2, f)`. -/
noncomputable def completedLStdGamma1 (q : ℕ) [NeZero q] {k : ℤ} (hk : 0 < k)
    (f : CuspForm (Gamma1 q) k) (s : ℂ) : ℂ :=
  completedLGamma1 q hk f (s + ((k : ℂ) - 1) / 2)

lemma completedLGamma1_eq_mellin (q : ℕ) [NeZero q] {k : ℤ} (hk : 0 < k)
    (f : CuspForm (Gamma1 q) k) :
    completedLGamma1 q hk f =
      mellin (fun t : ℝ => f (UpperHalfPlane.ofComplex (Complex.I * ((t / Real.sqrt q : ℝ) : ℂ)))) :=
  (isStrongFEPair_levelQGamma1 q hk f).Λ_eq

@[fun_prop]
theorem differentiable_completedLGamma1 (q : ℕ) [NeZero q] {k : ℤ} (hk : 0 < k)
    (f : CuspForm (Gamma1 q) k) : Differentiable ℂ (completedLGamma1 q hk f) :=
  (isStrongFEPair_levelQGamma1 q hk f).differentiable_Λ

@[fun_prop]
theorem differentiable_completedLStdGamma1 (q : ℕ) [NeZero q] {k : ℤ} (hk : 0 < k)
    (f : CuspForm (Gamma1 q) k) : Differentiable ℂ (completedLStdGamma1 q hk f) :=
  (differentiable_completedLGamma1 q hk f).comp (differentiable_id.add (differentiable_const _))

lemma completedLGamma1_eq_rpow_mul_mathlib_Λ (q : ℕ) [NeZero q] {k : ℤ} (hk : 0 < k)
    (f : CuspForm (Gamma1 q) k) (s : ℂ) :
    completedLGamma1 q hk f s = ((Real.sqrt q : ℝ) : ℂ) ^ s * ModularForm.Λ hk f s := by
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q)))
  rw [completedLGamma1_eq_mellin, CuspForm.Λ_eq_mellin]
  have hcomp : (fun t : ℝ => f (UpperHalfPlane.ofComplex (Complex.I * ((t / Real.sqrt q : ℝ) : ℂ)))) =
      fun t : ℝ => f (UpperHalfPlane.ofComplex (Complex.I * (((Real.sqrt q)⁻¹ * t : ℝ) : ℂ))) := by
    ext t; simp [div_eq_inv_mul]
  rw [hcomp]
  have hmul := mellin_comp_mul_left (fun u : ℝ => f (UpperHalfPlane.ofComplex (Complex.I * (u : ℂ))))
    s (inv_pos.mpr hsq)
  rw [hmul]
  simp only [smul_eq_mul]; congr 1
  rw [Complex.ofReal_inv, Complex.inv_cpow_eq_ite]
  have harg : (Real.sqrt q : ℂ).arg ≠ π := by
    rw [Complex.arg_ofReal_of_nonneg hsq.le]; exact Real.pi_ne_zero.symm
  simp only [harg, ↓reduceIte, Complex.cpow_neg, inv_inv]

lemma completedLGamma1_smul (q : ℕ) [NeZero q] {k : ℤ} (hk : 0 < k)
    (c : ℂ) (f : CuspForm (Gamma1 q) k) (s : ℂ) :
    completedLGamma1 q hk (c • f) s = c * completedLGamma1 q hk f s := by
  rw [completedLGamma1_eq_mellin, completedLGamma1_eq_mellin]; unfold mellin
  have hfn : (fun t : ℝ => (t : ℂ) ^ (s - 1) •
      (c • f) (UpperHalfPlane.ofComplex (Complex.I * ((t / Real.sqrt q : ℝ) : ℂ)))) =
      fun t : ℝ => c • ((t : ℂ) ^ (s - 1) •
        f (UpperHalfPlane.ofComplex (Complex.I * ((t / Real.sqrt q : ℝ) : ℂ)))) := by
    ext t; simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
  rw [hfn, integral_smul, smul_eq_mul]

/-- General `Γ₁(q)` completed `L`-function functional equation:
`Λ_std(s, f) = I^k · Λ_std(1 - s, W_q f)`. -/
theorem completedLStdGamma1_functional_equation (q : ℕ) [NeZero q] {k : ℤ} (hk : 0 < k)
    (f : CuspForm (Gamma1 q) k) (s : ℂ) :
    completedLStdGamma1 q hk f s = Complex.I ^ k * completedLStdGamma1 q hk (frickeOpGamma1 q k f) (1 - s) := by
  unfold completedLStdGamma1
  have harg : s + ((k : ℂ) - 1) / 2 = (k : ℂ) - ((1 - s) + ((k : ℂ) - 1) / 2) := by ring
  rw [harg]
  have hfe := (levelQGamma1FEPair q hk f).functional_equation ((1 - s) + ((k : ℂ) - 1) / 2)
  have hsymm : (levelQGamma1FEPair q hk f).symm.Λ ((1 - s) + ((k : ℂ) - 1) / 2) =
      completedLGamma1 q hk (frickeOpGamma1 q k f) ((1 - s) + ((k : ℂ) - 1) / 2) := by
    have hstrong : IsStrongFEPair (levelQGamma1FEPair q hk f).symm := { hf₀ := rfl, hg₀ := rfl }
    rw [hstrong.Λ_eq, completedLGamma1_eq_mellin]; rfl
  change (levelQGamma1FEPair q hk f).Λ (((levelQGamma1FEPair q hk f).k : ℂ) - ((1 - s) + ((k : ℂ) - 1) / 2)) = _
  rw [hfe, hsymm]; rfl

/-- Dual functional equation `Λ_std(s, f) = (I^k w_f) · Λ_std(1 - s, f̄)` whenever `W_q f = w_f • f̄`. -/
theorem completedLStdGamma1_functional_equation_conj (q : ℕ) [NeZero q] {k : ℤ} (hk : 0 < k)
    {f : CuspForm (Gamma1 q) k} {w : ℂ} (heig : frickeOpGamma1 q k f = w • conjCuspFormGamma1 f)
    (s : ℂ) :
    completedLStdGamma1 q hk f s = (Complex.I ^ k * w) * completedLStdGamma1 q hk (conjCuspFormGamma1 f) (1 - s) := by
  rw [completedLStdGamma1_functional_equation q hk f s, heig]
  unfold completedLStdGamma1
  rw [completedLGamma1_smul, mul_assoc]

lemma strictWidthInfty_gamma1 (q : ℕ) :
    (Gamma1 q : Subgroup (GL (Fin 2) ℝ)).strictWidthInfty = 1 :=
  Subgroup.strictWidthInfty_eq_one_of_T_mem (by rw [Gamma1_mem]; simp [ModularGroup.T])

/-- Dirichlet series for `completedLStdGamma1` on `Re s > 3/2`. -/
theorem hasSum_completedLStdGamma1 (q : ℕ) [NeZero q] {k : ℤ} (hk : 0 < k)
    (f : CuspForm (Gamma1 q) k) {s : ℂ} (hs : (3 / 2 : ℝ) < s.re) :
    HasSum
      (fun n : ℕ =>
        ((Real.sqrt q : ℝ) : ℂ) ^ (s + ((k : ℂ) - 1) / 2) *
          (2 * (π : ℂ)) ^ (-(s + ((k : ℂ) - 1) / 2)) *
          Complex.Gamma (s + ((k : ℂ) - 1) / 2) *
          normHeckeCoeffGamma1 f n / (n : ℂ) ^ s)
      (completedLStdGamma1 q hk f s) := by
  set z : ℂ := s + ((k : ℂ) - 1) / 2
  have hz_re : (k : ℝ) / 2 + 1 < z.re := by
    simp only [z, Complex.add_re, Complex.div_ofNat_re, Complex.sub_re, Complex.intCast_re, Complex.one_re]
    linarith
  have hM := (CuspForm.hasSum_Λ f hk hz_re).mul_left (((Real.sqrt q : ℝ) : ℂ) ^ z)
  rw [← completedLGamma1_eq_rpow_mul_mathlib_Λ q hk f z] at hM
  refine hM.congr_fun fun n => ?_
  rw [strictWidthInfty_gamma1 q, div_one]
  rcases eq_or_ne n 0 with rfl | hn
  · have ha0 : (qExpansion 1 f).coeff 0 = 0 := by
      rw [qExpansion_coeff_zero one_pos
        (ModularFormClass.analyticAt_cuspFunction_zero f one_pos (one_mem_strictPeriods_gamma1 q))
        (SlashInvariantFormClass.periodic_comp_ofComplex f (one_mem_strictPeriods_gamma1 q))]
      exact (CuspFormClass.zero_at_infty f).valueAtInfty_eq_zero
    simp [normHeckeCoeffGamma1, ha0]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have h2pi_pow : (2 * (π : ℂ)) ^ (-z) = (π : ℂ) ^ (-z) / (2 : ℂ) ^ z := by
      rw [Complex.cpow_neg, show (2 : ℂ) * (π : ℂ) = ((2 : ℝ) : ℂ) * ((π : ℝ) : ℂ) by simp,
        Complex.mul_cpow_ofReal_nonneg zero_le_two Real.pi_pos.le,
        mul_inv, Complex.cpow_neg, div_eq_mul_inv, mul_comm]; simp
    have h2n_pow : ((2 * (n : ℝ) : ℝ) : ℂ) ^ z = (2 : ℂ) ^ z * (n : ℂ) ^ z := by
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg zero_le_two hn_pos.le]; simp
    have hnz : (n : ℂ) ^ z = (n : ℂ) ^ s * (((n : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) := by
      rw [show z = s + (((k : ℝ) - 1) / 2 : ℝ) by simp [z],
        Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn)]
      congr 1; rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hn_pos.le]
    unfold normHeckeCoeffGamma1
    simp only [hn, ↓reduceIte, RamanujanPeterssonNebentypus.coeff]
    rw [h2pi_pow, h2n_pow, hnz]
    have h2ne : (2 : ℂ) ^ z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
    have hns_ne : (n : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hn))
    have hnk_ne : (((n : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hn_pos _).ne'
    field_simp [h2ne, hns_ne, hnk_ne]

/-- Uniform vertical-strip bound for `completedLStdGamma1` on any strip `σ₁ ≤ Re z ≤ σ₂`. -/
theorem completedLStdGamma1_bounded_on_strip (q : ℕ) [NeZero q] {k : ℤ} (hk : 0 < k)
    (f : CuspForm (Gamma1 q) k) (σ₁ σ₂ : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, σ₁ ≤ z.re → z.re ≤ σ₂ → ‖completedLStdGamma1 q hk f z‖ ≤ M := by
  let P := levelQGamma1FEPair q hk f
  have hstrong := isStrongFEPair_levelQGamma1 q hk f
  set a₁ : ℝ := σ₁ + ((k : ℝ) - 1) / 2
  set a₂ : ℝ := σ₂ + ((k : ℝ) - 1) / 2
  have hint1 : IntegrableOn (fun t : ℝ => t ^ (a₁ - 1) * ‖P.f t‖) (Ioi 0) := by
    refine IntegrableOn.congr_fun (hstrong.hasMellin (a₁ : ℂ)).1.norm (fun t ht => ?_) measurableSet_Ioi
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht]; simp [P]
  have hint2 : IntegrableOn (fun t : ℝ => t ^ (a₂ - 1) * ‖P.f t‖) (Ioi 0) := by
    refine IntegrableOn.congr_fun (hstrong.hasMellin (a₂ : ℂ)).1.norm (fun t ht => ?_) measurableSet_Ioi
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht]; simp [P]
  let dom : ℝ → ℝ := fun t => (t ^ (a₁ - 1) + t ^ (a₂ - 1)) * ‖P.f t‖
  have hdom_int : IntegrableOn dom (Ioi 0) := by
    have : dom = (fun t => t ^ (a₁ - 1) * ‖P.f t‖) + (fun t => t ^ (a₂ - 1) * ‖P.f t‖) := by
      ext t; simp [dom, add_mul]
    rw [this]; exact hint1.add hint2
  refine ⟨∫ t in Ioi (0 : ℝ), dom t,
    setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (add_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg ht.le _)) (norm_nonneg _),
    fun z hz₁ hz₂ => ?_⟩
  set w : ℂ := z + ((k : ℂ) - 1) / 2
  have hw₁ : a₁ ≤ w.re := by simp [w, a₁]; linarith
  have hw₂ : w.re ≤ a₂ := by simp [w, a₂]; linarith
  change ‖completedLGamma1 q hk f w‖ ≤ _
  rw [completedLGamma1_eq_mellin]; unfold mellin
  calc ‖∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (w - 1) • P.f t‖
      ≤ ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (w - 1) • P.f t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi (0 : ℝ), dom t := by
        refine setIntegral_mono_on (hstrong.hasMellin w).1.norm hdom_int measurableSet_Ioi fun t ht => ?_
        rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht]
        simp only [Complex.sub_re, Complex.one_re, dom]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rcases le_or_gt t 1 with ht1 | ht1
        · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith))
            (Real.rpow_nonneg ht.le _)
        · exact le_add_of_nonneg_of_le (Real.rpow_nonneg ht.le _)
            (Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith))

/-! ## 4. Concrete Non-Vacuity Witness (`discriminantGamma1`) -/

private lemma gamma1_one_eq_SL :
    (Gamma1 1 : Subgroup (GL (Fin 2) ℝ)) =
      (Matrix.SpecialLinearGroup.mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ).range := by
  ext g; simp only [Subgroup.mem_map, MonoidHom.mem_range]; constructor
  · rintro ⟨γ, _, rfl⟩; exact ⟨γ, rfl⟩
  · rintro ⟨γ, rfl⟩
    exact ⟨γ, by rw [Gamma1_mem]; exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, rfl⟩

lemma eq_smul_discriminantGamma1 (f : CuspForm (Gamma1 1) 12) :
    ∃ c : ℂ, f = c • discriminantGamma1 := by
  let g : CuspForm (Matrix.SpecialLinearGroup.mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ).range 12 :=
    { toFun := f
      slash_action_eq' := fun γ hγ => f.slash_action_eq' γ (by rw [gamma1_one_eq_SL]; exact hγ)
      holo' := f.holo'
      zero_at_cusps' := fun {c} hc => f.zero_at_cusps' (by rwa [gamma1_one_eq_SL]) }
  obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const (CuspForm.discriminantEquiv g)
  refine ⟨c, ?_⟩
  ext z
  have hz := congrFun hc z
  change f z / ModularForm.discriminant z = c at hz
  have hmul := (div_eq_iff (ModularForm.discriminant_ne_zero z)).mp hz
  change f z = c * ModularForm.discriminant z
  rw [hmul, mul_comm]

lemma conjCuspFormGamma1_discriminantGamma1 :
    conjCuspFormGamma1 discriminantGamma1 = discriminantGamma1 := by
  obtain ⟨c, hc⟩ := eq_smul_discriminantGamma1 (conjCuspFormGamma1 discriminantGamma1)
  have h1 := congrArg (fun g => RamanujanPeterssonNebentypus.coeff g 1) hc
  rw [coeff_conjCuspFormGamma1] at h1
  have hΔ1 : RamanujanPeterssonNebentypus.coeff discriminantGamma1 1 = 1 :=
    coeff_discriminantGamma0_one
  have hsmul : RamanujanPeterssonNebentypus.coeff (c • discriminantGamma1) 1 =
      c * RamanujanPeterssonNebentypus.coeff discriminantGamma1 1 := by
    unfold RamanujanPeterssonNebentypus.coeff
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_gamma1 1),
      PowerSeries.coeff_smul, smul_eq_mul]
  rw [hsmul, hΔ1, map_one, mul_one] at h1
  rw [hc, ← h1, one_smul]

lemma frickeOpGamma1_discriminantGamma1 :
    frickeOpGamma1 1 12 discriminantGamma1 = discriminantGamma1 := by
  obtain ⟨c, hc⟩ := eq_smul_discriminantGamma1 (frickeOpGamma1 1 12 discriminantGamma1)
  have hval := frickeOpGamma1_imag_axis 1 12 discriminantGamma1 zero_lt_one
  have h1 : (1 : ℝ)⁻¹ / Real.sqrt (1 : ℕ) = 1 := by simp
  have h2 : (1 : ℝ) / Real.sqrt (1 : ℕ) = 1 := by simp
  rw [h1, h2, hc] at hval
  simp only [Complex.ofReal_one, one_zpow, mul_one, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hval
  have hI12 : (Complex.I : ℂ) ^ (12 : ℤ) = 1 := by
    rw [show (12 : ℤ) = 4 * 3 by norm_num, zpow_mul]; simp
  rw [hI12, one_mul] at hval
  have hne : discriminantGamma1 (UpperHalfPlane.ofComplex Complex.I) ≠ 0 :=
    ModularForm.discriminant_ne_zero _
  have hc1 : c = 1 := mul_right_cancel₀ hne (by rw [one_mul]; exact hval.symm)
  rw [hc, hc1, one_smul]

/-- Concrete non-vacuity witness: `Δ ∈ S₁₂(Γ₁(1))` satisfies `conj Δ = Δ`, `W₁ Δ = Δ`,
and entire `Λ_std(s, Δ)` satisfies `Λ_std(s, Δ) = Λ_std(1 - s, conj Δ)`. -/
example (s : ℂ) :
    conjCuspFormGamma1 discriminantGamma1 = discriminantGamma1 ∧
      frickeOpGamma1 1 12 discriminantGamma1 = (1 : ℂ) • conjCuspFormGamma1 discriminantGamma1 ∧
      Differentiable ℂ (completedLStdGamma1 1 (by decide : (0 : ℤ) < 12) discriminantGamma1) ∧
      completedLStdGamma1 1 (by decide : (0 : ℤ) < 12) discriminantGamma1 s =
        completedLStdGamma1 1 (by decide : (0 : ℤ) < 12)
          (conjCuspFormGamma1 discriminantGamma1) (1 - s) := by
  have hfr : frickeOpGamma1 1 12 discriminantGamma1 = (1 : ℂ) • conjCuspFormGamma1 discriminantGamma1 := by
    rw [one_smul, conjCuspFormGamma1_discriminantGamma1, frickeOpGamma1_discriminantGamma1]
  refine ⟨conjCuspFormGamma1_discriminantGamma1, hfr, differentiable_completedLStdGamma1 1 (by decide) _, ?_⟩
  have hfe := completedLStdGamma1_functional_equation_conj 1 (by decide) hfr s
  have hI12 : (Complex.I : ℂ) ^ (12 : ℤ) = 1 := by
    rw [show (12 : ℤ) = 4 * 3 by norm_num, zpow_mul]; simp
  simpa [hI12] using hfe

end Foundations.LibGL2Gamma1.ExplicitFormula
