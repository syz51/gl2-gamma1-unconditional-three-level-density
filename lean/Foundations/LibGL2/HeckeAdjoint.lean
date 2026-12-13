/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-GL2` :
Petersson adjointness `⟨T_n f, g⟩_norm = conj (χ n) · ⟨f, T_n g⟩_norm` on
`nebentypusSubmodule q k χ ≤ CuspForm (Gamma1 q) k` and Petersson self-adjointness
`(heckeOpGamma0 q k n).IsSymmetric` on `CuspForm (Gamma0 q) k` for all `Nat.Coprime n q`.
-/
import Foundations.LibGL2.HeckeAlgebra

set_option autoImplicit false

namespace Foundations.LibGL2

open Complex UpperHalfPlane ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open FormalMath.ModularForms
open scoped MatrixGroups ModularForm Real ComplexConjugate

/-! ## 4. Petersson Adjointness for `T_n` with `Nat.Coprime n q` -/

lemma peterssonInnerNorm_zero_left {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    (g : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) :
    peterssonInnerNorm Γ k 0 g = 0 := by
  have h := peterssonInnerNorm_smul_left (Γ := Γ) (k := k) (0 : ℂ) 0 g
  simpa using h

lemma peterssonInnerNorm_zero_right {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    (f : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) :
    peterssonInnerNorm Γ k f 0 = 0 := by
  have h := peterssonInnerNorm_smul_right (Γ := Γ) (k := k) (0 : ℂ) f 0
  simpa using h

/-- A Dirichlet character value at a unit has unit complex norm: `χ u * conj (χ u) = 1`. -/
private lemma dirichletCharacter_mul_conj_eq_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {a : ZMod q} (ha : IsUnit a) :
    χ a * conj (χ a) = 1 := by
  obtain ⟨u, rfl⟩ := ha
  have hpow : χ (u : ZMod q) ^ Fintype.card (ZMod q)ˣ = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
  have hnorm_pow : ‖χ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hnorm : ‖χ (u : ZMod q)‖ = 1 := by
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_pos.ne').mp hnorm_pow
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
  simp

private lemma sl_toGL_val (δ : SL(2, ℤ)) (r s : Fin 2) :
    ((δ : GL (Fin 2) ℝ).val) r s = (δ.1 r s : ℝ) := rfl

lemma mapGL_rat_map_real (σ : SL(2, ℤ)) :
    (Matrix.SpecialLinearGroup.mapGL ℚ σ).map (Rat.castHom ℝ) = (σ : GL (Fin 2) ℝ) := by
  apply Units.ext; ext i j
  change (Rat.castHom ℝ) ((σ.1 i j : ℤ) : ℚ) = (σ.1 i j : ℝ)
  simp

lemma sl_int_mapGL_injective {γ δ : SL(2, ℤ)} (h : (γ : GL (Fin 2) ℝ) = (δ : GL (Fin 2) ℝ)) :
    γ = δ := by
  ext i j
  have hij : (γ.1 i j : ℝ) = (δ.1 i j : ℝ) := congrArg (fun M : GL (Fin 2) ℝ => M.val i j) h
  exact Int.cast_injective hij

/-- Principal congruence subgroup containment: for any integer matrix `B` with `det B = p` (`p ≠ 0`),
`Gamma (p * q) ≤ conjGL (Gamma1 q) (B : GL (Fin 2) ℝ)`. -/
private lemma gamma_mul_le_conjGL_gamma1 {p q : ℕ} (hp : p ≠ 0)
    (B : Matrix (Fin 2) (Fin 2) ℤ) (hdet : B.det = p)
    (α : GL (Fin 2) ℚ) (hα : α.val = B.map (Int.castRingHom ℚ)) :
    CongruenceSubgroup.Gamma (p * q) ≤ conjGL (Gamma1 q) (α.map (Rat.castHom ℝ)) := by
  intro γ hγ
  have hmem := CongruenceSubgroup.Gamma_mem.mp hγ
  have hmod : ∀ i j : Fin 2, ((p * q : ℕ) : ℤ) ∣ (γ.1 i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j) := by
    intro i j
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    fin_cases i <;> fin_cases j <;>
      simp [Int.cast_sub, hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2]
  choose M hM using hmod
  -- `γ = 1 + (p * q) • M`, so `B * γ * B⁻¹ = 1 + q • (B * M * adj B)`.
  let Badj : Matrix (Fin 2) (Fin 2) ℤ := !![B 1 1, -B 0 1; -B 1 0, B 0 0]
  have hBdet : B 0 0 * B 1 1 - B 0 1 * B 1 0 = (p : ℤ) := by
    have h := hdet; rw [Matrix.det_fin_two] at h; exact h
  have hBBadj : B * Badj = (p : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Badj, Matrix.mul_apply] <;>
      linarith [hBdet]
  let δM : Matrix (Fin 2) (Fin 2) ℤ := 1 + (q : ℤ) • (B * Matrix.of M * Badj)
  have hγ_eq : γ.1 = 1 + ((p : ℤ) * (q : ℤ)) • Matrix.of M := by
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    have := hM i j; push_cast at this; linarith
  have hmul_int : B * γ.1 * Badj = (p : ℤ) • δM := by
    calc B * γ.1 * Badj
        = B * (1 + ((p : ℤ) * (q : ℤ)) • Matrix.of M) * Badj := by rw [hγ_eq]
      _ = B * Badj + ((p : ℤ) * (q : ℤ)) • (B * Matrix.of M * Badj) := by
          rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = (p : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) + (p : ℤ) • ((q : ℤ) • (B * Matrix.of M * Badj)) := by
          rw [hBBadj, smul_smul]
      _ = (p : ℤ) • δM := by rw [← smul_add]
  have hdet_δM : δM.det = 1 := by
    have h1 : (B * γ.1 * Badj).det = ((p : ℤ) • δM).det := congrArg Matrix.det hmul_int
    have hBadj_det : Badj.det = p := by
      rw [Matrix.det_fin_two_of]; linarith [hBdet]
    simp only [Matrix.det_mul, hdet, γ.2, hBadj_det, Matrix.det_smul, Fintype.card_fin] at h1
    have hp2 : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hp)
    exact mul_left_cancel₀ hp2 (by linarith : (p : ℤ) ^ 2 * δM.det = (p : ℤ) ^ 2 * 1)
  let δ : SL(2, ℤ) := ⟨δM, hdet_δM⟩
  have hδ : δ ∈ Gamma1 q := by
    rw [Gamma1_mem]
    have hmod_q : ∀ i j, ((δ.1 i j : ℤ) : ZMod q) = ((1 : Matrix (Fin 2) (Fin 2) ℤ) i j : ZMod q) := by
      intro i j
      change (((1 : Matrix (Fin 2) (Fin 2) ℤ) i j + (q : ℤ) * (B * Matrix.of M * Badj) i j : ℤ) : ZMod q) = _
      simp
    exact ⟨by simpa using hmod_q 0 0, by simpa using hmod_q 1 1, by simpa using hmod_q 1 0⟩
  rw [CongruenceSubgroup.mem_conjGL]
  refine ⟨δ, hδ, ?_⟩
  -- Check `δ = α * γ * α⁻¹`, i.e., `δ * α = α * γ` in `GL (Fin 2) ℝ`.
  apply mul_right_cancel (b := α.map (Rat.castHom ℝ))
  rw [inv_mul_cancel_right]
  apply Units.ext
  ext i j
  have h_eq_int : δ.1 * B = B * γ.1 := by
    have h1 : (p : ℤ) • (δ.1 * B) = (p : ℤ) • (B * γ.1) := by
      calc (p : ℤ) • (δ.1 * B)
          = ((p : ℤ) • δM) * B := by rw [Matrix.smul_mul]
        _ = (B * γ.1 * Badj) * B := by rw [← hmul_int]
        _ = B * γ.1 * (Badj * B) := by rw [Matrix.mul_assoc]
        _ = B * γ.1 * ((p : ℤ) • 1) := by
            congr 1; ext r s; fin_cases r <;> fin_cases s <;>
              simp [Badj, Matrix.mul_apply] <;>
              linarith [hBdet]
        _ = (p : ℤ) • (B * γ.1) := by rw [Matrix.mul_smul, Matrix.mul_one]
    ext r s
    have hrs := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M r s) h1
    simp only [Matrix.smul_apply, smul_eq_mul] at hrs
    exact mul_left_cancel₀ (by exact_mod_cast hp : (p : ℤ) ≠ 0) hrs
  have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => (M i j : ℝ)) h_eq_int
  have hα' : ∀ r s, (α.map (Rat.castHom ℝ)).val r s = (B r s : ℝ) := fun r s => by
    change (Rat.castHom ℝ) (α.val r s) = _
    rw [hα]; simp
  have hL : (((δ : GL (Fin 2) ℝ) * α.map (Rat.castHom ℝ)).val) i j = ((δ.1 * B) i j : ℝ) := by
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hα', sl_toGL_val,
      Int.cast_add, Int.cast_mul]
  have hR : ((α.map (Rat.castHom ℝ) * (γ : GL (Fin 2) ℝ)).val) i j = ((B * γ.1) i j : ℝ) := by
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hα', sl_toGL_val,
      Int.cast_add, Int.cast_mul]
  rw [hL, hR, hij]

/-- **Prime Petersson Adjointness (`p ∤ q`):**
`⟨T_p f, g⟩_norm = conj (χ p) · ⟨f, T_p g⟩_norm` on `S_k(Γ₁(q), χ)`. -/
theorem peterssonInnerNorm_heckePrimeOpChi {q : ℕ} [NeZero q] {k : ℤ} {χ : DirichletCharacter ℂ q}
    {p : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ q) (f g : nebentypusSubmodule q k χ) :
    peterssonInnerNorm (Gamma1 q) k (heckePrimeOpChi q k χ p hp f).1 g.1 =
      conj (χ (p : ZMod q)) *
        peterssonInnerNorm (Gamma1 q) k f.1 (heckePrimeOpChi q k χ p hp g).1 := by
  have hcop : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr hpq
  have hunit_p : IsUnit (p : ZMod q) := (ZMod.isUnit_iff_coprime p q).mpr hcop
  have hchi_sq : χ (p : ZMod q) * conj (χ (p : ZMod q)) = 1 :=
    dirichletCharacter_mul_conj_eq_one χ hunit_p
  -- Bézout integers `p * x - q * y = 1`.
  have hbez := Nat.gcd_eq_gcd_ab p q
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  let x : ℤ := Nat.gcdA p q
  let y : ℤ := -Nat.gcdB p q
  have hpxqy : (p : ℤ) * x - (q : ℤ) * y = 1 := by
    simp only [x, y]; linarith
  -- Matrices `α_p = [[1,0],[0,p]]`, `α_p* = β_∞ = [[p,0],[0,1]]`, `δ_b = [[1,b],[0,1]]`,
  -- `γ_∞ = [[px, y], [q, 1]] ∈ Γ₁(q)`, `δ_∞ = [[p, -y], [-q, x]] ∈ Γ₀(q)`.
  let αp : GL (Fin 2) ℚ := heckeMatB p hp.ne_zero 0
  let αp_adj : GL (Fin 2) ℚ := heckeMatInf p hp.ne_zero
  have hadj_eq : glAdjugate αp = αp_adj := by
    apply mul_left_cancel (a := αp)
    rw [glAdjugate_mul_left]
    apply Units.ext; ext i j
    change ((αp.det : ℚ) * (1 : Matrix (Fin 2) (Fin 2) ℚ) i j) = (αp.val * αp_adj.val) i j
    rw [heckeMatB_det]
    fin_cases i <;> fin_cases j <;>
      simp [αp, αp_adj, heckeMatB, heckeMatInf, upperTriGL, Matrix.mul_apply]
  let δb : ℕ → SL(2, ℤ) := fun b => ⟨!![1, (b : ℤ); 0, 1], by simp⟩
  let γInf : SL(2, ℤ) := ⟨!![(p : ℤ) * x, y; (q : ℤ), 1], by rw [Matrix.det_fin_two_of]; linarith⟩
  let δInf : SL(2, ℤ) := ⟨!![(p : ℤ), -y; -(q : ℤ), x], by rw [Matrix.det_fin_two_of]; linarith⟩
  have hδb_mem : ∀ b : ℕ, δb b ∈ Gamma1 q := fun b => by rw [Gamma1_mem]; simp [δb]
  have hγInf_mem : γInf ∈ Gamma1 q := by
    rw [Gamma1_mem]
    refine ⟨?_, by simp [γInf], by simp [γInf]⟩
    have hcast := congrArg (Int.cast (R := ZMod q)) hpxqy
    simpa [γInf] using hcast
  have hδInf_inv_mem : δInf⁻¹ ∈ Gamma0 q := by
    rw [Gamma0_mem]
    have h10 : (δInf⁻¹ 1 0 : ℤ) = -(δInf 1 0) := by simp [Matrix.SpecialLinearGroup.SL2_inv_expl]
    rw [h10]; simp [δInf]
  have hδInf_inv_11 : ((δInf⁻¹ 1 1 : ℤ) : ZMod q) = (p : ZMod q) := by
    have h11 : (δInf⁻¹ 1 1 : ℤ) = δInf 0 0 := by simp [Matrix.SpecialLinearGroup.SL2_inv_expl]
    rw [h11]; simp [δInf]
  have hβb_fac : ∀ b : ℕ,
      (heckeMatB p hp.ne_zero b).map (Rat.castHom ℝ) =
        αp.map (Rat.castHom ℝ) * (δb b : GL (Fin 2) ℝ) := fun b => by
    apply Units.ext; ext i j
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, sl_toGL_val]
    fin_cases i <;> fin_cases j <;>
      simp [heckeMatB, αp, δb, upperTriGL]
  have hβInf_fac : αp_adj.map (Rat.castHom ℝ) =
      (γInf : GL (Fin 2) ℝ) * αp.map (Rat.castHom ℝ) * (δInf : GL (Fin 2) ℝ) := by
    have hZ : !![(p : ℤ), 0; 0, 1] = γInf.1 * !![(1 : ℤ), 0; 0, (p : ℤ)] * δInf.1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [γInf, δInf, Matrix.mul_apply] <;>
        nlinarith [hpxqy]
    apply Units.ext; ext i j
    have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => (M i j : ℝ)) hZ
    have hL : (αp_adj.map (Rat.castHom ℝ)).val i j = ((!![(p : ℤ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) i j : ℝ) := by
      fin_cases i <;> fin_cases j <;> simp [αp_adj, heckeMatInf, upperTriGL]
    have hα' : ∀ r s, (αp.map (Rat.castHom ℝ)).val r s = ((!![(1 : ℤ), 0; 0, (p : ℤ)] : Matrix (Fin 2) (Fin 2) ℤ) r s : ℝ) := by
      intro r s; fin_cases r <;> fin_cases s <;> simp [αp, heckeMatB, upperTriGL]
    have hR : (((γInf : GL (Fin 2) ℝ) * αp.map (Rat.castHom ℝ) * (δInf : GL (Fin 2) ℝ)).val) i j =
        ((γInf.1 * !![(1 : ℤ), 0; 0, (p : ℤ)] * δInf.1) i j : ℝ) := by
      simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hα', sl_toGL_val,
        Int.cast_add, Int.cast_mul]
    rw [hL, hR, hij]
  -- Common finite-index subgroup `H = Gamma (p * q)` contained in `Γ₁(q)` and every conjugate.
  let H : Subgroup SL(2, ℤ) := CongruenceSubgroup.Gamma (p * q)
  have : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero (NeZero.ne q)⟩
  have hH_le_G1 : H ≤ Gamma1 q := by
    intro γ hγ
    have hmem := CongruenceSubgroup.Gamma_mem.mp hγ
    have hmod_q : ∀ i j, ((γ.1 i j : ℤ) : ZMod q) = ((1 : Matrix (Fin 2) (Fin 2) ℤ) i j : ZMod q) := by
      intro i j
      have hdvd : ((p * q : ℕ) : ℤ) ∣ (γ.1 i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        fin_cases i <;> fin_cases j <;>
          simp [Int.cast_sub, hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2]
      have hqdvd : (q : ℤ) ∣ (γ.1 i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j) :=
        dvd_trans (by exact_mod_cast dvd_mul_left q p) hdvd
      exact sub_eq_zero.mp (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hqdvd)
    rw [Gamma1_mem]
    exact ⟨by simpa using hmod_q 0 0, by simpa using hmod_q 1 1, by simpa using hmod_q 1 0⟩
  have hH_le_B : ∀ b : ℕ, H ≤ conjGL (Gamma1 q) ((heckeMatB p hp.ne_zero b).map (Rat.castHom ℝ)) :=
    fun b => gamma_mul_le_conjGL_gamma1 hp.ne_zero !![1, (b : ℤ); 0, (p : ℤ)]
      (by simp) (heckeMatB p hp.ne_zero b)
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [heckeMatB, upperTriGL])
  have hH_le_Inf : H ≤ conjGL (Gamma1 q) (αp_adj.map (Rat.castHom ℝ)) :=
    gamma_mul_le_conjGL_gamma1 hp.ne_zero !![(p : ℤ), 0; 0, 1]
      (by simp) αp_adj
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [αp_adj, heckeMatInf, upperTriGL])
  -- Helper: restricted `CuspForm H k` for `h.1 ∣[k] β`.
  let mkB : nebentypusSubmodule q k χ → ℕ → CuspForm (H : Subgroup (GL (Fin 2) ℝ)) k :=
    fun h b => CuspForm.restrict (Subgroup.map_mono (hH_le_B b))
      (cuspFormSlashConjGL (heckeMatB p hp.ne_zero b) h.1)
  let mkInf : nebentypusSubmodule q k χ → CuspForm (H : Subgroup (GL (Fin 2) ℝ)) k :=
    fun h => CuspForm.restrict (Subgroup.map_mono hH_le_Inf) (cuspFormSlashConjGL αp_adj h.1)
  let mkR : nebentypusSubmodule q k χ → CuspForm (H : Subgroup (GL (Fin 2) ℝ)) k :=
    fun h => CuspForm.restrict (Subgroup.map_mono hH_le_G1) h.1
  -- Key inner product identities for each summand of `T_p`:
  have hterm_b : ∀ (h₁ h₂ : nebentypusSubmodule q k χ) (b : ℕ),
      peterssonInnerNorm H k (mkB h₁ b) (mkR h₂) = peterssonInnerNorm H k (mkB h₁ 0) (mkR h₂) := by
    intro h₁ h₂ b
    let δℚ : GL (Fin 2) ℚ := Matrix.SpecialLinearGroup.mapGL ℚ (δb b)⁻¹
    have hdet_δ : 0 < (δℚ.det.val : ℝ) := by simp [δℚ]
    have hmap_δ : δℚ.map (Rat.castHom ℝ) = ((δb b : GL (Fin 2) ℝ))⁻¹ := by
      rw [mapGL_rat_map_real]; simp only [map_inv]
    have hmap_δ' : δℚ.map (Rat.castHom ℝ) = Matrix.SpecialLinearGroup.mapGL ℝ (δb b)⁻¹ :=
      mapGL_rat_map_real (δb b)⁻¹
    have hH_conj : H ≤ conjGL H (δℚ.map (Rat.castHom ℝ)) := by
      intro γ hγ
      rw [CongruenceSubgroup.mem_conjGL, hmap_δ]
      refine ⟨(δb b)⁻¹ * γ * (δb b),
        by simpa only [inv_inv] using (CongruenceSubgroup.Gamma_normal (p * q)).conj_mem γ hγ (δb b)⁻¹, ?_⟩
      simp only [map_mul, map_inv]; group
    have hstep := peterssonInnerNorm_slash_GLPos δℚ hdet_δ (Γ := H) (mkB h₁ b) (mkR h₂)
    have hdet1 : (((δℚ.det.val : ℝ) : ℂ) ^ (k - 2)) = 1 := by simp [δℚ]
    rw [hdet1, one_mul] at hstep
    rw [← hstep, ← peterssonInnerNorm_restrict hH_conj]
    refine peterssonInnerNorm_congr (fun τ => ?_) (fun τ => ?_)
    · rw [CuspForm.coe_restrict, cuspFormSlashConjGL_coe, CuspForm.coe_restrict,
        cuspFormSlashConjGL_coe, ← SlashAction.slash_mul, hβb_fac b, hmap_δ,
        mul_assoc, mul_inv_cancel, mul_one]; rfl
    · rw [CuspForm.coe_restrict, cuspFormSlashConjGL_coe, CuspForm.coe_restrict, hmap_δ']
      have hmem : Matrix.SpecialLinearGroup.mapGL ℝ (δb b)⁻¹ ∈ (Gamma1 q : Subgroup (GL (Fin 2) ℝ)) :=
        ⟨(δb b)⁻¹, inv_mem (hδb_mem b), rfl⟩
      exact congrFun (h₂.1.slash_action_eq' _ hmem) τ
  -- Now the `β_∞` term on the left: `⟨χ(p) (f ∣ β_∞), g⟩ = ⟨f ∣ α_p, g⟩`!
  have hterm_inf : ∀ (h₁ h₂ : nebentypusSubmodule q k χ),
      peterssonInnerNorm H k (χ (p : ZMod q) • mkInf h₁) (mkR h₂) =
        peterssonInnerNorm H k (mkB h₁ 0) (mkR h₂) := by
    intro h₁ h₂
    let δℚ : GL (Fin 2) ℚ := Matrix.SpecialLinearGroup.mapGL ℚ δInf⁻¹
    have hdet_δ : 0 < (δℚ.det.val : ℝ) := by simp [δℚ]
    have hmap_δ : δℚ.map (Rat.castHom ℝ) = ((δInf : GL (Fin 2) ℝ))⁻¹ := by
      rw [mapGL_rat_map_real]; simp only [map_inv]
    have hmap_δ' : δℚ.map (Rat.castHom ℝ) = Matrix.SpecialLinearGroup.mapGL ℝ δInf⁻¹ :=
      mapGL_rat_map_real δInf⁻¹
    have hH_conj : H ≤ conjGL H (δℚ.map (Rat.castHom ℝ)) := by
      intro γ hγ
      rw [CongruenceSubgroup.mem_conjGL, hmap_δ]
      refine ⟨δInf⁻¹ * γ * δInf,
        by simpa only [inv_inv] using (CongruenceSubgroup.Gamma_normal (p * q)).conj_mem γ hγ δInf⁻¹, ?_⟩
      simp only [map_mul, map_inv]; group
    have hstep := peterssonInnerNorm_slash_GLPos δℚ hdet_δ (Γ := H) (mkInf h₁) (mkR h₂)
    have hdet1 : (((δℚ.det.val : ℝ) : ℂ) ^ (k - 2)) = 1 := by simp [δℚ]
    rw [hdet1, one_mul] at hstep
    have hinf_eq : peterssonInnerNorm H k (mkInf h₁) (mkR h₂) =
        χ (p : ZMod q) * peterssonInnerNorm H k (mkB h₁ 0) (mkR h₂) := by
      rw [← hstep, ← peterssonInnerNorm_restrict hH_conj]
      have h1 : ∀ τ : ℍ,
          (CuspForm.restrict (Subgroup.map_mono hH_conj) (cuspFormSlashConjGL δℚ (mkInf h₁))) τ =
            (mkB h₁ 0) τ := fun τ => by
        rw [CuspForm.coe_restrict, cuspFormSlashConjGL_coe, CuspForm.coe_restrict,
          cuspFormSlashConjGL_coe, CuspForm.coe_restrict, cuspFormSlashConjGL_coe,
          ← SlashAction.slash_mul, hβInf_fac, hmap_δ, mul_assoc, mul_assoc,
          mul_inv_cancel, mul_one, SlashAction.slash_mul]
        have hmem_γ : (γInf : GL (Fin 2) ℝ) ∈ (Gamma1 q : Subgroup (GL (Fin 2) ℝ)) :=
          ⟨γInf, hγInf_mem, rfl⟩
        have hγ1 : ((h₁.1 : ℍ → ℂ) ∣[k] (γInf : GL (Fin 2) ℝ)) = h₁.1 :=
          h₁.1.slash_action_eq' (γInf : GL (Fin 2) ℝ) hmem_γ
        rw [hγ1]
      have h2 : ∀ τ : ℍ,
          (CuspForm.restrict (Subgroup.map_mono hH_conj) (cuspFormSlashConjGL δℚ (mkR h₂))) τ =
            (χ (p : ZMod q) • mkR h₂) τ := fun τ => by
        rw [CuspForm.coe_restrict, cuspFormSlashConjGL_coe, CuspForm.coe_restrict, hmap_δ',
          FunLike.coe_smul, Pi.smul_apply, CuspForm.coe_restrict]
        have hneb := congrFun (h₂.2 δInf⁻¹ hδInf_inv_mem) τ
        rw [hδInf_inv_11] at hneb
        exact hneb
      rw [peterssonInnerNorm_congr h1 h2, peterssonInnerNorm_smul_right]
    rw [peterssonInnerNorm_smul_left, hinf_eq, ← mul_assoc, mul_comm (conj _), hchi_sq, one_mul]
  -- Combine all `p + 1` summands to get `⟨T_p h₁, h₂⟩ = (p + 1) ⟨h₁ ∣ α_p, h₂⟩`.
  have hTp_eq : ∀ (h₁ h₂ : nebentypusSubmodule q k χ),
      peterssonInnerNorm (Gamma1 q) k (heckePrimeOpChi q k χ p hp h₁).1 h₂.1 =
        ((p : ℂ) + 1) * peterssonInnerNorm H k (mkB h₁ 0) (mkR h₂) := by
    intro h₁ h₂
    rw [← peterssonInnerNorm_restrict hH_le_G1]
    have hsplit : ∀ τ : ℍ,
        (CuspForm.restrict (Subgroup.map_mono hH_le_G1) (heckePrimeOpChi q k χ p hp h₁).1) τ =
          ((∑ b ∈ Finset.range p, mkB h₁ b) + χ (p : ZMod q) • mkInf h₁) τ := by
      intro τ
      change (heckePrimeFun q k χ p hp h₁.1) τ = _
      have hsum_eval : ∀ (s : Finset ℕ) (F : ℕ → CuspForm (H : Subgroup (GL (Fin 2) ℝ)) k),
          (∑ b ∈ s, F b : CuspForm (H : Subgroup (GL (Fin 2) ℝ)) k) τ = ∑ b ∈ s, (F b) τ := by
        intro s F
        induction s using Finset.cons_induction with
        | empty => rfl
        | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, FunLike.coe_add, Pi.add_apply, ih]
      simp only [heckePrimeFun, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
        FunLike.coe_add, FunLike.coe_smul, hsum_eval]
      rfl
    rw [peterssonInnerNorm_congr hsplit (fun _ => rfl), peterssonInnerNorm_add_left]
    have hsum_inner : ∀ s : Finset ℕ,
        peterssonInnerNorm H k (∑ b ∈ s, mkB h₁ b) (mkR h₂) =
          ∑ b ∈ s, peterssonInnerNorm H k (mkB h₁ b) (mkR h₂) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp [peterssonInnerNorm_zero_left]
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, peterssonInnerNorm_add_left, ih]
    rw [hsum_inner, hterm_inf h₁ h₂]
    simp_rw [hterm_b h₁ h₂]
    simp [add_mul]
  -- Apply `peterssonInnerNorm_slash_adjugate` to `αp` (with `glAdjugate αp = αp_adj`)!
  have hadj_raw := peterssonInnerNorm_slash_adjugate αp (heckeMatB_det_pos p hp.ne_zero 0)
    (Γ := Gamma1 q) f.1 g.1
  have hH_le_1 : H ≤ Gamma1 q ⊓ conjGL (Gamma1 q) (αp.map (Rat.castHom ℝ)) :=
    le_inf hH_le_G1 (hH_le_B 0)
  have hH_le_2 : H ≤ Gamma1 q ⊓ conjGL (Gamma1 q) ((glAdjugate αp).map (Rat.castHom ℝ)) := by
    rw [hadj_eq]; exact le_inf hH_le_G1 hH_le_Inf
  have hadj_H : peterssonInnerNorm H k (mkB f 0) (mkR g) =
      peterssonInnerNorm H k (mkR f) (mkInf g) := by
    rw [← peterssonInnerNorm_restrict hH_le_1] at hadj_raw
    rw [← peterssonInnerNorm_restrict hH_le_2] at hadj_raw
    have hL : peterssonInnerNorm H k (mkB f 0) (mkR g) =
        peterssonInnerNorm H k
          (CuspForm.restrict (Subgroup.map_mono hH_le_1)
            (CuspForm.restrict (Subgroup.map_mono inf_le_right) (cuspFormSlashConjGL αp f.1)))
          (CuspForm.restrict (Subgroup.map_mono hH_le_1)
            (CuspForm.restrict (Subgroup.map_mono inf_le_left) g.1)) :=
      peterssonInnerNorm_congr (fun _ => rfl) (fun _ => rfl)
    have hR : peterssonInnerNorm H k (mkR f) (mkInf g) =
        peterssonInnerNorm H k
          (CuspForm.restrict (Subgroup.map_mono hH_le_2)
            (CuspForm.restrict (Subgroup.map_mono inf_le_left) f.1))
          (CuspForm.restrict (Subgroup.map_mono hH_le_2)
            (CuspForm.restrict (Subgroup.map_mono inf_le_right) (cuspFormSlashConjGL (glAdjugate αp) g.1))) :=
      peterssonInnerNorm_congr (fun _ => rfl) (fun τ => by
        change ((g.1 : ℍ → ℂ) ∣[k] (αp_adj.map (Rat.castHom ℝ))) τ =
          ((g.1 : ℍ → ℂ) ∣[k] ((glAdjugate αp).map (Rat.castHom ℝ))) τ
        rw [hadj_eq])
    rw [hL, hR, hadj_raw]
  -- Now relate `⟨f, g ∣ αp_adj⟩` to `⟨f, g ∣ αp⟩` via `hterm_inf g f` and conjugate symmetry!
  have hrel : peterssonInnerNorm H k (mkR f) (mkInf g) =
      conj (χ (p : ZMod q)) * peterssonInnerNorm H k (mkR f) (mkB g 0) := by
    have hgf := hterm_inf g f
    rw [peterssonInnerNorm_smul_left] at hgf
    have hconj_gf := congrArg conj hgf
    simp only [map_mul, Complex.conj_conj, peterssonInnerNorm_conj_symm] at hconj_gf
    -- `χ p * ⟨f, g ∣ αp_adj⟩ = ⟨f, g ∣ αp⟩`!
    calc peterssonInnerNorm H k (mkR f) (mkInf g)
        = (conj (χ (p : ZMod q)) * χ (p : ZMod q)) * peterssonInnerNorm H k (mkR f) (mkInf g) := by
            rw [mul_comm (conj _), hchi_sq, one_mul]
      _ = conj (χ (p : ZMod q)) * (χ (p : ZMod q) * peterssonInnerNorm H k (mkR f) (mkInf g)) := by
            ring
      _ = conj (χ (p : ZMod q)) * peterssonInnerNorm H k (mkR f) (mkB g 0) := by rw [hconj_gf]
  -- Finish!
  have hRHS_eq : peterssonInnerNorm (Gamma1 q) k f.1 (heckePrimeOpChi q k χ p hp g).1 =
      ((p : ℂ) + 1) * peterssonInnerNorm H k (mkR f) (mkB g 0) := by
    have h := congrArg conj (hTp_eq g f)
    simp only [map_mul, map_add, map_natCast, map_one, peterssonInnerNorm_conj_symm] at h
    exact h
  rw [hTp_eq f g, hRHS_eq, hadj_H, hrel]
  ring

/-- **Full Petersson Adjointness for `T_n` (`Nat.Coprime n q`):**
`⟨T_n f, g⟩_norm = conj (χ n) · ⟨f, T_n g⟩_norm` on `S_k(Γ₁(q), χ)`. -/
theorem peterssonInnerNorm_heckeOpChi_coprime {q : ℕ} [NeZero q] {k : ℤ}
    {χ : DirichletCharacter ℂ q} {n : ℕ} (hcop : Nat.Coprime n q)
    (f g : nebentypusSubmodule q k χ) :
    peterssonInnerNorm (Gamma1 q) k (heckeOpChi q k χ n f).1 g.1 =
      conj (χ (n : ZMod q)) *
        peterssonInnerNorm (Gamma1 q) k f.1 (heckeOpChi q k χ n g).1 := by
  induction n using Nat.recOnPosPrimePosCoprime generalizing f g with
  | zero =>
    simp [peterssonInnerNorm_zero_left, peterssonInnerNorm_zero_right]
  | one =>
    simp
  | prime_pow p r hp hr =>
    have hpq : ¬ p ∣ q := hp.coprime_iff_not_dvd.mp (hcop.coprime_dvd_left (dvd_pow_self p hr.ne'))
    have hunit_p : IsUnit (p : ZMod q) := (ZMod.isUnit_iff_coprime p q).mpr (hp.coprime_iff_not_dvd.mpr hpq)
    have hchi_sq : χ (p : ZMod q) * conj (χ (p : ZMod q)) = 1 :=
      dirichletCharacter_mul_conj_eq_one χ hunit_p
    clear hr hcop
    induction r using Nat.strong_induction_on generalizing f g with
    | ind r ih =>
      match r with
      | 0 => simp
      | 1 =>
        simpa [heckeOpChi_prime hp] using peterssonInnerNorm_heckePrimeOpChi hp hpq f g
      | s + 2 =>
        rw [heckeOpChi_prime_pow_succ hp s]
        set c : ℂ := χ (p : ZMod q) * (p : ℂ) ^ (k - 1)
        have hL_sub : peterssonInnerNorm (Gamma1 q) k
            ((heckeOpChi q k χ p * heckeOpChi q k χ (p ^ (s + 1)) -
              c • heckeOpChi q k χ (p ^ s)) f).1 g.1 =
            peterssonInnerNorm (Gamma1 q) k
              (heckeOpChi q k χ p (heckeOpChi q k χ (p ^ (s + 1)) f)).1 g.1 -
            conj c * peterssonInnerNorm (Gamma1 q) k (heckeOpChi q k χ (p ^ s) f).1 g.1 := by
          change peterssonInnerNorm (Gamma1 q) k
            ((heckeOpChi q k χ p (heckeOpChi q k χ (p ^ (s + 1)) f)).1 -
              c • (heckeOpChi q k χ (p ^ s) f).1) g.1 = _
          rw [sub_eq_add_neg, peterssonInnerNorm_add_left,
            show -(c • (heckeOpChi q k χ (p ^ s) f).1) = (-c) • (heckeOpChi q k χ (p ^ s) f).1 by
              rw [_root_.neg_smul],
            peterssonInnerNorm_smul_left, map_neg, neg_mul, ← sub_eq_add_neg]
        have hR_sub : peterssonInnerNorm (Gamma1 q) k f.1
            ((heckeOpChi q k χ p * heckeOpChi q k χ (p ^ (s + 1)) -
              c • heckeOpChi q k χ (p ^ s)) g).1 =
            peterssonInnerNorm (Gamma1 q) k f.1
              (heckeOpChi q k χ p (heckeOpChi q k χ (p ^ (s + 1)) g)).1 -
            c * peterssonInnerNorm (Gamma1 q) k f.1 (heckeOpChi q k χ (p ^ s) g).1 := by
          change peterssonInnerNorm (Gamma1 q) k f.1
            ((heckeOpChi q k χ p (heckeOpChi q k χ (p ^ (s + 1)) g)).1 -
              c • (heckeOpChi q k χ (p ^ s) g).1) = _
          rw [sub_eq_add_neg, peterssonInnerNorm_add_right,
            show -(c • (heckeOpChi q k χ (p ^ s) g).1) = (-c) • (heckeOpChi q k χ (p ^ s) g).1 by
              rw [_root_.neg_smul],
            peterssonInnerNorm_smul_right, neg_mul, ← sub_eq_add_neg]
        rw [hL_sub, hR_sub]
        have h1 : peterssonInnerNorm (Gamma1 q) k
            (heckeOpChi q k χ p (heckeOpChi q k χ (p ^ (s + 1)) f)).1 g.1 =
            conj (χ (p : ZMod q)) * conj (χ ((p ^ (s + 1) : ℕ) : ZMod q)) *
              peterssonInnerNorm (Gamma1 q) k f.1
                (heckeOpChi q k χ (p ^ (s + 1)) (heckeOpChi q k χ p g)).1 := by
          rw [heckeOpChi_prime hp, peterssonInnerNorm_heckePrimeOpChi hp hpq,
            ih (s + 1) (by omega), ← heckeOpChi_prime hp, mul_assoc]
        have hcomm_pg : heckeOpChi q k χ (p ^ (s + 1)) (heckeOpChi q k χ p g) =
            heckeOpChi q k χ p (heckeOpChi q k χ (p ^ (s + 1)) g) :=
          congrArg (fun T => T g) (heckeOpChi_comm (p ^ (s + 1)) p)
        rw [hcomm_pg] at h1
        rw [h1, ih s (by omega)]
        have hconj_p : conj ((p : ℂ) ^ (k - 1)) = (p : ℂ) ^ (k - 1) := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_zpow, Complex.conj_ofReal,
            Complex.ofReal_zpow, Complex.ofReal_natCast]
        have hconj_c : conj c = conj (χ (p : ZMod q)) * (p : ℂ) ^ (k - 1) := by
          simp [c, map_mul, hconj_p]
        have hchi_pow : ∀ m : ℕ, χ ((p ^ m : ℕ) : ZMod q) = χ (p : ZMod q) ^ m := fun m => by
          rw [Nat.cast_pow, map_pow]
        simp only [hconj_c, hchi_pow, map_pow, c]
        -- Check `conj(χ p) * conj(χ p)^s = conj(χ p)^(s+2) * χ p` using `χ p * conj(χ p) = 1`!
        have hkey : conj (χ (p : ZMod q)) ^ (s + 2) * χ (p : ZMod q) =
            conj (χ (p : ZMod q)) ^ (s + 1) := by
          calc conj (χ (p : ZMod q)) ^ (s + 2) * χ (p : ZMod q)
              = conj (χ (p : ZMod q)) ^ (s + 1) * (χ (p : ZMod q) * conj (χ (p : ZMod q))) := by ring
            _ = conj (χ (p : ZMod q)) ^ (s + 1) := by rw [hchi_sq, mul_one]
        rw [mul_sub]
        congr 1
        · ring
        · calc conj (χ (p : ZMod q)) * (p : ℂ) ^ (k - 1) *
                (conj (χ (p : ZMod q)) ^ s * peterssonInnerNorm (Gamma1 q) k f.1 (heckeOpChi q k χ (p ^ s) g).1)
              = conj (χ (p : ZMod q)) ^ (s + 1) * (p : ℂ) ^ (k - 1) *
                  peterssonInnerNorm (Gamma1 q) k f.1 (heckeOpChi q k χ (p ^ s) g).1 := by ring
            _ = (conj (χ (p : ZMod q)) ^ (s + 2) * χ (p : ZMod q)) * (p : ℂ) ^ (k - 1) *
                  peterssonInnerNorm (Gamma1 q) k f.1 (heckeOpChi q k χ (p ^ s) g).1 := by rw [hkey]
            _ = conj (χ (p : ZMod q)) ^ (s + 2) *
                  (χ (p : ZMod q) * (p : ℂ) ^ (k - 1) *
                    peterssonInnerNorm (Gamma1 q) k f.1 (heckeOpChi q k χ (p ^ s) g).1) := by ring
  | coprime a b _ _ hcab iha ihb =>
    rw [heckeOpChi_mul_coprime hcab, mul_apply_eq_comp,
      iha (hcop.coprime_dvd_left (dvd_mul_right a b)),
      ihb (hcop.coprime_dvd_left (dvd_mul_left b a))]
    have hcomm_ab : heckeOpChi q k χ b (heckeOpChi q k χ a g) =
        heckeOpChi q k χ a (heckeOpChi q k χ b g) :=
      congrArg (fun T => T g) (heckeOpChi_comm b a)
    rw [hcomm_ab, ← mul_assoc, ← map_mul, ← map_mul, ← Nat.cast_mul]
    rfl

/-- **Petersson Self-Adjointness on `S_k(Γ₀(q))` (`Nat.Coprime n q`):**
`⟨T_n f, g⟩_norm = ⟨f, T_n g⟩_norm`. -/
theorem peterssonInnerNorm_heckeOpGamma0_coprime {q : ℕ} [NeZero q] {k : ℤ} {n : ℕ}
    (hcop : Nat.Coprime n q) (f g : CuspForm (Gamma0 q) k) :
    peterssonInnerNorm (Gamma0 q) k (heckeOpGamma0 q k n f) g =
      peterssonInnerNorm (Gamma0 q) k f (heckeOpGamma0 q k n g) := by
  have h1 := peterssonInnerNorm_heckeOpChi_coprime (χ := (1 : DirichletCharacter ℂ q)) hcop
    (gamma0EquivNebentypusOne q k f) (gamma0EquivNebentypusOne q k g)
  have hunit : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hcop
  rw [MulChar.one_apply hunit, map_one, one_mul] at h1
  have hL : peterssonInnerNorm (Gamma0 q) k (heckeOpGamma0 q k n f) g =
      peterssonInnerNorm (Gamma1 q) k (heckeOpChi q k 1 n (gamma0EquivNebentypusOne q k f)).1
        (gamma0EquivNebentypusOne q k g).1 := by
    rw [← peterssonInnerNorm_restrict (Gamma1_in_Gamma0 q)]
    exact peterssonInnerNorm_congr (fun _ => rfl) (fun _ => rfl)
  have hR : peterssonInnerNorm (Gamma0 q) k f (heckeOpGamma0 q k n g) =
      peterssonInnerNorm (Gamma1 q) k (gamma0EquivNebentypusOne q k f).1
        (heckeOpChi q k 1 n (gamma0EquivNebentypusOne q k g)).1 := by
    rw [← peterssonInnerNorm_restrict (Gamma1_in_Gamma0 q)]
    exact peterssonInnerNorm_congr (fun _ => rfl) (fun _ => rfl)
  rw [hL, hR, h1]

/-- `heckeOpGamma0 q k n` is a symmetric (self-adjoint) linear operator on the Hilbert space
`CuspForm (Gamma0 q) k` for every `Nat.Coprime n q`. -/
theorem heckeOpGamma0_isSymmetric {q : ℕ} [NeZero q] {k : ℤ} {n : ℕ} (hcop : Nat.Coprime n q) :
    (heckeOpGamma0 q k n).IsSymmetric := fun f g =>
  peterssonInnerNorm_heckeOpGamma0_coprime hcop f g

/-- Concrete non-vacuity witness: `T₂` is self-adjoint on `S₁₂(Γ₀(1))` and `T₆ = T₂ ∘ T₃`. -/
example :
    (heckeOpGamma0 1 12 2).IsSymmetric ∧
      heckeOpGamma0 1 12 6 = heckeOpGamma0 1 12 2 * heckeOpGamma0 1 12 3 :=
  ⟨heckeOpGamma0_isSymmetric (Nat.coprime_one_right 2),
    heckeOpGamma0_mul_coprime (by decide : Nat.Coprime 2 3)⟩

end Foundations.LibGL2
