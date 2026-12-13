/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-GL2` :
Partial Atkin–Lehner involutions `W_p` on `CuspForm (Gamma0 q) k` for prime `p ∣ q` with
`Nat.Coprime p (q / p)`, proving `atkinLehnerOp_sq : W_p (W_p f) = f`, Petersson unitarity,
and self-adjointness.
-/
import Foundations.LibGL2.Fricke

set_option autoImplicit false

namespace Foundations.LibGL2

open Complex UpperHalfPlane ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open FormalMath.ModularForms
open scoped MatrixGroups ModularForm Real Pointwise ComplexConjugate

/-! ## 2. Partial Atkin–Lehner Involution `W_p` (`p ∣ q`, `(p, q / p) = 1`) -/

/-- Bézout integer `x` with `p * x - (q / p) * y = 1` when `Nat.Coprime p (q / p)`. -/
def alX (q p : ℕ) : ℤ := Nat.gcdA p (q / p)

/-- Bézout integer `y` with `p * x - (q / p) * y = 1` when `Nat.Coprime p (q / p)`. -/
def alY (q p : ℕ) : ℤ := -Nat.gcdB p (q / p)

lemma al_bezout {q p : ℕ} (hcop : Nat.Coprime p (q / p)) :
    (p : ℤ) * alX q p - ((q / p : ℕ) : ℤ) * alY q p = 1 := by
  have h := Nat.gcd_eq_gcd_ab p (q / p)
  rw [hcop.gcd_eq_one, Nat.cast_one] at h
  simp only [alX, alY]; linarith

/-- Partial Atkin–Lehner matrix `w_p = [[p * x, y], [q, p]] ∈ GL₂⁺(ℚ)` of determinant `p`. -/
noncomputable def atkinLehnerMat (q p : ℕ) (hp : p.Prime) (hdvd : p ∣ q)
    (hcop : Nat.Coprime p (q / p)) : GL (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![((p : ℤ) * alX q p : ℚ), (alY q p : ℚ); (q : ℚ), (p : ℚ)] (by
      rw [Matrix.det_fin_two_of]
      have hq : (q : ℤ) = (p : ℤ) * ((q / p : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
      have hdetZ : ((p : ℤ) * alX q p) * (p : ℤ) - alY q p * (q : ℤ) = (p : ℤ) := by
        rw [hq]; linear_combination (p : ℤ) * al_bezout hcop
      have hdetQ : ((p : ℤ) * alX q p : ℚ) * (p : ℚ) - (alY q p : ℚ) * (q : ℚ) = (p : ℚ) := by
        exact_mod_cast hdetZ
      rw [hdetQ]; exact_mod_cast hp.ne_zero)

lemma atkinLehnerMat_det (q p : ℕ) (hp : p.Prime) (hdvd : p ∣ q) (hcop : Nat.Coprime p (q / p)) :
    ((atkinLehnerMat q p hp hdvd hcop).det : ℚ) = (p : ℚ) := by
  change (!![((p : ℤ) * alX q p : ℚ), (alY q p : ℚ); (q : ℚ), (p : ℚ)]).det = (p : ℚ)
  rw [Matrix.det_fin_two_of]
  have hq : (q : ℤ) = (p : ℤ) * ((q / p : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
  have hdetZ : ((p : ℤ) * alX q p) * (p : ℤ) - alY q p * (q : ℤ) = (p : ℤ) := by
    rw [hq]; linear_combination (p : ℤ) * al_bezout hcop
  exact_mod_cast hdetZ

lemma atkinLehnerMat_det_pos (q p : ℕ) (hp : p.Prime) (hdvd : p ∣ q) (hcop : Nat.Coprime p (q / p)) :
    0 < ((atkinLehnerMat q p hp hdvd hcop).det.val : ℝ) := by
  rw [atkinLehnerMat_det]; exact_mod_cast hp.pos

/-- `w_p * w_p = (p • 1) * σ_p` with `σ_p ∈ Gamma0 q`. -/
private lemma atkinLehnerMat_sq (q p : ℕ) (hp : p.Prime) (hdvd : p ∣ q)
    (hcop : Nat.Coprime p (q / p)) :
    ∃ σ : SL(2, ℤ), σ ∈ Gamma0 q ∧
      ((atkinLehnerMat q p hp hdvd hcop).map (Rat.castHom ℝ)) *
        ((atkinLehnerMat q p hp hdvd hcop).map (Rat.castHom ℝ)) =
        (σ : GL (Fin 2) ℝ) * (Units.mk0 (p : ℝ) (Nat.cast_ne_zero.mpr hp.ne_zero) • (1 : GL (Fin 2) ℝ)) := by
  set x := alX q p
  set y := alY q p
  set q' : ℤ := ((q / p : ℕ) : ℤ)
  have hq : (q : ℤ) = (p : ℤ) * q' := by
    dsimp only [q']; exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
  have hbez : (p : ℤ) * x - q' * y = 1 := al_bezout hcop
  let σ : SL(2, ℤ) := ⟨!![(p : ℤ) * x ^ 2 + q' * y, y * (x + 1);
    (q : ℤ) * (x + 1), q' * y + (p : ℤ)], by
      rw [Matrix.det_fin_two_of, hq]; linear_combination ((p : ℤ) * x - q' * y + 1) * hbez⟩
  refine ⟨σ, by rw [Gamma0_mem]; simp [σ], ?_⟩
  have hval : ∀ (τ : SL(2, ℤ)) r s, ((τ : GL (Fin 2) ℝ).val) r s = (τ.1 r s : ℝ) :=
    fun _ _ _ => rfl
  have hqR : (q : ℝ) = (p : ℝ) * (q' : ℝ) := by exact_mod_cast hq
  apply Units.ext; ext i j
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hval]
  fin_cases i <;> fin_cases j <;>
    simp [atkinLehnerMat, σ, x, y] <;>
    ((try rw [hqR]); ring)

/-- `atkinLehnerMat` normalizes `Gamma0 q`: `conjGL (Gamma0 q) w_p = Gamma0 q`. -/
lemma conjGL_gamma0_atkinLehnerMat (q p : ℕ) (hp : p.Prime) (hdvd : p ∣ q)
    (hcop : Nat.Coprime p (q / p)) :
    conjGL (Gamma0 q) ((atkinLehnerMat q p hp hdvd hcop).map (Rat.castHom ℝ)) = Gamma0 q := by
  set x := alX q p
  set y := alY q p
  set q' : ℤ := ((q / p : ℕ) : ℤ)
  have hq : (q : ℤ) = (p : ℤ) * q' := by
    dsimp only [q']; exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
  have hbez : (p : ℤ) * x - q' * y = 1 := al_bezout hcop
  have hsub : ∀ γ ∈ Gamma0 q,
      ∃ δ ∈ Gamma0 q, (δ : GL (Fin 2) ℝ) * ((atkinLehnerMat q p hp hdvd hcop).map (Rat.castHom ℝ)) =
        ((atkinLehnerMat q p hp hdvd hcop).map (Rat.castHom ℝ)) * (γ : GL (Fin 2) ℝ) := by
    intro γ hγ
    set a := γ 0 0; set b := γ 0 1; set c := γ 1 0; set d := γ 1 1
    have hdet : a * d - b * c = 1 := by have h := γ.2; rw [Matrix.det_fin_two] at h; exact h
    have hc : (q : ℤ) ∣ c := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)
    obtain ⟨c', hc'⟩ := hc
    let d00 : ℤ := (p : ℤ) * x * a + y * (q : ℤ) * c' - x * (q : ℤ) * b - y * q' * d
    let d01 : ℤ := -x * y * a - y ^ 2 * q' * c' + (p : ℤ) * x ^ 2 * b + x * y * d
    let d10 : ℤ := (q : ℤ) * (a + (p : ℤ) * c' - q' * b - d)
    let d11 : ℤ := -q' * y * a - (q : ℤ) * y * c' + (q : ℤ) * x * b + (p : ℤ) * x * d
    let W : Matrix (Fin 2) (Fin 2) ℤ := !![(p : ℤ) * x, y; (q : ℤ), (p : ℤ)]
    let Wadj : Matrix (Fin 2) (Fin 2) ℤ := !![(p : ℤ), -y; -(q : ℤ), (p : ℤ) * x]
    let δM : Matrix (Fin 2) (Fin 2) ℤ := !![d00, d01; d10, d11]
    have hW_det : W.det = (p : ℤ) := by
      rw [Matrix.det_fin_two_of, hq]; linear_combination (p : ℤ) * hbez
    have hWadj_det : Wadj.det = (p : ℤ) := by
      rw [Matrix.det_fin_two_of, hq]; linear_combination (p : ℤ) * hbez
    have hWadjW : Wadj * W = (p : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [W, Wadj, Matrix.mul_apply]
      · rw [hq]; linear_combination (p : ℤ) * hbez
      · ring
      · ring
      · rw [hq]; linear_combination (p : ℤ) * hbez
    have hγmat : γ.1 = !![a, b; c, d] := by
      ext r s; fin_cases r <;> fin_cases s <;> rfl
    have hmul_int : W * γ.1 * Wadj = (p : ℤ) • δM := by
      rw [hγmat]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [W, Wadj, δM, d00, d01, d10, d11, Matrix.mul_apply] <;>
        (rw [hc', hq]; ring)
    have hdet_δ : δM.det = 1 := by
      have h1 := congrArg Matrix.det hmul_int
      simp only [Matrix.det_mul, hW_det, γ.2, hWadj_det, Matrix.det_smul, Fintype.card_fin] at h1
      exact mul_left_cancel₀ (pow_ne_zero 2 (by exact_mod_cast hp.ne_zero))
        (by linarith : (p : ℤ) ^ 2 * δM.det = (p : ℤ) ^ 2 * 1)
    let δ : SL(2, ℤ) := ⟨δM, hdet_δ⟩
    refine ⟨δ, by rw [Gamma0_mem]; simp [δ, δM, d10], ?_⟩
    have hcomm_int : δ.1 * W = W * γ.1 := by
      have h1 : (p : ℤ) • (δ.1 * W) = (p : ℤ) • (W * γ.1) := by
        calc (p : ℤ) • (δ.1 * W)
            = ((p : ℤ) • δM) * W := by rw [Matrix.smul_mul]
          _ = (W * γ.1 * Wadj) * W := by rw [← hmul_int]
          _ = W * γ.1 * (Wadj * W) := by rw [Matrix.mul_assoc]
          _ = W * γ.1 * ((p : ℤ) • 1) := by rw [hWadjW]
          _ = (p : ℤ) • (W * γ.1) := by rw [Matrix.mul_smul, Matrix.mul_one]
      ext i j
      have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M i j) h1
      simp only [Matrix.smul_apply, smul_eq_mul] at hij
      exact mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0) hij
    apply Units.ext; ext i j
    have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => (M i j : ℝ)) hcomm_int
    have hW_map : ∀ r s, ((atkinLehnerMat q p hp hdvd hcop).map (Rat.castHom ℝ)).val r s = (W r s : ℝ) := by
      intro r s; fin_cases r <;> fin_cases s <;> simp [atkinLehnerMat, W, x, y]
    have hval : ∀ (τ : SL(2, ℤ)) r s, ((τ : GL (Fin 2) ℝ).val) r s = (τ.1 r s : ℝ) :=
      fun _ _ _ => rfl
    have hL : (((δ : GL (Fin 2) ℝ) * (atkinLehnerMat q p hp hdvd hcop).map (Rat.castHom ℝ)).val) i j =
        ((δ.1 * W) i j : ℝ) := by
      simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hW_map, hval,
        Int.cast_add, Int.cast_mul]
    have hR : (((atkinLehnerMat q p hp hdvd hcop).map (Rat.castHom ℝ) * (γ : GL (Fin 2) ℝ)).val) i j =
        ((W * γ.1) i j : ℝ) := by
      simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hW_map, hval,
        Int.cast_add, Int.cast_mul]
    rw [hL, hR, hij]
  obtain ⟨σ, hσ, hsq⟩ := atkinLehnerMat_sq q p hp hdvd hcop
  ext γ
  rw [CongruenceSubgroup.mem_conjGL]
  constructor
  · rintro ⟨δ, hδ, hδeq⟩
    obtain ⟨ε, hε, hεeq⟩ := hsub δ hδ
    have hγeq : (γ : GL (Fin 2) ℝ) = ((σ⁻¹ * ε * σ : SL(2, ℤ)) : GL (Fin 2) ℝ) := by
      have h1 : ((atkinLehnerMat q p hp hdvd hcop).map (Rat.castHom ℝ)) * (γ : GL (Fin 2) ℝ) =
          (δ : GL (Fin 2) ℝ) * ((atkinLehnerMat q p hp hdvd hcop).map (Rat.castHom ℝ)) := by
        rw [hδeq, inv_mul_cancel_right]
      have h2 : (((atkinLehnerMat q p hp hdvd hcop).map (Rat.castHom ℝ)) *
          ((atkinLehnerMat q p hp hdvd hcop).map (Rat.castHom ℝ))) * (γ : GL (Fin 2) ℝ) =
          (ε : GL (Fin 2) ℝ) *
            (((atkinLehnerMat q p hp hdvd hcop).map (Rat.castHom ℝ)) *
              ((atkinLehnerMat q p hp hdvd hcop).map (Rat.castHom ℝ))) := by
        rw [mul_assoc, h1, ← mul_assoc, ← hεeq, mul_assoc]
      rw [hsq] at h2
      have hcomm : ∀ z : GL (Fin 2) ℝ,
          (Units.mk0 (p : ℝ) (Nat.cast_ne_zero.mpr hp.ne_zero) • (1 : GL (Fin 2) ℝ)) * z =
            z * (Units.mk0 (p : ℝ) (Nat.cast_ne_zero.mpr hp.ne_zero) • (1 : GL (Fin 2) ℝ)) := by
        intro z; apply Units.ext; ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> ring
      rw [mul_assoc, hcomm, ← mul_assoc, ← mul_assoc] at h2
      have h3 := mul_right_cancel h2
      simp only [map_mul, map_inv]
      calc (γ : GL (Fin 2) ℝ)
          = (σ : GL (Fin 2) ℝ)⁻¹ * ((σ : GL (Fin 2) ℝ) * (γ : GL (Fin 2) ℝ)) := by group
        _ = (σ : GL (Fin 2) ℝ)⁻¹ * ((ε : GL (Fin 2) ℝ) * (σ : GL (Fin 2) ℝ)) := by rw [h3]
        _ = (σ : GL (Fin 2) ℝ)⁻¹ * (ε : GL (Fin 2) ℝ) * (σ : GL (Fin 2) ℝ) := by group
    exact (sl_int_mapGL_injective hγeq) ▸ mul_mem (mul_mem (inv_mem hσ) hε) hσ
  · intro hγ
    obtain ⟨δ, hδ, hδeq⟩ := hsub γ hγ
    exact ⟨δ, hδ, eq_mul_inv_of_mul_eq hδeq⟩

/-- Partial Atkin–Lehner involution `W_p : CuspForm (Gamma0 q) k →ₗ[ℂ] CuspForm (Gamma0 q) k`
for prime `p ∣ q` with `Nat.Coprime p (q / p)`. -/
noncomputable def atkinLehnerOp (q p : ℕ) [NeZero q] (k : ℤ) (hp : p.Prime) (hdvd : p ∣ q)
    (hcop : Nat.Coprime p (q / p)) :
    CuspForm (Gamma0 q) k →ₗ[ℂ] CuspForm (Gamma0 q) k where
  toFun f :=
    frickeScale p k • CuspForm.restrict
      (Subgroup.map_mono (conjGL_gamma0_atkinLehnerMat q p hp hdvd hcop).symm.le)
      (cuspFormSlashConjGL (atkinLehnerMat q p hp hdvd hcop) f)
  map_add' f g := by
    ext τ
    change frickeScale p k *
        (((f : ℍ → ℂ) + (g : ℍ → ℂ)) ∣[k] ((atkinLehnerMat q p hp hdvd hcop).map (Rat.castHom ℝ))) τ =
      frickeScale p k * ((f : ℍ → ℂ) ∣[k] ((atkinLehnerMat q p hp hdvd hcop).map (Rat.castHom ℝ))) τ +
      frickeScale p k * ((g : ℍ → ℂ) ∣[k] ((atkinLehnerMat q p hp hdvd hcop).map (Rat.castHom ℝ))) τ
    rw [SlashAction.add_slash, Pi.add_apply, mul_add]
  map_smul' c f := by
    ext τ
    have hdetℝ : 0 < ((atkinLehnerMat q p hp hdvd hcop).map (Rat.castHom ℝ)).val.det := by
      rw [← Matrix.GeneralLinearGroup.val_det_apply, map_ratCast_det]
      exact atkinLehnerMat_det_pos q p hp hdvd hcop
    have hσ : UpperHalfPlane.σ ((atkinLehnerMat q p hp hdvd hcop).map (Rat.castHom ℝ)) =
        ContinuousAlgEquiv.refl ℝ ℂ := by
      unfold UpperHalfPlane.σ; exact ite_eq_left_iff.mpr fun h => absurd hdetℝ h
    change frickeScale p k *
        ((c • (f : ℍ → ℂ)) ∣[k] ((atkinLehnerMat q p hp hdvd hcop).map (Rat.castHom ℝ))) τ =
      c * (frickeScale p k * ((f : ℍ → ℂ) ∣[k] ((atkinLehnerMat q p hp hdvd hcop).map (Rat.castHom ℝ))) τ)
    rw [ModularForm.smul_slash, hσ, ContinuousAlgEquiv.refl_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- **Involution Property:** `W_p (W_p f) = f`. -/
theorem atkinLehnerOp_sq {q p : ℕ} [NeZero q] (k : ℤ) (hp : p.Prime) (hdvd : p ∣ q)
    (hcop : Nat.Coprime p (q / p)) (f : CuspForm (Gamma0 q) k) :
    atkinLehnerOp q p k hp hdvd hcop (atkinLehnerOp q p k hp hdvd hcop f) = f := by
  have hdetℝ : 0 < ((atkinLehnerMat q p hp hdvd hcop).map (Rat.castHom ℝ)).val.det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, map_ratCast_det]
    exact atkinLehnerMat_det_pos q p hp hdvd hcop
  have hσ : UpperHalfPlane.σ ((atkinLehnerMat q p hp hdvd hcop).map (Rat.castHom ℝ)) =
      ContinuousAlgEquiv.refl ℝ ℂ := by
    unfold UpperHalfPlane.σ; exact ite_eq_left_iff.mpr fun h => absurd hdetℝ h
  have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  obtain ⟨σ, hσ_mem, hsq⟩ := atkinLehnerMat_sq q p hp hdvd hcop
  ext τ
  change frickeScale p k *
      ((frickeScale p k • ((f : ℍ → ℂ) ∣[k] ((atkinLehnerMat q p hp hdvd hcop).map (Rat.castHom ℝ)))) ∣[k]
        ((atkinLehnerMat q p hp hdvd hcop).map (Rat.castHom ℝ))) τ = f τ
  have hinv_σ : (f : ℍ → ℂ) ∣[k] (σ : GL (Fin 2) ℝ) = f :=
    f.slash_action_eq' (σ : GL (Fin 2) ℝ) ⟨σ, hσ_mem, rfl⟩
  rw [ModularForm.smul_slash, hσ, ContinuousAlgEquiv.refl_apply, Pi.smul_apply, smul_eq_mul,
    ← mul_assoc, frickeScale_sq hp.ne_zero k, ← SlashAction.slash_mul, hsq,
    SlashAction.slash_mul, hinv_σ,
    slash_scalar_pos hppos, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
    ← zpow_add₀ (Complex.ofReal_ne_zero.mpr hppos.ne')]
  have hexp : (2 - k) + (k - 2) = 0 := by ring
  rw [hexp, zpow_zero, one_mul]

/-- **Unitarity of `W_p`:** `⟨W_p f, W_p g⟩_norm = ⟨f, g⟩_norm`. -/
theorem peterssonInnerNorm_atkinLehnerOp {q p : ℕ} [NeZero q] (k : ℤ) (hp : p.Prime)
    (hdvd : p ∣ q) (hcop : Nat.Coprime p (q / p)) (f g : CuspForm (Gamma0 q) k) :
    peterssonInnerNorm (Gamma0 q) k
        (atkinLehnerOp q p k hp hdvd hcop f) (atkinLehnerOp q p k hp hdvd hcop g) =
      peterssonInnerNorm (Gamma0 q) k f g := by
  have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  unfold atkinLehnerOp
  simp only [LinearMap.coe_mk, AddHom.coe_mk, peterssonInnerNorm_smul_left,
    peterssonInnerNorm_smul_right]
  rw [peterssonInnerNorm_restrict (conjGL_gamma0_atkinLehnerMat q p hp hdvd hcop).symm.le,
    peterssonInnerNorm_slash_GLPos (atkinLehnerMat q p hp hdvd hcop)
      (atkinLehnerMat_det_pos q p hp hdvd hcop) f g, atkinLehnerMat_det]
  have hconj : conj (frickeScale p k) = frickeScale p k := Complex.conj_ofReal _
  rw [hconj, ← mul_assoc, ← mul_assoc, frickeScale_sq hp.ne_zero k]
  have hcast : (((p : ℚ) : ℝ) : ℂ) = ((p : ℝ) : ℂ) := by simp
  rw [hcast, ← zpow_add₀ (Complex.ofReal_ne_zero.mpr hppos.ne')]
  have hexp : (2 - k) + (k - 2) = 0 := by ring
  rw [hexp, zpow_zero, one_mul]

/-- **Self-Adjointness of `W_p`:** `⟨W_p f, g⟩_norm = ⟨f, W_p g⟩_norm`. -/
theorem atkinLehnerOp_isSymmetric {q p : ℕ} [NeZero q] (k : ℤ) (hp : p.Prime)
    (hdvd : p ∣ q) (hcop : Nat.Coprime p (q / p)) :
    (atkinLehnerOp q p k hp hdvd hcop).IsSymmetric := fun f g => by
  change peterssonInnerNorm (Gamma0 q) k (atkinLehnerOp q p k hp hdvd hcop f) g =
    peterssonInnerNorm (Gamma0 q) k f (atkinLehnerOp q p k hp hdvd hcop g)
  rw [← peterssonInnerNorm_atkinLehnerOp k hp hdvd hcop (atkinLehnerOp q p k hp hdvd hcop f) g,
    atkinLehnerOp_sq k hp hdvd hcop f]

/-- Concrete non-vacuity witness: `atkinLehnerOp 2 2 12` is an involutive symmetric operator
on `S₁₂(Γ₀(2))`. -/
example :
    (atkinLehnerOp 2 2 12 Nat.prime_two dvd_rfl (by decide)).IsSymmetric :=
  atkinLehnerOp_isSymmetric 12 Nat.prime_two dvd_rfl (by decide)

end Foundations.LibGL2
