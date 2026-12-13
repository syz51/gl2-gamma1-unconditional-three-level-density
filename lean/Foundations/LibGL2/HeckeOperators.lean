/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-GL2` :
Prime Hecke operators `T_p` (`p ∤ q`) and `U_p` (`p ∣ q`) on Mathlib's `CuspForm (Gamma0 q) k`
and nebentypus subspaces `nebentypusSubmodule q k χ ≤ CuspForm (Gamma1 q) k`, explicit `P¹(𝔽_p)`
coset-permutation invariance, exact `q`-expansion formulas via `ModularFormClass.qExpansion_coeff_unique`,
and compatibility with `FormalMath.ModularForms.Interface.IsHeckeEigenformAt`.
-/
import Foundations.LibGL2.HeckeMatrices

/-!
# Prime Hecke Operators `T_p` and `U_p` on `Γ₀(q)` and `Γ₁(q)` with Nebentypus `χ`

* `heckePrimeOpChi q k χ p hp` and `heckePrimeOpGamma0 q k p hp`: linear endomorphisms giving
  `T_p` when `p ∤ q` and `U_p` when `p ∣ q` (unified since `χ p = 0` for `p ∣ q`).
* `coeff_heckePrimeOpChi` and `coeff_heckePrimeOpGamma0`: exact `q`-expansion formula
  `a_n(T_p f) = a_{pn}(f) + 1_{p ∣ n} χ(p) p^(k-1) a_{n/p}(f)`, yielding exact equivalence with
  `IsHeckeEigenformAt`.
-/

set_option autoImplicit false

namespace Foundations.LibGL2

open Complex UpperHalfPlane ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open FormalMath.ModularForms
open scoped MatrixGroups ModularForm Real Pointwise

/-! ## 1. Unified `P¹(𝔽_p)` Coset Permutation and Prime Hecke Operators `T_p` / `U_p` -/

/-- Raw function for the prime Hecke operator `T_p` (`p ∤ q`) or `U_p` (`p ∣ q`):
`heckePrimeFun q k χ p hp f = ∑_{b < p} (f ∣[k] β_b) + χ(p) • (f ∣[k] β_∞)`. -/
noncomputable def heckePrimeFun (q : ℕ) (k : ℤ) (χ : DirichletCharacter ℂ q)
    (p : ℕ) (hp : p.Prime) (f : ℍ → ℂ) : ℍ → ℂ :=
  (∑ b ∈ Finset.range p, f ∣[k] ((heckeMatB p hp.ne_zero b).map (Rat.castHom ℝ))) +
    χ (p : ZMod q) • (f ∣[k] ((heckeMatInf p hp.ne_zero).map (Rat.castHom ℝ)))

/-- For a prime `p`, the Möbius action of `γ ∈ SL(2, ℤ)` on `P¹(𝔽_p) = Option (ZMod p)`. -/
private def heckeCosetMap (p : ℕ) [Fact p.Prime] (γ : SL(2, ℤ)) :
    Option (ZMod p) → Option (ZMod p)
  | some r =>
      let a : ZMod p := γ 0 0
      let b : ZMod p := γ 0 1
      let c : ZMod p := γ 1 0
      let d : ZMod p := γ 1 1
      if a + r * c = 0 then none else some ((b + r * d) / (a + r * c))
  | none =>
      let c : ZMod p := γ 1 0
      let d : ZMod p := γ 1 1
      if c = 0 then none else some (d / c)

private lemma heckeCosetMap_inv_left (p : ℕ) [Fact p.Prime] (γ : SL(2, ℤ)) (x : Option (ZMod p)) :
    heckeCosetMap p γ⁻¹ (heckeCosetMap p γ x) = x := by
  have hdet : ((γ 0 0 : ℤ) : ZMod p) * ((γ 1 1 : ℤ) : ZMod p) -
      ((γ 0 1 : ℤ) : ZMod p) * ((γ 1 0 : ℤ) : ZMod p) = 1 := by
    have hγdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      have h := γ.2; rw [Matrix.det_fin_two] at h; exact h
    have h := congrArg (Int.cast (R := ZMod p)) hγdet
    simpa using h
  have hinv00 : ((γ⁻¹ 0 0 : ℤ) : ZMod p) = ((γ 1 1 : ℤ) : ZMod p) := by
    simp [Matrix.SpecialLinearGroup.SL2_inv_expl]
  have hinv01 : ((γ⁻¹ 0 1 : ℤ) : ZMod p) = -((γ 0 1 : ℤ) : ZMod p) := by
    simp [Matrix.SpecialLinearGroup.SL2_inv_expl]
  have hinv10 : ((γ⁻¹ 1 0 : ℤ) : ZMod p) = -((γ 1 0 : ℤ) : ZMod p) := by
    simp [Matrix.SpecialLinearGroup.SL2_inv_expl]
  have hinv11 : ((γ⁻¹ 1 1 : ℤ) : ZMod p) = ((γ 0 0 : ℤ) : ZMod p) := by
    simp [Matrix.SpecialLinearGroup.SL2_inv_expl]
  cases x with
  | none =>
    simp only [heckeCosetMap, hinv00, hinv01, hinv10, hinv11]
    set a : ZMod p := ((γ 0 0 : ℤ) : ZMod p)
    set b : ZMod p := ((γ 0 1 : ℤ) : ZMod p)
    set c : ZMod p := ((γ 1 0 : ℤ) : ZMod p)
    set d : ZMod p := ((γ 1 1 : ℤ) : ZMod p)
    by_cases hc : c = 0
    · simp [hc]
    · simp only [hc, ↓reduceIte]
      have hden : d + -(d / c * c) = 0 := by field_simp [hc]; ring
      simp [hden]
  | some r =>
    simp only [heckeCosetMap, hinv00, hinv01, hinv10, hinv11]
    set a : ZMod p := ((γ 0 0 : ℤ) : ZMod p)
    set b : ZMod p := ((γ 0 1 : ℤ) : ZMod p)
    set c : ZMod p := ((γ 1 0 : ℤ) : ZMod p)
    set d : ZMod p := ((γ 1 1 : ℤ) : ZMod p)
    by_cases hrc : a + r * c = 0
    · simp only [hrc, ↓reduceIte]
      have hc : c ≠ 0 := by
        intro hc0
        have ha0 : a = 0 := by simpa [hc0] using hrc
        simp [hc0, ha0] at hdet
      have hnegc : -c ≠ 0 := neg_ne_zero.mpr hc
      simp only [hnegc, ↓reduceIte]
      congr 1
      have ha_eq : a = -(r * c) := eq_neg_of_add_eq_zero_left hrc
      rw [ha_eq]; field_simp [hc]
    · simp only [hrc, ↓reduceIte]
      have hden : d + (b + r * d) / (a + r * c) * -c = 1 / (a + r * c) := by
        field_simp [hrc]; linear_combination hdet
      have hden_ne : d + (b + r * d) / (a + r * c) * -c ≠ 0 := by
        rw [hden]; exact one_div_ne_zero hrc
      simp only [hden_ne, ↓reduceIte]
      congr 1
      rw [hden]; field_simp [hrc]; linear_combination r * hdet

/-- The right-multiplication action of `γ ∈ SL(2, ℤ)` induces a bijection on `P¹(𝔽_p)`. -/
private def heckeCosetPerm (p : ℕ) [Fact p.Prime] (γ : SL(2, ℤ)) : Equiv.Perm (Option (ZMod p)) where
  toFun := heckeCosetMap p γ
  invFun := heckeCosetMap p γ⁻¹
  left_inv := heckeCosetMap_inv_left p γ
  right_inv x := by simpa using heckeCosetMap_inv_left p γ⁻¹ x

/-- Indexing the `p + 1` Hecke summands by `x : Option (ZMod p)`. -/
private noncomputable def heckeTerm (q : ℕ) (k : ℤ) (χ : DirichletCharacter ℂ q)
    (p : ℕ) (hp : p.Prime) (f : ℍ → ℂ) : Option (ZMod p) → (ℍ → ℂ)
  | some r => f ∣[k] ((heckeMatB p hp.ne_zero r.val).map (Rat.castHom ℝ))
  | none => χ (p : ZMod q) • (f ∣[k] ((heckeMatInf p hp.ne_zero).map (Rat.castHom ℝ)))

private lemma heckePrimeFun_eq_sum_option (q : ℕ) (k : ℤ) (χ : DirichletCharacter ℂ q)
    (p : ℕ) [Fact p.Prime] (hp : p.Prime) (f : ℍ → ℂ) :
    heckePrimeFun q k χ p hp f = ∑ x : Option (ZMod p), heckeTerm q k χ p hp f x := by
  unfold heckePrimeFun
  rw [Fintype.sum_option, add_comm]
  congr 1
  refine Finset.sum_nbij (fun b => (b : ZMod p)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro b₁ hb₁ b₂ hb₂ heq
    have hv := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hb₁),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hb₂)] at hv
  · intro r _
    exact ⟨r.val, Finset.mem_range.mpr r.val_lt, by simp⟩
  · intro b hb
    simp [heckeTerm, ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)]

/-- Core coset-intertwining identity for a single term `x : Option (ZMod p)` and `γ ∈ Gamma0 q`. -/
private lemma heckeTerm_slash_gamma0 {q : ℕ} [NeZero q] {k : ℤ} {χ : DirichletCharacter ℂ q}
    {p : ℕ} [Fact p.Prime] (hp : p.Prime) {f : CuspForm (Gamma1 q) k} (hf : HasNebentypus χ f)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 q) (x : Option (ZMod p)) :
    (heckeTerm q k χ p hp f x) ∣[k] γ =
      χ ((γ 1 1 : ℤ) : ZMod q) • heckeTerm q k χ p hp f (heckeCosetMap p γ x) := by
  set a : ℤ := γ 0 0
  set b : ℤ := γ 0 1
  set c : ℤ := γ 1 0
  set d : ℤ := γ 1 1
  have hdetγ : a * d - b * c = 1 := by
    have h := γ.2; rw [Matrix.det_fin_two] at h; exact h
  have hc0_q : (c : ZMod q) = 0 := Gamma0_mem.mp hγ
  have hq_dvd_c : (q : ℤ) ∣ c := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc0_q
  have hlift : ∀ (β₁ β₂ : GL (Fin 2) ℚ) (_hβ₂ : 0 < (β₂.det.val : ℝ)) (δ : SL(2, ℤ)), δ ∈ Gamma0 q →
      (β₁.val * γ.1.map (Int.castRingHom ℚ) = δ.1.map (Int.castRingHom ℚ) * β₂.val) →
      ((f : ℍ → ℂ) ∣[k] (β₁.map (Rat.castHom ℝ))) ∣[k] γ =
        χ ((δ 1 1 : ℤ) : ZMod q) • ((f : ℍ → ℂ) ∣[k] (β₂.map (Rat.castHom ℝ))) := by
    intro β₁ β₂ hβ₂ δ hδ hmat
    have hGL : (β₁.map (Rat.castHom ℝ)) * (γ : GL (Fin 2) ℝ) =
        (δ : GL (Fin 2) ℝ) * (β₂.map (Rat.castHom ℝ)) := by
      apply Units.ext
      ext i j
      have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => (Rat.castHom ℝ) (M i j)) hmat
      have h1 : ((β₁.map (Rat.castHom ℝ) * (γ : GL (Fin 2) ℝ)).val) i j =
          (Rat.castHom ℝ) ((β₁.val * γ.1.map (Int.castRingHom ℚ)) i j) := by
        simp [Matrix.mul_apply, Matrix.GeneralLinearGroup.map]
      have h2 : (((δ : GL (Fin 2) ℝ) * β₂.map (Rat.castHom ℝ)).val) i j =
          (Rat.castHom ℝ) ((δ.1.map (Int.castRingHom ℚ) * β₂.val) i j) := by
        simp [Matrix.mul_apply, Matrix.GeneralLinearGroup.map]
      rw [h1, h2, hij]
    have hdetℝ : 0 < (β₂.map (Rat.castHom ℝ)).val.det := by
      rw [← Matrix.GeneralLinearGroup.val_det_apply, map_ratCast_det]
      exact hβ₂
    have hσ : UpperHalfPlane.σ (β₂.map (Rat.castHom ℝ)) = ContinuousAlgEquiv.refl ℝ ℂ := by
      unfold UpperHalfPlane.σ; exact ite_eq_left_iff.mpr fun h => absurd hdetℝ h
    calc ((f : ℍ → ℂ) ∣[k] (β₁.map (Rat.castHom ℝ))) ∣[k] γ
        = ((f : ℍ → ℂ) ∣[k] (β₁.map (Rat.castHom ℝ))) ∣[k] (γ : GL (Fin 2) ℝ) := rfl
      _ = (f : ℍ → ℂ) ∣[k] ((β₁.map (Rat.castHom ℝ)) * (γ : GL (Fin 2) ℝ)) :=
          (SlashAction.slash_mul k _ _ _).symm
      _ = (f : ℍ → ℂ) ∣[k] ((δ : GL (Fin 2) ℝ) * (β₂.map (Rat.castHom ℝ))) := by rw [hGL]
      _ = ((f : ℍ → ℂ) ∣[k] (δ : GL (Fin 2) ℝ)) ∣[k] (β₂.map (Rat.castHom ℝ)) :=
          SlashAction.slash_mul k _ _ _
      _ = ((f : ℍ → ℂ) ∣[k] δ) ∣[k] (β₂.map (Rat.castHom ℝ)) := rfl
      _ = (χ ((δ 1 1 : ℤ) : ZMod q) • (f : ℍ → ℂ)) ∣[k] (β₂.map (Rat.castHom ℝ)) := by
          rw [hf δ hδ]
      _ = χ ((δ 1 1 : ℤ) : ZMod q) • ((f : ℍ → ℂ) ∣[k] (β₂.map (Rat.castHom ℝ))) := by
          rw [ModularForm.smul_slash, hσ]; rfl
  have hMatB_val : ∀ r : ℕ, (heckeMatB p hp.ne_zero r).val =
      (!![(1 : ℤ), (r : ℤ); 0, (p : ℤ)]).map (Int.castRingHom ℚ) := fun r => by
    ext i j; fin_cases i <;> fin_cases j <;> simp [heckeMatB, upperTriGL]
  have hMatInf_val : (heckeMatInf p hp.ne_zero).val =
      (!![(p : ℤ), 0; 0, 1]).map (Int.castRingHom ℚ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [heckeMatInf, upperTriGL]
  have hLiftZ : ∀ {A B C D : Matrix (Fin 2) (Fin 2) ℤ}, A * B = C * D →
      A.map (Int.castRingHom ℚ) * B.map (Int.castRingHom ℚ) =
        C.map (Int.castRingHom ℚ) * D.map (Int.castRingHom ℚ) := fun h =>
    (RingHom.map_mul (Int.castRingHom ℚ).mapMatrix _ _).symm.trans
      ((congrArg (Int.castRingHom ℚ).mapMatrix h).trans
        (RingHom.map_mul (Int.castRingHom ℚ).mapMatrix _ _))
  cases x with
  | some r =>
    dsimp only [heckeCosetMap]
    split_ifs with hrc
    · -- Case 2: `p ∣ a + r.val * c`, maps `β_r` to `β_∞`.
      have hrc' : ((a : ZMod p) + r * (c : ZMod p)) = 0 := hrc
      have hdvd : (p : ℤ) ∣ a + (r.val : ℤ) * c := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa [ZMod.natCast_zmod_val] using hrc'
      obtain ⟨s, hs⟩ := hdvd
      let δ : SL(2, ℤ) := ⟨!![s, b + (r.val : ℤ) * d; c, (p : ℤ) * d], by
        rw [Matrix.det_fin_two_of]; linear_combination -d * hs + hdetγ⟩
      have hδ : δ ∈ Gamma0 q := by rw [Gamma0_mem]; exact hc0_q
      have hmat : (heckeMatB p hp.ne_zero r.val).val * γ.1.map (Int.castRingHom ℚ) =
          δ.1.map (Int.castRingHom ℚ) * (heckeMatInf p hp.ne_zero).val := by
        rw [hMatB_val, hMatInf_val]
        refine hLiftZ ?_
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [δ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        · change 1 * a + (r.val : ℤ) * c = s * (p : ℤ) + (b + (r.val : ℤ) * d) * 0
          linear_combination hs
        · change 1 * b + (r.val : ℤ) * d = s * 0 + (b + (r.val : ℤ) * d) * 1; ring
        · change 0 * a + (p : ℤ) * c = c * (p : ℤ) + (p : ℤ) * d * 0; ring
        · change 0 * b + (p : ℤ) * d = c * 0 + (p : ℤ) * d * 1; ring
      have h1 := hlift (heckeMatB p hp.ne_zero r.val) (heckeMatInf p hp.ne_zero)
        (heckeMatInf_det_pos p hp.ne_zero) δ hδ hmat
      simp only [heckeTerm, δ, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Int.cast_mul, Int.cast_natCast, map_mul] at h1 ⊢
      rw [h1, smul_smul, mul_comm]
    · -- Case 1: `p ∤ a + r.val * c`, maps `β_r` to `β_{r'}`.
      have hrc' : ((a : ZMod p) + r * (c : ZMod p)) ≠ 0 := hrc
      set r' : ZMod p := ((b : ZMod p) + r * (d : ZMod p)) / ((a : ZMod p) + r * (c : ZMod p))
      have hdvd : (p : ℤ) ∣ (b + (r.val : ℤ) * d) - (r'.val : ℤ) * (a + (r.val : ℤ) * c) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
          r']
        rw [div_mul_cancel₀ _ hrc', sub_self]
      obtain ⟨t, ht⟩ := hdvd
      let δ : SL(2, ℤ) := ⟨!![a + (r.val : ℤ) * c, t; (p : ℤ) * c, d - (r'.val : ℤ) * c], by
        rw [Matrix.det_fin_two_of]; linear_combination c * ht + hdetγ⟩
      have hδ : δ ∈ Gamma0 q := by rw [Gamma0_mem]; simp [δ, hc0_q]
      have hmat : (heckeMatB p hp.ne_zero r.val).val * γ.1.map (Int.castRingHom ℚ) =
          δ.1.map (Int.castRingHom ℚ) * (heckeMatB p hp.ne_zero r'.val).val := by
        rw [hMatB_val, hMatB_val]
        refine hLiftZ ?_
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [δ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        · change 1 * a + (r.val : ℤ) * c = (a + (r.val : ℤ) * c) * 1 + t * 0; ring
        · change 1 * b + (r.val : ℤ) * d = (a + (r.val : ℤ) * c) * (r'.val : ℤ) + t * (p : ℤ)
          linear_combination ht
        · change 0 * a + (p : ℤ) * c = (p : ℤ) * c * 1 + (d - (r'.val : ℤ) * c) * 0; ring
        · change 0 * b + (p : ℤ) * d = (p : ℤ) * c * (r'.val : ℤ) + (d - (r'.val : ℤ) * c) * (p : ℤ)
          ring
      have h1 := hlift (heckeMatB p hp.ne_zero r.val) (heckeMatB p hp.ne_zero r'.val)
        (heckeMatB_det_pos p hp.ne_zero r'.val) δ hδ hmat
      have hδ11 : ((δ 1 1 : ℤ) : ZMod q) = ((d : ℤ) : ZMod q) := by simp [δ, hc0_q]
      simpa [heckeTerm, hδ11] using h1
  | none =>
    dsimp only [heckeCosetMap]
    split_ifs with hc
    · -- Case 3: `p ∣ c`, maps `β_∞` to `β_∞`.
      have hc' : (c : ZMod p) = 0 := hc
      by_cases hpq : p ∣ q
      · -- Subcase `p ∣ q`: `χ p = 0`, both sides vanish!
        have hnonunit : ¬ IsUnit (p : ZMod q) := by
          rw [ZMod.isUnit_iff_coprime]
          intro hcop
          exact hp.not_dvd_one (hcop.dvd_of_dvd_mul_left (dvd_mul_of_dvd_left hpq 1))
        simp [heckeTerm, MulChar.map_nonunit χ hnonunit]
      · -- Subcase `p ∤ q`: `q ∣ c / p`.
        obtain ⟨c', hc'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc'
        have hqc' : (q : ℤ) ∣ c' := by
          have hcop : IsCoprime (q : ℤ) (p : ℤ) := by
            exact_mod_cast (hp.coprime_iff_not_dvd.mpr hpq).symm
          exact hcop.dvd_of_dvd_mul_left (by rwa [← hc'])
        let δ : SL(2, ℤ) := ⟨!![a, (p : ℤ) * b; c', d], by
          rw [Matrix.det_fin_two_of]; linear_combination b * hc' + hdetγ⟩
        have hδ : δ ∈ Gamma0 q := by rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hqc'
        have hmat : (heckeMatInf p hp.ne_zero).val * γ.1.map (Int.castRingHom ℚ) =
            δ.1.map (Int.castRingHom ℚ) * (heckeMatInf p hp.ne_zero).val := by
          rw [hMatInf_val]
          refine hLiftZ ?_
          ext i j; fin_cases i <;> fin_cases j <;>
            simp only [δ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          · change (p : ℤ) * a + 0 * c = a * (p : ℤ) + (p : ℤ) * b * 0; ring
          · change (p : ℤ) * b + 0 * d = a * 0 + (p : ℤ) * b * 1; ring
          · change 0 * a + 1 * c = c' * (p : ℤ) + d * 0; linear_combination hc'
          · change 0 * b + 1 * d = c' * 0 + d * 1; ring
        have h1 := hlift (heckeMatInf p hp.ne_zero) (heckeMatInf p hp.ne_zero)
          (heckeMatInf_det_pos p hp.ne_zero) δ hδ hmat
        simp only [heckeTerm, ModularForm.SL_smul_slash, h1, δ, Matrix.of_apply,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_smul, mul_comm]
    · -- Case 4: `p ∤ c`, maps `β_∞` to `β_{d/c}`.
      have hc' : (c : ZMod p) ≠ 0 := hc
      set r' : ZMod p := (d : ZMod p) / (c : ZMod p)
      have hdvd : (p : ℤ) ∣ d - c * (r'.val : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, r']
        rw [mul_div_cancel₀ _ hc', sub_self]
      obtain ⟨d', hd'⟩ := hdvd
      let δ : SL(2, ℤ) := ⟨!![(p : ℤ) * a, b - a * (r'.val : ℤ); c, d'], by
        rw [Matrix.det_fin_two_of]; linear_combination -a * hd' + hdetγ⟩
      have hδ : δ ∈ Gamma0 q := by rw [Gamma0_mem]; exact hc0_q
      have hmat : (heckeMatInf p hp.ne_zero).val * γ.1.map (Int.castRingHom ℚ) =
          δ.1.map (Int.castRingHom ℚ) * (heckeMatB p hp.ne_zero r'.val).val := by
        rw [hMatInf_val, hMatB_val]
        refine hLiftZ ?_
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [δ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        · change (p : ℤ) * a + 0 * c = (p : ℤ) * a * 1 + (b - a * (r'.val : ℤ)) * 0; ring
        · change (p : ℤ) * b + 0 * d = (p : ℤ) * a * (r'.val : ℤ) + (b - a * (r'.val : ℤ)) * (p : ℤ)
          ring
        · change 0 * a + 1 * c = c * 1 + d' * 0; ring
        · change 0 * b + 1 * d = c * (r'.val : ℤ) + d' * (p : ℤ); linear_combination hd'
      have h1 := hlift (heckeMatInf p hp.ne_zero) (heckeMatB p hp.ne_zero r'.val)
        (heckeMatB_det_pos p hp.ne_zero r'.val) δ hδ hmat
      have hchi_eq : χ (p : ZMod q) * χ ((d' : ℤ) : ZMod q) = χ ((d : ℤ) : ZMod q) := by
        rw [← map_mul]
        congr 1
        have hcast := congrArg (Int.cast (R := ZMod q)) hd'
        simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, hc0_q, zero_mul, sub_zero] at hcast
        exact hcast.symm
      simp only [heckeTerm, ModularForm.SL_smul_slash, h1, δ, Matrix.of_apply,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_smul, hchi_eq]

/-- Nebentypus transformation law for `heckePrimeFun` under all `γ ∈ Gamma0 q`. -/
theorem heckePrimeFun_slash_gamma0 {q : ℕ} [NeZero q] {k : ℤ} {χ : DirichletCharacter ℂ q}
    {p : ℕ} (hp : p.Prime) {f : CuspForm (Gamma1 q) k} (hf : HasNebentypus χ f)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 q) :
    (heckePrimeFun q k χ p hp f) ∣[k] γ =
      χ ((γ 1 1 : ℤ) : ZMod q) • heckePrimeFun q k χ p hp f := by
  have : Fact p.Prime := ⟨hp⟩
  rw [heckePrimeFun_eq_sum_option, SlashAction.sum_slash]
  simp_rw [heckeTerm_slash_gamma0 hp hf hγ, ← Finset.smul_sum]
  congr 1
  exact Equiv.sum_comp (heckeCosetPerm p γ) (heckeTerm q k χ p hp f)

/-- Prime Hecke operator `T_p` (when `p ∤ q`) or `U_p` (when `p ∣ q`) as a `ℂ`-linear endomorphism
of `nebentypusSubmodule q k χ`. -/
noncomputable def heckePrimeOpChi (q : ℕ) [NeZero q] (k : ℤ) (χ : DirichletCharacter ℂ q)
    (p : ℕ) (hp : p.Prime) :
    nebentypusSubmodule q k χ →ₗ[ℂ] nebentypusSubmodule q k χ where
  toFun f :=
    ⟨{ toFun := heckePrimeFun q k χ p hp f.1
       slash_action_eq' := fun g hg => by
         rcases hg with ⟨γ, hγ, rfl⟩
         have h0 : γ ∈ Gamma0 q := Gamma1_in_Gamma0 q hγ
         have h11 : ((γ 1 1 : ℤ) : ZMod q) = 1 := (Gamma1_mem q γ).mp hγ |>.2.1
         have h := heckePrimeFun_slash_gamma0 hp f.2 h0
         change heckePrimeFun q k χ p hp f.1 ∣[k] γ = heckePrimeFun q k χ p hp f.1
         simpa [h11] using h
       holo' := by
         unfold heckePrimeFun
         refine MDifferentiable.add ?_ ?_
         · exact MDifferentiable.sum fun b _ => f.1.holo'.slash k _
         · exact (f.1.holo'.slash k _).const_smul (χ (p : ZMod q))
       zero_at_cusps' := fun {c} hc γ hγ => by
         have hcusp_conj : ∀ (β : GL (Fin 2) ℚ),
             UpperHalfPlane.IsZeroAtImInfty (((f.1 : ℍ → ℂ) ∣[k] (β.map (Rat.castHom ℝ))) ∣[k] γ) := by
           intro β
           have : (ConjAct.toConjAct (β.map (Rat.castHom ℝ))⁻¹ •
               (Gamma1 q : Subgroup (GL (Fin 2) ℝ))).IsArithmetic := by
             simpa [map_inv] using Subgroup.IsArithmetic.conj (Gamma1 q : Subgroup (GL (Fin 2) ℝ)) β⁻¹
           have hc' : IsCusp c (ConjAct.toConjAct (β.map (Rat.castHom ℝ))⁻¹ •
               (Gamma1 q : Subgroup (GL (Fin 2) ℝ))) := by
             rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc ⊢
             exact hc
           exact (CuspForm.translate f.1 (β.map (Rat.castHom ℝ))).zero_at_cusps' hc' γ hγ
         unfold heckePrimeFun
         rw [SlashAction.add_slash, SlashAction.sum_slash, ModularForm.smul_slash]
         have hsum : UpperHalfPlane.IsZeroAtImInfty
             (∑ b ∈ Finset.range p, ((f.1 : ℍ → ℂ) ∣[k] ((heckeMatB p hp.ne_zero b).map (Rat.castHom ℝ))) ∣[k] γ) := by
           have haux : ∀ s : Finset ℕ, UpperHalfPlane.IsZeroAtImInfty
               (∑ b ∈ s, ((f.1 : ℍ → ℂ) ∣[k] ((heckeMatB p hp.ne_zero b).map (Rat.castHom ℝ))) ∣[k] γ) := by
             intro s
             induction s using Finset.cons_induction with
             | empty =>
               rw [Finset.sum_empty]
               exact tendsto_const_nhds
             | cons b s hb ih =>
               rw [Finset.sum_cons]
               simpa [UpperHalfPlane.IsZeroAtImInfty, Filter.ZeroAtFilter] using
                 (hcusp_conj (heckeMatB p hp.ne_zero b)).add ih
           exact haux (Finset.range p)
         have hinf : UpperHalfPlane.IsZeroAtImInfty
             (UpperHalfPlane.σ γ (χ (p : ZMod q)) •
               (((f.1 : ℍ → ℂ) ∣[k] ((heckeMatInf p hp.ne_zero).map (Rat.castHom ℝ))) ∣[k] γ)) := by
           change Filter.Tendsto (fun x : ℍ => UpperHalfPlane.σ γ (χ (p : ZMod q)) •
             (((f.1 : ℍ → ℂ) ∣[k] ((heckeMatInf p hp.ne_zero).map (Rat.castHom ℝ))) ∣[k] γ) x)
             UpperHalfPlane.atImInfty (nhds 0)
           simpa using
             (hcusp_conj (heckeMatInf p hp.ne_zero)).const_smul (UpperHalfPlane.σ γ (χ (p : ZMod q)))
         simpa [UpperHalfPlane.IsZeroAtImInfty, Filter.ZeroAtFilter] using hsum.add hinf },
      fun σ hσ => heckePrimeFun_slash_gamma0 hp f.2 hσ⟩
  map_add' f g := by
    ext τ
    change (heckePrimeFun q k χ p hp ((f.1 : ℍ → ℂ) + (g.1 : ℍ → ℂ))) τ =
      (heckePrimeFun q k χ p hp (f.1 : ℍ → ℂ)) τ + (heckePrimeFun q k χ p hp (g.1 : ℍ → ℂ)) τ
    simp only [heckePrimeFun, SlashAction.add_slash, Finset.sum_add_distrib, smul_add, Pi.add_apply]
    ring
  map_smul' c f := by
    ext τ
    have hsmul_mat : ∀ (β : GL (Fin 2) ℚ), 0 < (β.det.val : ℝ) →
        (c • (f.1 : ℍ → ℂ)) ∣[k] (β.map (Rat.castHom ℝ)) =
          c • ((f.1 : ℍ → ℂ) ∣[k] (β.map (Rat.castHom ℝ))) := by
      intro β hβ
      have hdetℝ : 0 < (β.map (Rat.castHom ℝ)).val.det := by
        rw [← Matrix.GeneralLinearGroup.val_det_apply, map_ratCast_det]
        exact hβ
      have hσ : UpperHalfPlane.σ (β.map (Rat.castHom ℝ)) = ContinuousAlgEquiv.refl ℝ ℂ := by
        unfold UpperHalfPlane.σ; exact ite_eq_left_iff.mpr fun h => absurd hdetℝ h
      rw [ModularForm.smul_slash, hσ]; rfl
    change (heckePrimeFun q k χ p hp (c • (f.1 : ℍ → ℂ))) τ =
      c * (heckePrimeFun q k χ p hp (f.1 : ℍ → ℂ)) τ
    simp only [heckePrimeFun]
    rw [hsmul_mat _ (heckeMatInf_det_pos p hp.ne_zero), smul_comm (χ (p : ZMod q)) c]
    simp_rw [hsmul_mat _ (heckeMatB_det_pos p hp.ne_zero _), ← Finset.smul_sum]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Prime Hecke operator `T_p` (`p ∤ q`) or `U_p` (`p ∣ q`) on `CuspForm (Gamma0 q) k`. -/
noncomputable def heckePrimeOpGamma0 (q : ℕ) [NeZero q] (k : ℤ) (p : ℕ) (hp : p.Prime) :
    CuspForm (Gamma0 q) k →ₗ[ℂ] CuspForm (Gamma0 q) k :=
  (gamma0EquivNebentypusOne q k).symm.toLinearMap.comp
    ((heckePrimeOpChi q k 1 p hp).comp (gamma0EquivNebentypusOne q k).toLinearMap)

/-! ## 4. Exact `q`-Expansion Formulas & Compatibility with `IsHeckeEigenformAt` -/

/-- Root-of-unity orthogonality: `(p : ℂ)⁻¹ * ∑_{b < p} exp(2πi m b / p) = 1` if `p ∣ m` else `0`. -/
private lemma root_of_unity_avg {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (p : ℂ)⁻¹ * ∑ b ∈ Finset.range p, Complex.exp (2 * π * Complex.I * (m : ℂ) * (b : ℂ) / (p : ℂ)) =
      if p ∣ m then 1 else 0 := by
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let ζ : ℂ := Complex.exp (2 * π * Complex.I * (m : ℂ) / (p : ℂ))
  have hpow : ∀ b : ℕ, Complex.exp (2 * π * Complex.I * (m : ℂ) * (b : ℂ) / (p : ℂ)) = ζ ^ b := by
    intro b
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  simp_rw [hpow]
  by_cases hpm : p ∣ m
  · obtain ⟨t, rfl⟩ := hpm
    have hζ1 : ζ = 1 := by
      simp only [ζ, Nat.cast_mul]
      have : 2 * π * Complex.I * ((p : ℂ) * (t : ℂ)) / (p : ℂ) = (t : ℂ) * (2 * π * Complex.I) := by
        field_simp [hpC]
      rw [this, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    simp [hζ1, hpC]
  · have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hmul : (m : ℂ) / (p : ℂ) = (n : ℂ) := by
        apply mul_right_cancel₀ hpi
        calc (m : ℂ) / (p : ℂ) * (2 * π * Complex.I)
            = 2 * π * Complex.I * (m : ℂ) / (p : ℂ) := by ring
          _ = (n : ℂ) * (2 * π * Complex.I) := hn
      have hZ : (m : ℤ) = (p : ℤ) * n := by
        have hC : (m : ℂ) = (p : ℂ) * (n : ℂ) := by
          rw [mul_comm]; exact (div_eq_iff hpC).mp hmul
        exact_mod_cast hC
      have hdiv : (p : ℤ) ∣ (m : ℤ) := ⟨n, hZ⟩
      exact hpm (Int.ofNat_dvd.mp hdiv)
    have hζp : ζ ^ p = 1 := by
      rw [← Complex.exp_nat_mul]
      have : (p : ℂ) * (2 * π * Complex.I * (m : ℂ) / (p : ℂ)) =
          (m : ℂ) * (2 * π * Complex.I) := by field_simp [hpC]
      rw [this, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    have hsum0 : ∑ b ∈ Finset.range p, ζ ^ b = 0 := by
      rw [geom_sum_eq hζ_ne, hζp, sub_self, zero_div]
    simp [hpm, hsum0]

/-- `1 ∈ (Gamma1 q).strictPeriods` for every `q : ℕ`. -/
lemma one_mem_strictPeriods_gamma1 (q : ℕ) :
    (1 : ℝ) ∈ (Gamma1 q : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff]
  refine ⟨ModularGroup.T, ?_, ?_⟩
  · change ModularGroup.T ∈ Gamma1 q; rw [Gamma1_mem]; simp [ModularGroup.T]
  · apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.T]

/-- `1 ∈ (Gamma0 q).strictPeriods` for every `q : ℕ`. -/
lemma one_mem_strictPeriods_gamma0 (q : ℕ) :
    (1 : ℝ) ∈ (Gamma0 q : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff]
  exact Subgroup.map_mono (Gamma1_in_Gamma0 q)
    ((Subgroup.mem_strictPeriods_iff).mp (one_mem_strictPeriods_gamma1 q))

instance instFactIsCuspInftyGamma1 (q : ℕ) :
    Fact (IsCusp OnePoint.infty (Gamma1 q : Subgroup (GL (Fin 2) ℝ))) :=
  ⟨(Gamma1 q : Subgroup (GL (Fin 2) ℝ)).isCusp_of_mem_strictPeriods one_pos
    (one_mem_strictPeriods_gamma1 q)⟩

instance instFactIsCuspInftyGamma0 (q : ℕ) :
    Fact (IsCusp OnePoint.infty (Gamma0 q : Subgroup (GL (Fin 2) ℝ))) :=
  ⟨(Gamma0 q : Subgroup (GL (Fin 2) ℝ)).isCusp_of_mem_strictPeriods one_pos
    (one_mem_strictPeriods_gamma0 q)⟩

/-- **Exact `q`-Expansion Formula for `heckePrimeOpChi` (`T_p` / `U_p`):**
`a_n(T_p f) = a_{p n}(f) + (if p ∣ n then χ(p) · p^(k - 1) · a_{n / p}(f) else 0)`. -/
theorem coeff_heckePrimeOpChi {q : ℕ} [NeZero q] {k : ℤ} {χ : DirichletCharacter ℂ q}
    {p : ℕ} (hp : p.Prime) (f : nebentypusSubmodule q k χ) (n : ℕ) :
    RamanujanPeterssonNebentypus.coeff (heckePrimeOpChi q k χ p hp f).1 n =
      RamanujanPeterssonNebentypus.coeff f.1 (p * n) +
        if p ∣ n then χ (p : ZMod q) * (p : ℂ) ^ (k - 1) *
          RamanujanPeterssonNebentypus.coeff f.1 (n / p) else 0 := by
  let a : ℕ → ℂ := RamanujanPeterssonNebentypus.coeff f.1
  let c : ℕ → ℂ := fun m =>
    a (p * m) + if p ∣ m then χ (p : ZMod q) * (p : ℂ) ^ (k - 1) * a (m / p) else 0
  suffices hsum : ∀ τ : ℍ,
      HasSum (fun m => c m • Function.Periodic.qParam 1 τ ^ m) ((heckePrimeOpChi q k χ p hp f).1 τ) by
    exact (ModularFormClass.qExpansion_coeff_unique one_pos (one_mem_strictPeriods_gamma1 q) hsum n).symm
  intro τ
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  -- Part 1: Sum of `β_b` terms gives `∑ m, a (p * m) * q^m`.
  have hB : HasSum (fun m => a (p * m) • Function.Periodic.qParam 1 τ ^ m)
      (∑ b ∈ Finset.range p, ((f.1 : ℍ → ℂ) ∣[k] ((heckeMatB p hp.ne_zero b).map (Rat.castHom ℝ))) τ) := by
    have hb_sum : ∀ b ∈ Finset.range p,
        HasSum (fun m => ((p : ℂ)⁻¹ * a m *
            Complex.exp (2 * π * Complex.I * (m : ℂ) * (b : ℂ) / (p : ℂ))) *
            Complex.exp (2 * π * Complex.I * (m : ℂ) * (τ : ℂ) / (p : ℂ)))
          (((f.1 : ℍ → ℂ) ∣[k] ((heckeMatB p hp.ne_zero b).map (Rat.castHom ℝ))) τ) := by
      intro b _
      rw [slash_heckeMatB]
      have hq := (ModularForm.hasSum_qExpansion f.1 one_pos (one_mem_strictPeriods_gamma1 q)
        (((heckeMatB p hp.ne_zero b).map (Rat.castHom ℝ)) • τ)).mul_left (p : ℂ)⁻¹
      refine hq.congr_fun fun m => ?_
      have hcoe : ((((heckeMatB p hp.ne_zero b).map (Rat.castHom ℝ)) • τ : ℍ) : ℂ) =
          ((τ : ℂ) + (b : ℂ)) / (p : ℂ) := by
        simpa [heckeMatB] using upperTriGL_smul_coe one_ne_zero hp.ne_zero b τ
      have hexp : Function.Periodic.qParam 1 (((heckeMatB p hp.ne_zero b).map (Rat.castHom ℝ)) • τ : ℍ) ^ m =
          Complex.exp (2 * π * Complex.I * (m : ℂ) * (b : ℂ) / (p : ℂ)) *
            Complex.exp (2 * π * Complex.I * (m : ℂ) * (τ : ℂ) / (p : ℂ)) := by
        rw [Function.Periodic.qParam, Complex.ofReal_one, div_one, hcoe, ← Complex.exp_nat_mul,
          ← Complex.exp_add]
        congr 1; ring
      change _ = (p : ℂ)⁻¹ * (a m * Function.Periodic.qParam 1 _ ^ m)
      rw [hexp]; ring
    have htot := hasSum_sum hb_sum
    have hcomb : HasSum (fun m => (if p ∣ m then (1 : ℂ) else 0) * a m *
        Complex.exp (2 * π * Complex.I * (m : ℂ) * (τ : ℂ) / (p : ℂ)))
        (∑ b ∈ Finset.range p, ((f.1 : ℍ → ℂ) ∣[k] ((heckeMatB p hp.ne_zero b).map (Rat.castHom ℝ))) τ) := by
      refine htot.congr_fun fun m => ?_
      have hfac : (∑ b ∈ Finset.range p, ((p : ℂ)⁻¹ * a m *
          Complex.exp (2 * π * Complex.I * (m : ℂ) * (b : ℂ) / (p : ℂ))) *
          Complex.exp (2 * π * Complex.I * (m : ℂ) * (τ : ℂ) / (p : ℂ))) =
          ((p : ℂ)⁻¹ * ∑ b ∈ Finset.range p,
            Complex.exp (2 * π * Complex.I * (m : ℂ) * (b : ℂ) / (p : ℂ))) * a m *
          Complex.exp (2 * π * Complex.I * (m : ℂ) * (τ : ℂ) / (p : ℂ)) := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hfac, root_of_unity_avg hp m]
    have hinj : Function.Injective (fun m : ℕ => p * m) := mul_right_injective₀ hp.ne_zero
    have hsupp : ∀ m ∉ Set.range (fun k : ℕ => p * k),
        (if p ∣ m then (1 : ℂ) else 0) * a m *
          Complex.exp (2 * π * Complex.I * (m : ℂ) * (τ : ℂ) / (p : ℂ)) = 0 := by
      intro m hm
      have hndvd : ¬ p ∣ m := fun ⟨t, ht⟩ => hm ⟨t, ht.symm⟩
      simp [hndvd]
    have hcomp := (hinj.hasSum_iff hsupp).mpr hcomb
    refine hcomp.congr_fun fun m => ?_
    simp only [Function.comp_apply, dvd_mul_right, ↓reduceIte, one_mul, smul_eq_mul,
      Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul, Nat.cast_mul]
    congr 2; field_simp [hpC]
  -- Part 2: `β_∞` term gives `∑ m, (if p ∣ m then χ(p) p^(k-1) a(m/p) else 0) * q^m`.
  have hInf : HasSum (fun m => (if p ∣ m then χ (p : ZMod q) * (p : ℂ) ^ (k - 1) * a (m / p) else 0) •
      Function.Periodic.qParam 1 τ ^ m)
      ((χ (p : ZMod q) • ((f.1 : ℍ → ℂ) ∣[k] ((heckeMatInf p hp.ne_zero).map (Rat.castHom ℝ)))) τ) := by
    have hq := (ModularForm.hasSum_qExpansion f.1 one_pos (one_mem_strictPeriods_gamma1 q)
      (((heckeMatInf p hp.ne_zero).map (Rat.castHom ℝ)) • τ)).mul_left
      (χ (p : ZMod q) * (p : ℂ) ^ (k - 1))
    have hcoe : ((((heckeMatInf p hp.ne_zero).map (Rat.castHom ℝ)) • τ : ℍ) : ℂ) = (p : ℂ) * (τ : ℂ) := by
      simpa [heckeMatInf] using upperTriGL_smul_coe hp.ne_zero one_ne_zero 0 τ
    have hinj : Function.Injective (fun m : ℕ => p * m) := mul_right_injective₀ hp.ne_zero
    have hsupp : ∀ m ∉ Set.range (fun k : ℕ => p * k),
        (if p ∣ m then χ (p : ZMod q) * (p : ℂ) ^ (k - 1) * a (m / p) else 0) •
          Function.Periodic.qParam 1 τ ^ m = 0 := by
      intro m hm
      have hndvd : ¬ p ∣ m := fun ⟨t, ht⟩ => hm ⟨t, ht.symm⟩
      simp [hndvd]
    rw [Pi.smul_apply, smul_eq_mul, slash_heckeMatInf, ← mul_assoc]
    refine (hinj.hasSum_iff hsupp).mp (hq.congr_fun fun m => ?_)
    have hexp : Function.Periodic.qParam 1 (((heckeMatInf p hp.ne_zero).map (Rat.castHom ℝ)) • τ : ℍ) ^ m =
        Function.Periodic.qParam 1 τ ^ (p * m) := by
      rw [Function.Periodic.qParam, Function.Periodic.qParam, Complex.ofReal_one, div_one, div_one,
        hcoe, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Nat.cast_mul]
      congr 1; ring
    simp only [Function.comp_apply, dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left _ hp.pos,
      smul_eq_mul]
    change _ = (χ (p : ZMod q) * (p : ℂ) ^ (k - 1)) * (a m * Function.Periodic.qParam 1 _ ^ m)
    rw [hexp]; ring
  have hadd := hB.add hInf
  have hval : (heckePrimeOpChi q k χ p hp f).1 τ =
      (∑ b ∈ Finset.range p, ((f.1 : ℍ → ℂ) ∣[k] ((heckeMatB p hp.ne_zero b).map (Rat.castHom ℝ))) τ) +
        (χ (p : ZMod q) • ((f.1 : ℍ → ℂ) ∣[k] ((heckeMatInf p hp.ne_zero).map (Rat.castHom ℝ)))) τ := by
    change (heckePrimeFun q k χ p hp f.1) τ = _
    simp [heckePrimeFun]
  rw [hval]
  refine hadd.congr_fun fun m => ?_
  simp only [c, add_smul]

/-- **Exact `q`-Expansion Formula for `heckePrimeOpGamma0` (`T_p` / `U_p`):**
- When `p ∤ q`: `a_n(T_p f) = a_{pn}(f) + 1_{p ∣ n} p^(k - 1) a_{n/p}(f)`.
- When `p ∣ q`: `a_n(U_p f) = a_{pn}(f)`. -/
theorem coeff_heckePrimeOpGamma0 {q : ℕ} [NeZero q] {k : ℤ} {p : ℕ} (hp : p.Prime)
    (f : CuspForm (Gamma0 q) k) (n : ℕ) :
    RamanujanPeterssonGeneral.coeff (heckePrimeOpGamma0 q k p hp f) n =
      RamanujanPeterssonGeneral.coeff f (p * n) +
        if p ∣ n then ((1 : DirichletCharacter ℂ q) (p : ZMod q)) * (p : ℂ) ^ (k - 1) *
          RamanujanPeterssonGeneral.coeff f (n / p) else 0 :=
  coeff_heckePrimeOpChi hp (gamma0EquivNebentypusOne q k f) n

theorem coeff_heckePrimeOpGamma0_of_not_dvd {q : ℕ} [NeZero q] {k : ℤ} {p : ℕ}
    (hp : p.Prime) (hpq : ¬ p ∣ q) (f : CuspForm (Gamma0 q) k) (n : ℕ) :
    RamanujanPeterssonGeneral.coeff (heckePrimeOpGamma0 q k p hp f) n =
      RamanujanPeterssonGeneral.coeff f (p * n) +
        if p ∣ n then (p : ℂ) ^ (k - 1) * RamanujanPeterssonGeneral.coeff f (n / p) else 0 := by
  have hunit : IsUnit (p : ZMod q) := (ZMod.isUnit_iff_coprime p q).mpr (hp.coprime_iff_not_dvd.mpr hpq)
  simpa [MulChar.one_apply hunit] using coeff_heckePrimeOpGamma0 hp f n

theorem coeff_heckePrimeOpGamma0_of_dvd {q : ℕ} [NeZero q] {k : ℤ} {p : ℕ}
    (hp : p.Prime) (hpq : p ∣ q) (f : CuspForm (Gamma0 q) k) (n : ℕ) :
    RamanujanPeterssonGeneral.coeff (heckePrimeOpGamma0 q k p hp f) n =
      RamanujanPeterssonGeneral.coeff f (p * n) := by
  have hnonunit : ¬ IsUnit (p : ZMod q) := by
    rw [ZMod.isUnit_iff_coprime]
    intro hcop
    exact hp.not_dvd_one (hcop.dvd_of_dvd_mul_left (dvd_mul_of_dvd_left hpq 1))
  simpa [MulChar.map_nonunit _ hnonunit] using coeff_heckePrimeOpGamma0 hp f n

/-- Two cusp forms on `Γ₁(q)` with identical `q`-expansion coefficients are equal. -/
theorem cuspForm_gamma1_ext_coeff {q : ℕ} {k : ℤ} {f g : CuspForm (Gamma1 q) k}
    (h : ∀ n : ℕ, RamanujanPeterssonNebentypus.coeff f n = RamanujanPeterssonNebentypus.coeff g n) :
    f = g := by
  ext τ
  have hf := ModularForm.hasSum_qExpansion f one_pos (one_mem_strictPeriods_gamma1 q) τ
  have hg := ModularForm.hasSum_qExpansion g one_pos (one_mem_strictPeriods_gamma1 q) τ
  exact hf.unique (hg.congr_fun fun m => by rw [show (qExpansion 1 g).coeff m = (qExpansion 1 f).coeff m from (h m).symm])

/-- Two cusp forms on `Γ₀(q)` with identical `q`-expansion coefficients are equal. -/
theorem cuspForm_gamma0_ext_coeff {q : ℕ} {k : ℤ} {f g : CuspForm (Gamma0 q) k}
    (h : ∀ n : ℕ, RamanujanPeterssonGeneral.coeff f n = RamanujanPeterssonGeneral.coeff g n) :
    f = g := by
  ext τ
  have hf := ModularForm.hasSum_qExpansion f one_pos (one_mem_strictPeriods_gamma0 q) τ
  have hg := ModularForm.hasSum_qExpansion g one_pos (one_mem_strictPeriods_gamma0 q) τ
  exact hf.unique (hg.congr_fun fun m => by rw [show (qExpansion 1 g).coeff m = (qExpansion 1 f).coeff m from (h m).symm])

/-- Compatibility with `RamanujanPeterssonGeneral.IsHeckeEigenformAt` (`p ∤ q`). -/
theorem heckePrimeOpGamma0_eq_smul_iff {q : ℕ} [NeZero q] {k : ℤ} {p : ℕ}
    (hp : p.Prime) (hpq : ¬ p ∣ q) (f : CuspForm (Gamma0 q) k) (c : ℂ) :
    heckePrimeOpGamma0 q k p hp f = c • f ↔
      RamanujanPeterssonGeneral.IsHeckeEigenformAt f p c := by
  have hsmul : ∀ n : ℕ, RamanujanPeterssonGeneral.coeff (c • f) n =
      c * RamanujanPeterssonGeneral.coeff f n := fun n => by
    unfold RamanujanPeterssonGeneral.coeff
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_gamma0 q),
      PowerSeries.coeff_smul, smul_eq_mul]
  constructor
  · intro heq n
    have hcoeff := congrArg (fun g => RamanujanPeterssonGeneral.coeff g n) heq
    rw [coeff_heckePrimeOpGamma0_of_not_dvd hp hpq, hsmul] at hcoeff
    exact hcoeff
  · intro heigen
    refine cuspForm_gamma0_ext_coeff fun n => ?_
    rw [coeff_heckePrimeOpGamma0_of_not_dvd hp hpq, hsmul, heigen n]

/-- Compatibility with `RamanujanPeterssonNebentypus.IsHeckeEigenformAt`. -/
theorem heckePrimeOpChi_eq_smul_iff {q : ℕ} [NeZero q] {k : ℤ} {χ : DirichletCharacter ℂ q}
    {p : ℕ} (hp : p.Prime) (f : nebentypusSubmodule q k χ) (c : ℂ) :
    heckePrimeOpChi q k χ p hp f = c • f ↔
      RamanujanPeterssonNebentypus.IsHeckeEigenformAt χ f.1 p c := by
  have hsmul : ∀ n : ℕ, RamanujanPeterssonNebentypus.coeff (c • f.1) n =
      c * RamanujanPeterssonNebentypus.coeff f.1 n := fun n => by
    unfold RamanujanPeterssonNebentypus.coeff
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_gamma1 q),
      PowerSeries.coeff_smul, smul_eq_mul]
  constructor
  · intro heq n
    have hcoeff := congrArg (fun g : nebentypusSubmodule q k χ =>
      RamanujanPeterssonNebentypus.coeff g.1 n) heq
    rw [coeff_heckePrimeOpChi hp] at hcoeff
    simpa [hsmul] using hcoeff
  · intro heigen
    apply Subtype.ext
    refine cuspForm_gamma1_ext_coeff fun n => ?_
    rw [coeff_heckePrimeOpChi hp, Submodule.coe_smul_of_tower, hsmul, heigen n]

/-- Concrete non-vacuity witness: `heckePrimeOpGamma0` at `p = 2` acts on `Δ ∈ S₁₂(Γ₀(1))`
with `a₁(T₂ Δ) = a₂(Δ)`. -/
example :
    RamanujanPeterssonGeneral.coeff
        (heckePrimeOpGamma0 1 12 2 Nat.prime_two
          FormalMath.ModularForms.discriminantGamma0) 1 =
      RamanujanPeterssonGeneral.coeff
        FormalMath.ModularForms.discriminantGamma0 2 := by
  simpa using coeff_heckePrimeOpGamma0_of_not_dvd Nat.prime_two (by decide : ¬ 2 ∣ 1)
    FormalMath.ModularForms.discriminantGamma0 1

end Foundations.LibGL2
