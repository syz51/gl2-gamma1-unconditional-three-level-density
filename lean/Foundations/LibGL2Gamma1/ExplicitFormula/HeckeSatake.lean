/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Foundations.LibGL2Gamma1.ExplicitFormula.FrickeAndFE

set_option autoImplicit false

namespace Foundations.LibGL2Gamma1.ExplicitFormula

open Complex UpperHalfPlane ModularForm ModularGroup CongruenceSubgroup Filter Set
open FormalMath.ModularForms Foundations.LibGL2
open scoped MatrixGroups Modular ModularForm Real BigOperators ComplexConjugate

/-! ## 1. Normalized Nebentypus Hecke Eigenform & Newform Predicates -/

/-- A normalized (`a₁ = 1`) simultaneous eigenform of all prime Hecke operators `T_p` (`p ∤ q`)
and `U_p` (`p ∣ q`) in `nebentypusSubmodule q k χ`. -/
structure IsNebentypusHeckeEigenform (q : ℕ) [NeZero q] (k : ℤ) (χ : DirichletCharacter ℂ q)
    (f : nebentypusSubmodule q k χ) : Prop where
  coeff_one : RamanujanPeterssonNebentypus.coeff f.1 1 = 1
  hecke_eigen_all : ∀ (p : ℕ) (hp : p.Prime),
    ∃ c : ℂ, heckePrimeOpChi q k χ p hp f = c • f

/-- A normalized Hecke newform in `nebentypusSubmodule q k χ`: simultaneous `T_p`/`U_p` eigenform
satisfying the Fricke duality relation `W_q f = w_f • f̄` with `w_f ≠ 0`. -/
structure IsNebentypusHeckeNewform (q : ℕ) [NeZero q] (k : ℤ) (χ : DirichletCharacter ℂ q)
    (f : nebentypusSubmodule q k χ) : Prop extends IsNebentypusHeckeEigenform q k χ f where
  fricke_dual : ∃ w_f : ℂ, w_f ≠ 0 ∧
    frickeOpGamma1 q k f.1 = w_f • conjCuspFormGamma1 f.1

lemma IsNebentypusHeckeEigenform.ne_zero {q : ℕ} [NeZero q] {k : ℤ} {χ : DirichletCharacter ℂ q}
    {f : nebentypusSubmodule q k χ} (hf : IsNebentypusHeckeEigenform q k χ f) : f ≠ 0 := by
  intro h0
  have h1 : RamanujanPeterssonNebentypus.coeff f.1 1 = 0 := by
    rw [h0]; exact RamanujanPeterssonNebentypus.coeff_zero 1
  rw [hf.coeff_one] at h1; exact one_ne_zero h1

lemma IsNebentypusHeckeEigenform.coe_ne_zero {q : ℕ} [NeZero q] {k : ℤ} {χ : DirichletCharacter ℂ q}
    {f : nebentypusSubmodule q k χ} (hf : IsNebentypusHeckeEigenform q k χ f) : f.1 ≠ 0 :=
  fun h => hf.ne_zero (Subtype.ext h)

private lemma coeff_gamma1_smul {q : ℕ} {k : ℤ} (c : ℂ) (f : CuspForm (Gamma1 q) k) (n : ℕ) :
    RamanujanPeterssonNebentypus.coeff (c • f) n = c * RamanujanPeterssonNebentypus.coeff f n := by
  unfold RamanujanPeterssonNebentypus.coeff
  rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_gamma1 q),
    PowerSeries.coeff_smul, smul_eq_mul]

/-- The conjugate form `f̄ = conjNebentypus f ∈ S_k(Γ₁(q), χ⁻¹)` is automatically a normalized
Hecke eigenform for all primes `p`. -/
theorem IsNebentypusHeckeEigenform.conj {q : ℕ} [NeZero q] {k : ℤ} {χ : DirichletCharacter ℂ q}
    {f : nebentypusSubmodule q k χ} (hf : IsNebentypusHeckeEigenform q k χ f) :
    IsNebentypusHeckeEigenform q k χ⁻¹ (conjNebentypus f) where
  coeff_one := by
    change RamanujanPeterssonNebentypus.coeff (conjCuspFormGamma1 f.1) 1 = 1
    rw [coeff_conjCuspFormGamma1, hf.coeff_one, map_one]
  hecke_eigen_all p hp := by
    obtain ⟨c, hc⟩ := hf.hecke_eigen_all p hp
    refine ⟨conj c, Subtype.ext (cuspForm_gamma1_ext_coeff fun n => ?_)⟩
    rw [coeff_heckePrimeOpChi hp]
    change RamanujanPeterssonNebentypus.coeff (conjCuspFormGamma1 f.1) (p * n) +
        (if p ∣ n then χ⁻¹ (p : ZMod q) * (p : ℂ) ^ (k - 1) *
          RamanujanPeterssonNebentypus.coeff (conjCuspFormGamma1 f.1) (n / p) else 0) =
      RamanujanPeterssonNebentypus.coeff (conj c • conjCuspFormGamma1 f.1) n
    have hchi : χ⁻¹ (p : ZMod q) = conj (χ (p : ZMod q)) := by
      rw [← RCLike.star_def, MulChar.star_apply' χ]
    have h1 := congrArg (fun g : nebentypusSubmodule q k χ =>
      conj (RamanujanPeterssonNebentypus.coeff g.1 n)) hc
    rw [coeff_heckePrimeOpChi hp, Submodule.coe_smul_of_tower, coeff_gamma1_smul, map_mul,
      map_add] at h1
    rw [coeff_gamma1_smul, coeff_conjCuspFormGamma1, coeff_conjCuspFormGamma1,
      coeff_conjCuspFormGamma1, ← h1, hchi]
    congr 1
    split_ifs with hpn
    · rw [map_mul, map_mul, map_zpow₀, Complex.conj_natCast]
    · simp

/-! ## 2. Full Hecke Eigenvalues, Prime-Power Recursion & Coprime Multiplicativity -/

lemma normHeckeCoeffGamma1_one {q : ℕ} [NeZero q] {k : ℤ} {χ : DirichletCharacter ℂ q}
    {f : nebentypusSubmodule q k χ} (hf : IsNebentypusHeckeEigenform q k χ f) :
    normHeckeCoeffGamma1 f.1 1 = 1 := by
  unfold normHeckeCoeffGamma1; simp [hf.coeff_one]

lemma normHeckeCoeffGamma1_zero {q : ℕ} {k : ℤ} (f : CuspForm (Gamma1 q) k) :
    normHeckeCoeffGamma1 f 0 = 0 := by
  simp [normHeckeCoeffGamma1]

lemma heckePrimeOpChi_eigen_eq_coeff {q : ℕ} [NeZero q] {k : ℤ} {χ : DirichletCharacter ℂ q}
    {f : nebentypusSubmodule q k χ} (hf : IsNebentypusHeckeEigenform q k χ f)
    {p : ℕ} (hp : p.Prime) :
    heckePrimeOpChi q k χ p hp f = RamanujanPeterssonNebentypus.coeff f.1 p • f := by
  obtain ⟨c, hc⟩ := hf.hecke_eigen_all p hp
  have h1 := congrArg (fun g : nebentypusSubmodule q k χ => RamanujanPeterssonNebentypus.coeff g.1 1) hc
  rw [coeff_heckePrimeOpChi hp, mul_one, ite_eq_right_iff.mpr (fun h => absurd h hp.not_dvd_one),
    add_zero, Submodule.coe_smul_of_tower, coeff_gamma1_smul, hf.coeff_one, mul_one] at h1
  rwa [← h1] at hc

/-- Every `IsNebentypusHeckeEigenform` is an eigenform of `T_n` with eigenvalue `a_n(f)` for all `n ≥ 1`. -/
theorem heckeOpChi_eigen_all {q : ℕ} [NeZero q] {k : ℤ} {χ : DirichletCharacter ℂ q}
    {f : nebentypusSubmodule q k χ} (hf : IsNebentypusHeckeEigenform q k χ f)
    {n : ℕ} (hn : n ≠ 0) :
    heckeOpChi q k χ n f = RamanujanPeterssonNebentypus.coeff f.1 n • f := by
  have hex : ∃ c : ℂ, heckeOpChi q k χ n f = c • f := by
    induction n using Nat.recOnPosPrimePosCoprime with
    | zero => exact absurd rfl hn
    | one => exact ⟨1, by simp⟩
    | prime_pow p r hp _ =>
      clear hn
      suffices hpow : ∀ m : ℕ, ∃ c : ℂ, heckeOpChi q k χ (p ^ m) f = c • f from hpow r
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        match m with
        | 0 => exact ⟨1, by simp⟩
        | 1 =>
          rw [pow_one, heckeOpChi_prime hp]
          exact ⟨RamanujanPeterssonNebentypus.coeff f.1 p, heckePrimeOpChi_eigen_eq_coeff hf hp⟩
        | s + 2 =>
          obtain ⟨c1, hc1⟩ := ih (s + 1) (by omega)
          obtain ⟨c0, hc0⟩ := ih s (by omega)
          refine ⟨RamanujanPeterssonNebentypus.coeff f.1 p * c1 -
            χ (p : ZMod q) * (p : ℂ) ^ (k - 1) * c0, ?_⟩
          rw [heckeOpChi_prime_pow_succ hp s, LinearMap.sub_apply, mul_apply_eq_comp,
            LinearMap.smul_apply, hc1, hc0, map_smul, heckeOpChi_prime hp,
            heckePrimeOpChi_eigen_eq_coeff hf hp, smul_smul, smul_smul, sub_smul, mul_comm c1]
    | coprime a b ha hb hcop iha ihb =>
      obtain ⟨ca, hca⟩ := iha (by omega)
      obtain ⟨cb, hcb⟩ := ihb (by omega)
      refine ⟨ca * cb, ?_⟩
      rw [heckeOpChi_mul_coprime hcop, mul_apply_eq_comp, hcb, map_smul, hca, smul_smul, mul_comm]
  obtain ⟨c, hc⟩ := hex
  have h1 := congrArg (fun g : nebentypusSubmodule q k χ => RamanujanPeterssonNebentypus.coeff g.1 1) hc
  rw [coeff_one_heckeOpChi hn f, Submodule.coe_smul_of_tower, coeff_gamma1_smul, hf.coeff_one,
    mul_one] at h1
  rwa [← h1] at hc

/-- **Prime-Power Recursion for `normHeckeCoeffGamma1` (ALL primes `p`, both `p ∤ q` and `p ∣ q`):**
`λ_f(p^{r+2}) = λ_f(p) λ_f(p^{r+1}) - χ(p) λ_f(p^r)`. -/
theorem normHeckeCoeffGamma1_prime_pow_succ {q : ℕ} [NeZero q] {k : ℤ} {χ : DirichletCharacter ℂ q}
    {f : nebentypusSubmodule q k χ} (hf : IsNebentypusHeckeEigenform q k χ f)
    {p : ℕ} (hp : p.Prime) (r : ℕ) :
    normHeckeCoeffGamma1 f.1 (p ^ (r + 2)) =
      normHeckeCoeffGamma1 f.1 p * normHeckeCoeffGamma1 f.1 (p ^ (r + 1)) -
        χ (p : ZMod q) * normHeckeCoeffGamma1 f.1 (p ^ r) := by
  have hrec := congrArg (fun T => RamanujanPeterssonNebentypus.coeff (T f).1 1)
    (heckeOpChi_prime_pow_succ (q := q) (k := k) (χ := χ) hp r)
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
    heckeOpChi_eigen_all hf (pow_ne_zero (r + 1) hp.ne_zero),
    heckeOpChi_eigen_all hf (pow_ne_zero r hp.ne_zero), map_smul, heckeOpChi_prime hp,
    heckePrimeOpChi_eigen_eq_coeff hf hp, smul_smul] at hrec
  rw [coeff_one_heckeOpChi (pow_ne_zero (r + 2) hp.ne_zero) f, ← sub_smul,
    Submodule.coe_smul_of_tower, coeff_gamma1_smul, hf.coeff_one, mul_one] at hrec
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hpow : ∀ m : ℕ, (((p ^ m : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) =
      ((p : ℝ) ^ (((k : ℝ) - 1) / 2)) ^ m := fun m => by
    rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) m, ← Real.rpow_mul hp_pos.le,
      ← Real.rpow_natCast ((p : ℝ) ^ _) m, ← Real.rpow_mul hp_pos.le]; congr 1; ring
  have hpow2 : (((p : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) ^ 2 = (p : ℂ) ^ (k - 1) := by
    have hR2 : ((p : ℝ) ^ (((k : ℝ) - 1) / 2)) ^ 2 = (p : ℝ) ^ (k - 1) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hp_pos.le,
        show (((k : ℝ) - 1) / 2) * (2 : ℕ) = ((k - 1 : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast]
    simpa [Complex.ofReal_pow, Complex.ofReal_zpow, Complex.ofReal_natCast] using congrArg Complex.ofReal hR2
  set u : ℂ := (((p : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)
  have hu : u ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hp_pos _).ne'
  have hcast_m : ∀ m : ℕ, ((((p ^ m : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) = u ^ m := fun m => by
    rw [hpow m]; push_cast; rfl
  unfold normHeckeCoeffGamma1
  simp only [pow_ne_zero _ hp.ne_zero, hp.ne_zero, ↓reduceIte, hcast_m,
    show (((p : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) = u from rfl, hrec, ← hpow2]
  field_simp [hu]; ring

/-- **Full Coprime Multiplicativity (`λ_f(m * n) = λ_f(m) * λ_f(n)` for ALL coprime `m, n`):** -/
theorem normHeckeCoeffGamma1_mul_coprime {q : ℕ} [NeZero q] {k : ℤ} {χ : DirichletCharacter ℂ q}
    {f : nebentypusSubmodule q k χ} (hf : IsNebentypusHeckeEigenform q k χ f)
    {m n : ℕ} (hcop : Nat.Coprime m n) :
    normHeckeCoeffGamma1 f.1 (m * n) = normHeckeCoeffGamma1 f.1 m * normHeckeCoeffGamma1 f.1 n := by
  rcases eq_or_ne m 0 with rfl | hm; · simp [normHeckeCoeffGamma1]
  rcases eq_or_ne n 0 with rfl | hn; · simp [normHeckeCoeffGamma1]
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  have h1 := congrArg (fun g : nebentypusSubmodule q k χ => RamanujanPeterssonNebentypus.coeff g.1 n)
    (heckeOpChi_eigen_all hf hm)
  rw [coeff_heckeOpChi_of_coprime hm hcop f, Submodule.coe_smul_of_tower, coeff_gamma1_smul] at h1
  unfold normHeckeCoeffGamma1
  simp only [hmn, hm, hn, ↓reduceIte, h1, Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n), Complex.ofReal_mul]
  rw [div_mul_div_comm]

/-! ## 3. Elementary Zero-Deligne Supremum-Norm Hecke Bound & Satake Roots -/

/-- **Pure-Mathlib Zero-Deligne Prime Hecke Bound (`p ∤ q` and `p ∣ q`, arbitrary `q ≥ 1`):**
- If `p ∤ q`: `‖λ_f(p)‖ ≤ √p + (√p)⁻¹`.
- If `p ∣ q`: `‖λ_f(p)‖ ≤ √p`. -/
theorem norm_normHeckeCoeffGamma1_prime_le {q : ℕ} [NeZero q] {k : ℤ}
    {χ : DirichletCharacter ℂ q} {f : nebentypusSubmodule q k χ}
    (hf : IsNebentypusHeckeEigenform q k χ f) {p : ℕ} (hp : p.Prime) :
    ‖normHeckeCoeffGamma1 f.1 p‖ ≤
      if p ∣ q then Real.sqrt (p : ℝ) else Real.sqrt (p : ℝ) + (Real.sqrt (p : ℝ))⁻¹ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hTp := heckePrimeOpChi_eigen_eq_coeff hf hp
  set c : ℂ := RamanujanPeterssonNebentypus.coeff f.1 p
  let φ : ℍ → ℝ := fun τ => τ.im ^ ((k : ℝ) / 2) * ‖f.1 τ‖
  obtain ⟨B, hB⟩ := CuspFormClass.petersson_bounded_left k (Gamma1 q : Subgroup (GL (Fin 2) ℝ)) f.1 f.1
  have hbdd : BddAbove (Set.range φ) := by
    refine ⟨Real.sqrt (max B 0), ?_⟩
    rintro _ ⟨τ, rfl⟩
    have h1 : ‖f.1 τ‖ ^ 2 * τ.im ^ k ≤ max B 0 := by
      have h' := hB τ
      rw [petersson_self_eq_ofReal, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (zpow_nonneg τ.im_pos.le _))] at h'
      exact h'.trans (le_max_left _ _)
    have hsq : (φ τ) ^ 2 = ‖f.1 τ‖ ^ 2 * τ.im ^ k := by
      simp only [φ, mul_pow, ← Real.rpow_natCast (τ.im ^ ((k : ℝ) / 2)) 2, ← Real.rpow_mul τ.im_pos.le,
        show ((k : ℝ) / 2) * ((2 : ℕ) : ℝ) = (k : ℝ) by push_cast; ring, Real.rpow_intCast]; ring
    rw [← Real.sqrt_sq (by dsimp only [φ]; positivity : 0 ≤ φ τ), hsq]
    exact Real.sqrt_le_sqrt h1
  let M_f : ℝ := sSup (Set.range φ)
  have hM_ge : ∀ τ : ℍ, φ τ ≤ M_f := fun τ => le_csSup hbdd ⟨τ, rfl⟩
  have hM_pos : 0 < M_f := by
    have hex : ∃ τ : ℍ, f.1 τ ≠ 0 := by
      by_contra hall; push Not at hall; exact hf.coe_ne_zero (by ext τ; exact hall τ)
    obtain ⟨τ, hτ⟩ := hex
    exact lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos τ.im_pos _) (norm_pos_iff.mpr hτ)) (hM_ge τ)
  set D : ℝ := if p ∣ q then (p : ℝ) else (p : ℝ) + 1
  have hpt : ∀ τ : ℍ, ‖c‖ * φ τ ≤ D * (p : ℝ) ^ ((k : ℝ) / 2 - 1) * M_f := fun τ => by
    have hval := congrArg (fun g : nebentypusSubmodule q k χ => g.1 τ) hTp
    have hLHS : ‖c‖ * φ τ = τ.im ^ ((k : ℝ) / 2) * ‖(heckePrimeOpChi q k χ p hp f).1 τ‖ := by
      rw [hval]; simp only [φ, Submodule.coe_smul_of_tower, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, norm_mul]; ring
    rw [hLHS]
    have hfun : (heckePrimeOpChi q k χ p hp f).1 τ =
        (∑ b ∈ Finset.range p, (p : ℂ)⁻¹ * f.1 (((heckeMatB p hp.ne_zero b).map (Rat.castHom ℝ)) • τ)) +
          χ (p : ZMod q) * ((p : ℂ) ^ (k - 1) * f.1 (((heckeMatInf p hp.ne_zero).map (Rat.castHom ℝ)) • τ)) := by
      change (heckePrimeFun q k χ p hp f.1) τ = _
      simp only [heckePrimeFun, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        slash_heckeMatB, slash_heckeMatInf]
    rw [hfun]
    have hterm_b : ∀ b ∈ Finset.range p,
        τ.im ^ ((k : ℝ) / 2) * ‖(p : ℂ)⁻¹ * f.1 (((heckeMatB p hp.ne_zero b).map (Rat.castHom ℝ)) • τ)‖ ≤
          (p : ℝ) ^ ((k : ℝ) / 2 - 1) * M_f := fun b _ => by
      let w : ℍ := ((heckeMatB p hp.ne_zero b).map (Rat.castHom ℝ)) • τ
      have hw_im : w.im = τ.im / (p : ℝ) := by
        simpa [w, heckeMatB, Complex.div_ofReal_im] using congrArg Complex.im (upperTriGL_smul_coe one_ne_zero hp.ne_zero b τ)
      have h1 : τ.im ^ ((k : ℝ) / 2) * ((p : ℝ)⁻¹ * ‖f.1 w‖) = (p : ℝ) ^ ((k : ℝ) / 2 - 1) * φ w := by
        simp only [φ, hw_im, Real.div_rpow τ.im_pos.le hp_pos.le]
        have hcancel : (p : ℝ) ^ ((k : ℝ) / 2 - 1) / (p : ℝ) ^ ((k : ℝ) / 2) = (p : ℝ)⁻¹ := by
          rw [← Real.rpow_sub hp_pos, show ((k : ℝ) / 2 - 1) - (k : ℝ) / 2 = -1 by ring, Real.rpow_neg_one]
        rw [← hcancel]; ring
      rw [norm_mul, norm_inv, Complex.norm_natCast, h1]
      exact mul_le_mul_of_nonneg_left (hM_ge w) (Real.rpow_nonneg hp_pos.le _)
    have hterm_inf :
        τ.im ^ ((k : ℝ) / 2) * ‖χ (p : ZMod q) * ((p : ℂ) ^ (k - 1) *
            f.1 (((heckeMatInf p hp.ne_zero).map (Rat.castHom ℝ)) • τ))‖ ≤
          (if p ∣ q then (0 : ℝ) else 1) * (p : ℝ) ^ ((k : ℝ) / 2 - 1) * M_f := by
      by_cases hpq : p ∣ q
      · have hnu : ¬ IsUnit (p : ZMod q) := by
          rw [ZMod.isUnit_iff_coprime]; intro hcop
          exact hp.not_dvd_one (hcop.dvd_of_dvd_mul_left (dvd_mul_of_dvd_left hpq 1))
        simp [hpq, MulChar.map_nonunit χ hnu]
      · simp only [hpq, ↓reduceIte, one_mul]
        let w : ℍ := ((heckeMatInf p hp.ne_zero).map (Rat.castHom ℝ)) • τ
        have hw_im : w.im = (p : ℝ) * τ.im := by
          simpa [w, heckeMatInf] using congrArg Complex.im (upperTriGL_smul_coe hp.ne_zero one_ne_zero 0 τ)
        have hnorm_p : ‖(p : ℂ) ^ (k - 1)‖ = (p : ℝ) ^ ((k : ℝ) - 1) := by
          rw [norm_zpow, Complex.norm_natCast, ← Real.rpow_intCast]; congr 1; push_cast; ring
        have h1 : τ.im ^ ((k : ℝ) / 2) * ((p : ℝ) ^ ((k : ℝ) - 1) * ‖f.1 w‖) = (p : ℝ) ^ ((k : ℝ) / 2 - 1) * φ w := by
          simp only [φ, hw_im, Real.mul_rpow hp_pos.le τ.im_pos.le]
          have hadd : (p : ℝ) ^ ((k : ℝ) / 2 - 1) * (p : ℝ) ^ ((k : ℝ) / 2) = (p : ℝ) ^ ((k : ℝ) - 1) := by
            rw [← Real.rpow_add hp_pos]; congr 1; ring
          rw [← hadd]; ring
        rw [norm_mul, norm_mul, hnorm_p]
        calc τ.im ^ ((k : ℝ) / 2) * (‖χ (p : ZMod q)‖ * ((p : ℝ) ^ ((k : ℝ) - 1) * ‖f.1 w‖))
            ≤ τ.im ^ ((k : ℝ) / 2) * (1 * ((p : ℝ) ^ ((k : ℝ) - 1) * ‖f.1 w‖)) := by
              gcongr; exact χ.norm_le_one _
          _ = (p : ℝ) ^ ((k : ℝ) / 2 - 1) * φ w := by rw [one_mul, h1]
          _ ≤ (p : ℝ) ^ ((k : ℝ) / 2 - 1) * M_f := mul_le_mul_of_nonneg_left (hM_ge w) (Real.rpow_nonneg hp_pos.le _)
    calc τ.im ^ ((k : ℝ) / 2) * ‖_ + _‖
        ≤ τ.im ^ ((k : ℝ) / 2) * ((∑ b ∈ Finset.range p, ‖(p : ℂ)⁻¹ * f.1 _‖) +
            ‖χ (p : ZMod q) * ((p : ℂ) ^ (k - 1) * f.1 _)‖) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) le_rfl))
            (Real.rpow_nonneg τ.im_pos.le _)
      _ = (∑ b ∈ Finset.range p, τ.im ^ ((k : ℝ) / 2) * ‖(p : ℂ)⁻¹ * f.1 _‖) +
            τ.im ^ ((k : ℝ) / 2) * ‖χ (p : ZMod q) * ((p : ℂ) ^ (k - 1) * f.1 _)‖ := by
          rw [mul_add, Finset.mul_sum]
      _ ≤ (∑ _b ∈ Finset.range p, (p : ℝ) ^ ((k : ℝ) / 2 - 1) * M_f) +
            (if p ∣ q then (0 : ℝ) else 1) * (p : ℝ) ^ ((k : ℝ) / 2 - 1) * M_f :=
          add_le_add (Finset.sum_le_sum hterm_b) hterm_inf
      _ = D * (p : ℝ) ^ ((k : ℝ) / 2 - 1) * M_f := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; dsimp only [D]; split_ifs <;> ring
  have hc_le : ‖c‖ ≤ D * (p : ℝ) ^ ((k : ℝ) / 2 - 1) := by
    by_cases hc0 : ‖c‖ = 0
    · rw [hc0]; dsimp only [D]; split_ifs <;> positivity
    · have hc_pos : 0 < ‖c‖ := lt_of_le_of_ne (norm_nonneg c) (Ne.symm hc0)
      have hsup_le : M_f ≤ (D * (p : ℝ) ^ ((k : ℝ) / 2 - 1) * M_f) / ‖c‖ :=
        csSup_le (Set.range_nonempty φ) (by rintro _ ⟨τ, rfl⟩; exact (le_div_iff₀ hc_pos).mpr (by rw [mul_comm]; exact hpt τ))
      have hmul := (le_div_iff₀ hc_pos).mp hsup_le
      nlinarith
  unfold normHeckeCoeffGamma1
  rw [ite_eq_right_iff.mpr (fun h => absurd h hp.ne_zero), norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hp_pos.le _), div_le_iff₀ (Real.rpow_pos_of_pos hp_pos _)]
  calc ‖c‖ ≤ D * (p : ℝ) ^ ((k : ℝ) / 2 - 1) := hc_le
    _ = (if p ∣ q then Real.sqrt (p : ℝ) else Real.sqrt (p : ℝ) + (Real.sqrt (p : ℝ))⁻¹) *
          (p : ℝ) ^ (((k : ℝ) - 1) / 2) := by
        dsimp only [D]; split_ifs
        · rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp_pos,
            show (p : ℝ) * (p : ℝ) ^ ((k : ℝ) / 2 - 1) = (p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ ((k : ℝ) / 2 - 1) by simp,
            ← Real.rpow_add hp_pos]; congr 1; ring
        · have h1 : Real.sqrt (p : ℝ) + (Real.sqrt (p : ℝ))⁻¹ = ((p : ℝ) + 1) * (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hp_pos.le, add_mul,
              ← Real.rpow_one_add' hp_pos.le (by norm_num : (1 : ℝ) + -(1 / 2 : ℝ) ≠ 0), one_mul]; norm_num
          rw [h1, mul_assoc, ← Real.rpow_add hp_pos]; congr 2; ring

/-- Petersson adjointness eigenvalue relation (`p ∤ q`): `conj (λ_f(p)) = conj (χ p) * λ_f(p)`. -/
lemma conj_normHeckeCoeffGamma1_prime {q : ℕ} [NeZero q] {k : ℤ} {χ : DirichletCharacter ℂ q}
    {f : nebentypusSubmodule q k χ} (hf : IsNebentypusHeckeEigenform q k χ f)
    {p : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ q) :
    conj (normHeckeCoeffGamma1 f.1 p) = conj (χ (p : ZMod q)) * normHeckeCoeffGamma1 f.1 p := by
  have hadj := peterssonInnerNorm_heckePrimeOpChi hp hpq f f
  rw [heckePrimeOpChi_eigen_eq_coeff hf hp] at hadj
  have hL : peterssonInnerNorm (Gamma1 q) k (RamanujanPeterssonNebentypus.coeff f.1 p • f).1 f.1 =
      conj (RamanujanPeterssonNebentypus.coeff f.1 p) * peterssonInnerNorm (Gamma1 q) k f.1 f.1 :=
    peterssonInnerNorm_smul_left _ f.1 f.1
  have hR : peterssonInnerNorm (Gamma1 q) k f.1 (RamanujanPeterssonNebentypus.coeff f.1 p • f).1 =
      RamanujanPeterssonNebentypus.coeff f.1 p * peterssonInnerNorm (Gamma1 q) k f.1 f.1 :=
    peterssonInnerNorm_smul_right _ f.1 f.1
  rw [hL, hR, ← mul_assoc] at hadj
  have hfn : peterssonInnerNorm (Gamma1 q) k f.1 f.1 ≠ 0 := fun h0 =>
    hf.coe_ne_zero (peterssonInnerNorm_self_re_eq_zero f.1 (by rw [h0]; simp))
  have hc : conj (RamanujanPeterssonNebentypus.coeff f.1 p) =
      conj (χ (p : ZMod q)) * RamanujanPeterssonNebentypus.coeff f.1 p :=
    mul_right_cancel₀ hfn hadj
  unfold normHeckeCoeffGamma1
  simp only [hp.ne_zero, ↓reduceIte, map_div₀, Complex.conj_ofReal, hc, mul_div_assoc]

/-- **Zero-Deligne Twisted Satake Roots (`p ∤ q`):**
There exist `α, β ∈ ℂ` with `α + β = λ_f(p)`, `α * β = χ(p)`, `‖α‖ ≤ √p`, and `‖β‖ ≤ √p`. -/
theorem exists_satake_roots_zero_deligne {q : ℕ} [NeZero q] {k : ℤ}
    {χ : DirichletCharacter ℂ q} {f : nebentypusSubmodule q k χ}
    (hf : IsNebentypusHeckeEigenform q k χ f) {p : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ q) :
    ∃ α β : ℂ, α + β = normHeckeCoeffGamma1 f.1 p ∧ α * β = χ (p : ZMod q) ∧
      ‖α‖ ≤ Real.sqrt (p : ℝ) ∧ ‖β‖ ≤ Real.sqrt (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hsq_ge1 : 1 ≤ Real.sqrt (p : ℝ) := by rw [Real.one_le_sqrt]; exact_mod_cast hp.one_lt.le
  have hunit : IsUnit (p : ZMod q) := (ZMod.isUnit_iff_coprime p q).mpr (hp.coprime_iff_not_dvd.mpr hpq)
  set u : ℂ := χ (p : ZMod q)
  have hu_norm : ‖u‖ = 1 := by obtain ⟨v, hv⟩ := hunit; simp [u, ← hv, χ.unit_norm_eq_one v]
  set ζ : ℂ := Complex.exp (((u.arg / 2 : ℝ) : ℂ) * Complex.I)
  have hζ_norm : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hζ_ne : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ_norm; norm_num at hζ_norm
  have hζ_sq : ζ ^ 2 = u := by
    rw [sq, ← Complex.exp_add]
    have harg : ((u.arg / 2 : ℝ) : ℂ) * Complex.I + ((u.arg / 2 : ℝ) : ℂ) * Complex.I = (u.arg : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg]
    have := Complex.norm_mul_exp_arg_mul_I u
    rwa [hu_norm, Complex.ofReal_one, one_mul] at this
  have hζ_conj : conj ζ = ζ⁻¹ := by
    have hmul : ζ * conj ζ = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ_norm]; norm_num
    exact eq_inv_of_mul_eq_one_right hmul
  have hu_conj : conj (χ (p : ZMod q)) = ζ⁻¹ ^ 2 := by
    change conj u = _; rw [← hζ_sq, map_pow, hζ_conj]
  set z : ℂ := normHeckeCoeffGamma1 f.1 p / ζ
  have hz_conj : conj z = z := by
    simp only [z, map_div₀, conj_normHeckeCoeffGamma1_prime hf hp hpq, hζ_conj, hu_conj]
    field_simp [hζ_ne]
  set x : ℝ := z.re
  have hx_eq : (x : ℂ) = z := Complex.conj_eq_iff_re.mp hz_conj
  have hprime := norm_normHeckeCoeffGamma1_prime_le hf hp
  simp only [hpq, ↓reduceIte] at hprime
  have hx_le : |x| ≤ Real.sqrt (p : ℝ) + (Real.sqrt (p : ℝ))⁻¹ := by
    have hzn : ‖z‖ = ‖normHeckeCoeffGamma1 f.1 p‖ := by simp [z, hζ_norm]
    have hxnorm : |x| = ‖z‖ := by rw [← hx_eq, Complex.norm_real, Real.norm_eq_abs]
    rw [hxnorm, hzn]; exact hprime
  have hroots0 : ∃ α₀ β₀ : ℂ, α₀ + β₀ = z ∧ α₀ * β₀ = 1 ∧
      ‖α₀‖ ≤ Real.sqrt (p : ℝ) ∧ ‖β₀‖ ≤ Real.sqrt (p : ℝ) := by
    by_cases hx2 : |x| ≤ 2
    · have hd_nn : 0 ≤ 1 - (x / 2) ^ 2 := by
        have : x ^ 2 ≤ 4 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
        nlinarith
      let y : ℝ := Real.sqrt (1 - (x / 2) ^ 2)
      refine ⟨((x / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I, ((x / 2 : ℝ) : ℂ) - (y : ℂ) * Complex.I,
        by rw [← hx_eq]; push_cast; ring, ?_, ?_, ?_⟩
      · have hy2 : y ^ 2 = 1 - (x / 2) ^ 2 := Real.sq_sqrt hd_nn
        have hC : ((x / 2 : ℝ) : ℂ) ^ 2 + (y : ℂ) ^ 2 = 1 := by
          rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, hy2]; norm_num
        linear_combination hC - (y : ℂ) ^ 2 * Complex.I_sq
      · have hy2 : y ^ 2 = 1 - (x / 2) ^ 2 := Real.sq_sqrt hd_nn
        have hnsq : Complex.normSq (((x / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) = 1 := by
          rw [Complex.normSq_apply]; simp [← sq]; linarith
        rw [Complex.norm_def, hnsq, Real.sqrt_one]; exact hsq_ge1
      · have hy2 : y ^ 2 = 1 - (x / 2) ^ 2 := Real.sq_sqrt hd_nn
        have hnsq : Complex.normSq (((x / 2 : ℝ) : ℂ) - (y : ℂ) * Complex.I) = 1 := by
          rw [Complex.normSq_apply]; simp [← sq]; linarith
        rw [Complex.norm_def, hnsq, Real.sqrt_one]; exact hsq_ge1
    · push Not at hx2
      have hd_nn : 0 ≤ x ^ 2 - 4 := by rw [← sq_abs]; nlinarith
      let s : ℝ := Real.sqrt (x ^ 2 - 4)
      have hs_le : s ≤ Real.sqrt (p : ℝ) - (Real.sqrt (p : ℝ))⁻¹ := by
        have hsq_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
        have hdiff_nn : 0 ≤ Real.sqrt (p : ℝ) - (Real.sqrt (p : ℝ))⁻¹ := by
          have := inv_le_one_of_one_le₀ hsq_ge1; linarith
        rw [← Real.sqrt_sq hdiff_nn]; apply Real.sqrt_le_sqrt
        have hx2_le : x ^ 2 ≤ (Real.sqrt (p : ℝ) + (Real.sqrt (p : ℝ))⁻¹) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) hx_le 2
        have hident : (Real.sqrt (p : ℝ) + (Real.sqrt (p : ℝ))⁻¹) ^ 2 - 4 =
            (Real.sqrt (p : ℝ) - (Real.sqrt (p : ℝ))⁻¹) ^ 2 := by field_simp [hsq_pos.ne']; ring
        linarith
      refine ⟨(((x + s) / 2 : ℝ) : ℂ), (((x - s) / 2 : ℝ) : ℂ),
        by rw [← hx_eq]; push_cast; ring, ?_, ?_, ?_⟩
      · rw [← Complex.ofReal_mul]; norm_cast; have hs2 : s ^ 2 = x ^ 2 - 4 := Real.sq_sqrt hd_nn; linarith
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]
        have : |x + s| ≤ |x| + s := (abs_add_le x s).trans (by rw [abs_of_nonneg (Real.sqrt_nonneg _)])
        linarith
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]
        have : |x - s| ≤ |x| + s := (abs_sub x s).trans (by rw [abs_of_nonneg (Real.sqrt_nonneg _)])
        linarith
  obtain ⟨α₀, β₀, hsum, hprod, hα₀, hβ₀⟩ := hroots0
  refine ⟨ζ * α₀, ζ * β₀, ?_, ?_, by rw [norm_mul, hζ_norm, one_mul]; exact hα₀,
    by rw [norm_mul, hζ_norm, one_mul]; exact hβ₀⟩
  · rw [← mul_add, hsum]; simp only [z]; exact mul_div_cancel₀ _ hζ_ne
  · calc ζ * α₀ * (ζ * β₀) = ζ ^ 2 * (α₀ * β₀) := by ring
      _ = u := by rw [hζ_sq, hprod, mul_one]

/-! ## 4. Live Concrete Witness (`discriminantNebentypus`) -/

/-- Live `nebentypusSubmodule 1 12 1` element for Ramanujan's `Δ`. -/
noncomputable def discriminantNebentypus : nebentypusSubmodule 1 12 (1 : DirichletCharacter ℂ 1) :=
  ⟨discriminantGamma1, RamanujanPeterssonNebentypus.hasNebentypus_one_ofGamma0 discriminantGamma0⟩

theorem isNebentypusHeckeNewform_discriminantGamma1 :
    IsNebentypusHeckeNewform 1 12 (1 : DirichletCharacter ℂ 1) discriminantNebentypus where
  coeff_one := coeff_discriminantGamma0_one
  hecke_eigen_all p hp := by
    obtain ⟨c, hc⟩ := eq_smul_discriminantGamma1 (heckePrimeOpChi 1 12 1 p hp discriminantNebentypus).1
    exact ⟨c, Subtype.ext hc⟩
  fricke_dual := ⟨1, one_ne_zero, by
    change frickeOpGamma1 1 12 discriminantGamma1 = (1 : ℂ) • conjCuspFormGamma1 discriminantGamma1
    rw [one_smul, conjCuspFormGamma1_discriminantGamma1, frickeOpGamma1_discriminantGamma1]⟩

/-- Witness: Ramanujan's `Δ ∈ S₁₂(Γ₁(1), 1)` is a zero-Deligne `IsNebentypusHeckeNewform`
with twisted Satake roots `‖α₂‖, ‖β₂‖ ≤ √2` and `α₂ + β₂ = λ_Δ(2)`, `α₂ β₂ = 1`. -/
example :
    IsNebentypusHeckeNewform 1 12 1 discriminantNebentypus ∧
      ∃ α β : ℂ, α + β = normHeckeCoeffGamma1 discriminantGamma1 2 ∧ α * β = 1 ∧
        ‖α‖ ≤ Real.sqrt 2 ∧ ‖β‖ ≤ Real.sqrt 2 := by
  have hΔ := isNebentypusHeckeNewform_discriminantGamma1
  obtain ⟨α, β, hs, hp, hα, hβ⟩ := exists_satake_roots_zero_deligne
    hΔ.toIsNebentypusHeckeEigenform Nat.prime_two (by decide)
  exact ⟨hΔ, α, β, hs, by simpa using hp, by simpa using hα, by simpa using hβ⟩

end Foundations.LibGL2Gamma1.ExplicitFormula
