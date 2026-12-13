/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-GL2` :
Pure-Mathlib normalized Atkin–Lehner newform bundle `IsNormalizedNewform` (with live Ramanujan `Δ`
witness), unramified Hecke prime-power recursion `λ_f(p^{r+2}) = λ_f(p)λ_f(p^{r+1}) - λ_f(p^r)`,
full coprime multiplicativity, Chebyshev/Satake recurrences `gl2SatakePow` / `gl2ChebU`,
Deligne+Steinberg bounds (`‖λ_f(n)‖ ≤ τ(n)`, `‖Λ_f(n)‖ ≤ 2 Λ(n)`, `‖μ_f(n)‖ ≤ τ(n)`), and
exact prime/prime-square von Mangoldt evaluations.
-/
import Foundations.LibGL2.HarmonicOneLevel
import Foundations.LibGL2.LFunctionFE
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

set_option autoImplicit false

namespace Foundations.LibGL2

open Complex UpperHalfPlane ModularForm ModularGroup CongruenceSubgroup Filter Set
open FormalMath.ModularForms
open scoped BigOperators Real ArithmeticFunction MatrixGroups Modular ModularForm

/-! ## 1. Normalized Squarefree-Level Newform Bundle & Concrete `Δ` Witness -/

/-- Bundles the defining properties of a normalized Atkin–Lehner newform `f ∈ S_k^new(Γ₀(q))`. -/
structure IsNormalizedNewform (q : ℕ) [NeZero q] (k : ℤ) (f : CuspForm (Gamma0 q) k) : Prop where
  newform : f ∈ newSubspace q k
  coeff_one : RamanujanPeterssonGeneral.coeff f 1 = 1
  hecke_eigen : ∀ p : ℕ, p.Prime → ¬ p ∣ q →
    ∃ c : ℂ, RamanujanPeterssonGeneral.IsHeckeEigenformAt f p c
  al_eigen : ∀ (p : ℕ) (hp : p.Prime) (hdvd : p ∣ q) (hcop : Nat.Coprime p (q / p)),
    ∃ εp : ℂ, (εp = 1 ∨ εp = -1) ∧ atkinLehnerOp q p k hp hdvd hcop f = εp • f

lemma IsNormalizedNewform.ne_zero {q : ℕ} [NeZero q] {k : ℤ} {f : CuspForm (Gamma0 q) k}
    (hf : IsNormalizedNewform q k f) : f ≠ 0 := by
  intro h0
  have h1 : RamanujanPeterssonGeneral.coeff f 1 = 0 := by
    rw [h0]; exact map_zero (coeffGamma0LinearMap q k 1)
  rw [hf.coeff_one] at h1
  exact one_ne_zero h1

private lemma gamma0_one_eq_SL_m4 :
    (Gamma0 1 : Subgroup (GL (Fin 2) ℝ)) =
      (Matrix.SpecialLinearGroup.mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ).range := by
  ext g; simp only [Subgroup.mem_map, MonoidHom.mem_range]; constructor
  · rintro ⟨γ, _, rfl⟩; exact ⟨γ, rfl⟩
  · rintro ⟨γ, rfl⟩; exact ⟨γ, by rw [Gamma0_mem]; exact Subsingleton.elim _ _, rfl⟩

private def gamma0OneToSL {k : ℤ} (f : CuspForm (Gamma0 1) k) :
    CuspForm (Matrix.SpecialLinearGroup.mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ).range k where
  toFun := f
  slash_action_eq' g hg := f.slash_action_eq' g (by rw [gamma0_one_eq_SL_m4]; exact hg)
  holo' := f.holo'
  zero_at_cusps' {c} hc γ hγ := f.zero_at_cusps' (by rwa [gamma0_one_eq_SL_m4]) γ hγ

/-- Every `f ∈ S₁₂(Γ₀(1))` is a scalar multiple of Ramanujan's `Δ`. -/
lemma eq_smul_discriminantGamma0 (f : CuspForm (Gamma0 1) 12) :
    ∃ c : ℂ, f = c • discriminantGamma0 := by
  obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const
    (CuspForm.discriminantEquiv (gamma0OneToSL f))
  refine ⟨c, ?_⟩
  ext z
  have hz := congrFun hc z
  change f z / ModularForm.discriminant z = c at hz
  have hmul := (div_eq_iff (ModularForm.discriminant_ne_zero z)).mp hz
  change f z = c * ModularForm.discriminant z
  rw [hmul, mul_comm]

/-- Concrete live witness: Ramanujan's `Δ ∈ S₁₂(Γ₀(1))` satisfies `IsNormalizedNewform 1 12 Δ`. -/
theorem isNormalizedNewform_discriminantGamma0 :
    IsNormalizedNewform 1 12 discriminantGamma0 where
  newform := by rw [newSubspace_one_eq_top]; trivial
  coeff_one := coeff_discriminantGamma0_one
  hecke_eigen p hp hp1 := by
    obtain ⟨c, hc⟩ := eq_smul_discriminantGamma0 (heckePrimeOpGamma0 1 12 p hp discriminantGamma0)
    exact ⟨c, (heckePrimeOpGamma0_eq_smul_iff hp hp1 discriminantGamma0 c).mp hc⟩
  al_eigen p hp hdvd _ := absurd (Nat.dvd_one.mp hdvd) hp.ne_one

/-- Concrete Fricke witness: `W₁ Δ = Δ` on `S₁₂(Γ₀(1))`. -/
theorem frickeOp_discriminantGamma0 :
    frickeOp 1 12 discriminantGamma0 = discriminantGamma0 := by
  obtain ⟨c, hc⟩ := eq_smul_discriminantGamma0 (frickeOp 1 12 discriminantGamma0)
  have hval := frickeOp_imag_axis 1 12 discriminantGamma0 zero_lt_one
  have h1 : (1 : ℝ)⁻¹ / Real.sqrt (1 : ℕ) = 1 := by simp
  have h2 : (1 : ℝ) / Real.sqrt (1 : ℕ) = 1 := by simp
  rw [h1, h2, hc] at hval
  simp only [Complex.ofReal_one, one_zpow, mul_one,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hval
  have hI12 : (Complex.I : ℂ) ^ (12 : ℤ) = 1 := by
    rw [show (12 : ℤ) = 4 * 3 by norm_num, zpow_mul]; simp
  rw [hI12, one_mul] at hval
  have hne : discriminantGamma0 (UpperHalfPlane.ofComplex Complex.I) ≠ 0 := by
    change ModularForm.discriminant _ ≠ 0
    exact ModularForm.discriminant_ne_zero _
  have hc1 : c = 1 := by
    have hmul : c * discriminantGamma0 (UpperHalfPlane.ofComplex Complex.I) =
        1 * discriminantGamma0 (UpperHalfPlane.ofComplex Complex.I) := by
      rw [one_mul]; exact hval.symm
    exact mul_right_cancel₀ hne hmul
  rw [hc, hc1, one_smul]

/-! ## 2. Hecke Prime-Power Recursion & Full Coprime Multiplicativity -/

lemma normHeckeCoeff_one {q : ℕ} [NeZero q] {k : ℤ} {f : CuspForm (Gamma0 q) k}
    (hf : IsNormalizedNewform q k f) : normHeckeCoeff f 1 = 1 := by
  unfold normHeckeCoeff
  simp [hf.coeff_one]

lemma normHeckeCoeff_zero {q : ℕ} {k : ℤ} (f : CuspForm (Gamma0 q) k) :
    normHeckeCoeff f 0 = 0 := by
  simp [normHeckeCoeff]

/-- Unramified Hecke prime-power recursion:
`λ_f(p^(r+2)) = λ_f(p) λ_f(p^(r+1)) - λ_f(p^r)` for every `p ∤ q` and `r : ℕ`. -/
theorem normHeckeCoeff_prime_pow_succ {q : ℕ} [NeZero q] {k : ℤ}
    {f : CuspForm (Gamma0 q) k} (hf : IsNormalizedNewform q k f)
    {p : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ q) (r : ℕ) :
    normHeckeCoeff f (p ^ (r + 2)) =
      normHeckeCoeff f p * normHeckeCoeff f (p ^ (r + 1)) - normHeckeCoeff f (p ^ r) := by
  obtain ⟨cp, hcp⟩ := hf.hecke_eigen p hp hpq
  have hTp : heckeOpGamma0 q k p f = cp • f := by
    rw [heckeOpGamma0_prime hp, heckePrimeOpGamma0_eq_smul_iff hp hpq]; exact hcp
  have hcp_eq : cp = RamanujanPeterssonGeneral.coeff f p := by
    have h := congrArg (fun g => RamanujanPeterssonGeneral.coeff g 1) hTp
    have hL : RamanujanPeterssonGeneral.coeff (heckeOpGamma0 q k p f) 1 =
        RamanujanPeterssonGeneral.coeff f p :=
      coeff_one_heckeOpChi hp.ne_zero (gamma0EquivNebentypusOne q k f)
    have hR : RamanujanPeterssonGeneral.coeff (cp • f) 1 = cp * RamanujanPeterssonGeneral.coeff f 1 := by
      change coeffGamma0LinearMap q k 1 (cp • f) = _
      rw [map_smul, smul_eq_mul]; rfl
    rw [hL, hR, hf.coeff_one, mul_one] at h; exact h.symm
  have hp_unit : IsUnit (p : ZMod q) :=
    (ZMod.isUnit_iff_coprime p q).mpr (hp.coprime_iff_not_dvd.mpr hpq)
  have hchi_p : (1 : DirichletCharacter ℂ q) (p : ZMod q) = 1 := MulChar.one_apply hp_unit
  have hTpm : ∀ m : ℕ, heckeOpGamma0 q k (p ^ m) f = RamanujanPeterssonGeneral.coeff f (p ^ m) • f := by
    intro m
    have hex : ∃ c : ℂ, heckeOpGamma0 q k (p ^ m) f = c • f := by
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        match m with
        | 0 => exact ⟨1, by simp [heckeOpGamma0]⟩
        | 1 => exact ⟨cp, by simpa using hTp⟩
        | s + 2 =>
          obtain ⟨c1, hc1⟩ := ih (s + 1) (by omega)
          obtain ⟨c0, hc0⟩ := ih s (by omega)
          refine ⟨cp * c1 - ((p : ℂ) ^ (k - 1)) * c0, ?_⟩
          rw [heckeOpGamma0_prime_pow_succ hp s]
          simp only [hchi_p, one_mul, LinearMap.sub_apply, mul_apply_eq_comp,
            LinearMap.smul_apply, hc1, hc0, map_smul, hTp, smul_smul, sub_smul, mul_comm c1 cp]
    obtain ⟨c, hc⟩ := hex
    have h1 := congrArg (fun g => RamanujanPeterssonGeneral.coeff g 1) hc
    have hL : RamanujanPeterssonGeneral.coeff (heckeOpGamma0 q k (p ^ m) f) 1 =
        RamanujanPeterssonGeneral.coeff f (p ^ m) :=
      coeff_one_heckeOpChi (pow_ne_zero m hp.ne_zero) (gamma0EquivNebentypusOne q k f)
    have hR : RamanujanPeterssonGeneral.coeff (c • f) 1 = c * RamanujanPeterssonGeneral.coeff f 1 := by
      change coeffGamma0LinearMap q k 1 (c • f) = _
      rw [map_smul, smul_eq_mul]; rfl
    rw [hL, hR, hf.coeff_one, mul_one] at h1
    rwa [← h1] at hc
  have hrec := congrArg (fun T => RamanujanPeterssonGeneral.coeff (T f) 1)
    (heckeOpGamma0_prime_pow_succ (q := q) (k := k) hp r)
  simp only [hchi_p, one_mul, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
    hTpm (r + 1), hTpm r, map_smul, hTp, smul_smul] at hrec
  have hL : RamanujanPeterssonGeneral.coeff (heckeOpGamma0 q k (p ^ (r + 2)) f) 1 =
      RamanujanPeterssonGeneral.coeff f (p ^ (r + 2)) :=
    coeff_one_heckeOpChi (pow_ne_zero _ hp.ne_zero) (gamma0EquivNebentypusOne q k f)
  have hR : RamanujanPeterssonGeneral.coeff
      ((RamanujanPeterssonGeneral.coeff f (p ^ (r + 1)) * cp -
        (p : ℂ) ^ (k - 1) * RamanujanPeterssonGeneral.coeff f (p ^ r)) • f) 1 =
      (RamanujanPeterssonGeneral.coeff f (p ^ (r + 1)) * cp -
        (p : ℂ) ^ (k - 1) * RamanujanPeterssonGeneral.coeff f (p ^ r)) *
        RamanujanPeterssonGeneral.coeff f 1 := by
    change coeffGamma0LinearMap q k 1 _ = _
    rw [map_smul, smul_eq_mul]; rfl
  have hrec' : RamanujanPeterssonGeneral.coeff f (p ^ (r + 2)) =
      RamanujanPeterssonGeneral.coeff f (p ^ (r + 1)) * RamanujanPeterssonGeneral.coeff f p -
        (p : ℂ) ^ (k - 1) * RamanujanPeterssonGeneral.coeff f (p ^ r) := by
    have h := hrec
    rw [hL, ← sub_smul, hR, hf.coeff_one, mul_one, hcp_eq] at h
    exact h
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hpow : ∀ m : ℕ, (((p ^ m : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) =
      ((p : ℝ) ^ (((k : ℝ) - 1) / 2)) ^ m := fun m => by
    rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) m, ← Real.rpow_mul hp_pos.le,
      ← Real.rpow_natCast ((p : ℝ) ^ _) m, ← Real.rpow_mul hp_pos.le]
    congr 1; ring
  have hpow2 : (((p : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) ^ 2 = (p : ℂ) ^ (k - 1) := by
    have hR2 : ((p : ℝ) ^ (((k : ℝ) - 1) / 2)) ^ 2 = (p : ℝ) ^ (k - 1) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hp_pos.le]
      have hexp : (((k : ℝ) - 1) / 2) * (2 : ℕ) = ((k - 1 : ℤ) : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_intCast]
    have hC := congrArg Complex.ofReal hR2
    simpa [Complex.ofReal_pow, Complex.ofReal_zpow, Complex.ofReal_natCast] using hC
  set u : ℂ := (((p : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)
  have hu : u ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hp_pos _).ne'
  have hcast_m : ∀ m : ℕ, ((((p ^ m : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) = u ^ m := fun m => by
    rw [hpow m]; push_cast; rfl
  have hu_def : (((p : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) = u := rfl
  unfold normHeckeCoeff
  simp only [pow_ne_zero _ hp.ne_zero, hp.ne_zero, ↓reduceIte, hcast_m, hu_def, hrec', ← hpow2]
  field_simp [hu]
  ring

/-- Ramified Steinberg complete multiplicativity on prime powers (`p ∣ q`, squarefree `q`). -/
theorem normHeckeCoeff_prime_pow_ramified {q : ℕ} [NeZero q] (hsqf : Squarefree q) {k : ℤ}
    {f : CuspForm (Gamma0 q) k} (hf : IsNormalizedNewform q k f)
    {p : ℕ} (hp : p.Prime) (hpq : p ∣ q) (r : ℕ) :
    normHeckeCoeff f (p ^ r) = normHeckeCoeff f p ^ r := by
  have hcop : Nat.Coprime p (q / p) := by
    rw [hp.coprime_iff_not_dvd]; intro hd
    obtain ⟨t, ht⟩ := hd
    exact hp.not_isUnit (hsqf p ⟨t, by rw [← Nat.mul_div_cancel' hpq, ht]; ring⟩)
  obtain ⟨εp, hε, heig⟩ := hf.al_eigen p hp hpq hcop
  induction r with
  | zero => simp [normHeckeCoeff_one hf]
  | succ r ih =>
    rw [pow_succ', pow_succ', steinberg_normHeckeCoeff_mul_prime hp hpq hcop hf.newform hf.coeff_one hε heig, ih]

/-- **Full Coprime Multiplicativity for Squarefree-Level Newforms:**
`λ_f(m * n) = λ_f(m) * λ_f(n)` for ALL coprime `m, n : ℕ`. -/
theorem normHeckeCoeff_mul_coprime_all {q : ℕ} [NeZero q] (hsqf : Squarefree q) {k : ℤ}
    {f : CuspForm (Gamma0 q) k} (hf : IsNormalizedNewform q k f)
    {m n : ℕ} (hmn : Nat.Coprime m n) :
    normHeckeCoeff f (m * n) = normHeckeCoeff f m * normHeckeCoeff f n := by
  induction m using Nat.strong_induction_on generalizing n with
  | ind m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · simp [normHeckeCoeff]
    by_cases hmq : Nat.Coprime m q
    · exact normHeckeCoeff_mul_of_coprime hf.coeff_one hf.hecke_eigen hmq hmn
    · have hgcd : Nat.gcd m q ≠ 1 := hmq
      set p := (Nat.gcd m q).minFac
      have hp : p.Prime := Nat.minFac_prime hgcd
      have hpdvd_g : p ∣ Nat.gcd m q := Nat.minFac_dvd _
      have hpm : p ∣ m := hpdvd_g.trans (Nat.gcd_dvd_left m q)
      have hpq : p ∣ q := hpdvd_g.trans (Nat.gcd_dvd_right m q)
      have hcop_q : Nat.Coprime p (q / p) := by
        rw [hp.coprime_iff_not_dvd]; intro hd
        obtain ⟨t, ht⟩ := hd
        exact hp.not_isUnit (hsqf p ⟨t, by rw [← Nat.mul_div_cancel' hpq, ht]; ring⟩)
      obtain ⟨εp, hε, heig⟩ := hf.al_eigen p hp hpq hcop_q
      obtain ⟨m', hm_eq⟩ := hpm
      have hm'0 : m' ≠ 0 := right_ne_zero_of_mul (hm_eq ▸ hm)
      have hlt : m' < m := by rw [hm_eq]; exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm'0) hp.one_lt
      have hm'n : Nat.Coprime m' n := (hm_eq ▸ hmn).coprime_dvd_left (dvd_mul_left m' p)
      rw [hm_eq, mul_assoc,
        steinberg_normHeckeCoeff_mul_prime hp hpq hcop_q hf.newform hf.coeff_one hε heig (m' * n),
        steinberg_normHeckeCoeff_mul_prime hp hpq hcop_q hf.newform hf.coeff_one hε heig m',
        ih m' hlt hm'n, mul_assoc]

/-! ## 3. Chebyshev/Satake Recurrences & Deligne+Steinberg Pointwise Bounds -/

/-- Chebyshev `2 T_r(lam / 2)` Satake power sum `α^r + β^r`:
`c_0 = 2, c_1 = lam, c_{r+2} = lam · c_{r+1} - c_r`. -/
def gl2SatakePow (lam : ℂ) : ℕ → ℂ
  | 0 => 2
  | 1 => lam
  | r + 2 => lam * gl2SatakePow lam (r + 1) - gl2SatakePow lam r

/-- Chebyshev `U_r(lam / 2)`: `u_0 = 1, u_1 = lam, u_{r+2} = lam · u_{r+1} - u_r`. -/
def gl2ChebU (lam : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => lam
  | r + 2 => lam * gl2ChebU lam (r + 1) - gl2ChebU lam r

lemma normHeckeCoeff_prime_pow_eq_chebU {q : ℕ} [NeZero q] {k : ℤ}
    {f : CuspForm (Gamma0 q) k} (hf : IsNormalizedNewform q k f)
    {p : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ q) (r : ℕ) :
    normHeckeCoeff f (p ^ r) = gl2ChebU (normHeckeCoeff f p) r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    match r with
    | 0 => simp [gl2ChebU, normHeckeCoeff_one hf]
    | 1 => simp [gl2ChebU]
    | s + 2 =>
      rw [normHeckeCoeff_prime_pow_succ hf hp hpq s, gl2ChebU, ih (s + 1) (by omega), ih s (by omega)]

/-- Exact trigonometric formula `gl2SatakePow (2 cos θ) r = 2 cos (r θ)`. -/
theorem gl2SatakePow_two_cos (θ : ℝ) (r : ℕ) :
    gl2SatakePow ((2 * Real.cos θ : ℝ) : ℂ) r = ((2 * Real.cos (r * θ) : ℝ) : ℂ) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    match r with
    | 0 => simp [gl2SatakePow]
    | 1 => simp [gl2SatakePow]
    | s + 2 =>
      rw [gl2SatakePow, ih (s + 1) (by omega), ih s (by omega)]
      have hR : 2 * Real.cos θ * (2 * Real.cos (((s + 1 : ℕ) : ℝ) * θ)) -
          2 * Real.cos ((s : ℝ) * θ) = 2 * Real.cos (((s + 2 : ℕ) : ℝ) * θ) := by
        have h1 : (((s + 2 : ℕ) : ℝ) * θ) = (((s + 1 : ℕ) : ℝ) * θ) + θ := by push_cast; ring
        have h2 : ((s : ℝ) * θ) = (((s + 1 : ℕ) : ℝ) * θ) - θ := by push_cast; ring
        rw [h1, h2, Real.cos_add, Real.cos_sub]; ring
      exact_mod_cast hR

private noncomputable def chebExpTerm (θ : ℝ) (n j : ℕ) : ℂ :=
  Complex.exp ((((n : ℝ) - 2 * (j : ℝ)) * θ : ℝ) * Complex.I)

/-- Exact exponential-sum formula `gl2ChebU (2 cos θ) r = ∑_{j=0}^r exp(i (r - 2j) θ)`. -/
theorem gl2ChebU_two_cos (θ : ℝ) (r : ℕ) :
    gl2ChebU ((2 * Real.cos θ : ℝ) : ℂ) r =
      ∑ j ∈ Finset.range (r + 1), Complex.exp ((((r : ℝ) - 2 * (j : ℝ)) * θ : ℝ) * Complex.I) := by
  change gl2ChebU ((2 * Real.cos θ : ℝ) : ℂ) r = ∑ j ∈ Finset.range (r + 1), chebExpTerm θ r j
  have h2cos : ((2 * Real.cos θ : ℝ) : ℂ) = Complex.exp ((θ : ℂ) * Complex.I) +
      Complex.exp (-(θ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, show -(θ : ℂ) * Complex.I = ((-(θ : ℝ) : ℝ) : ℂ) * Complex.I by simp,
      Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    push_cast; ring
  have hstep_pos : ∀ n j : ℕ, Complex.exp ((θ : ℂ) * Complex.I) * chebExpTerm θ (n + 1) j =
      chebExpTerm θ (n + 2) j := fun n j => by
    unfold chebExpTerm
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hstep_neg : ∀ n j : ℕ, Complex.exp (-(θ : ℂ) * Complex.I) * chebExpTerm θ (n + 1) j =
      chebExpTerm θ n j := fun n j => by
    unfold chebExpTerm
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hstep_last : ∀ n : ℕ, Complex.exp (-(θ : ℂ) * Complex.I) * chebExpTerm θ (n + 1) (n + 1) =
      chebExpTerm θ (n + 2) (n + 2) := fun n => by
    unfold chebExpTerm
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    match r with
    | 0 => simp [gl2ChebU, chebExpTerm]
    | 1 =>
      rw [gl2ChebU, h2cos, Finset.sum_range_succ, Finset.sum_range_one]
      have h0 : chebExpTerm θ 1 0 = Complex.exp ((θ : ℂ) * Complex.I) := by simp [chebExpTerm]
      have h1 : chebExpTerm θ 1 1 = Complex.exp (-(θ : ℂ) * Complex.I) := by
        simp only [chebExpTerm, Nat.cast_one, show ((1 : ℝ) - 2 * 1) * θ = -θ by ring,
          Complex.ofReal_neg, neg_mul]
      rw [h0, h1]
    | s + 2 =>
      rw [gl2ChebU, ih (s + 1) (by omega), ih s (by omega), h2cos]
      have hplus : ∑ j ∈ Finset.range (s + 2), Complex.exp ((θ : ℂ) * Complex.I) * chebExpTerm θ (s + 1) j =
          ∑ j ∈ Finset.range (s + 2), chebExpTerm θ (s + 2) j :=
        Finset.sum_congr rfl fun j _ => hstep_pos s j
      have hminus : ∑ j ∈ Finset.range (s + 2), Complex.exp (-(θ : ℂ) * Complex.I) * chebExpTerm θ (s + 1) j =
          (∑ j ∈ Finset.range (s + 1), chebExpTerm θ s j) + chebExpTerm θ (s + 2) (s + 2) := by
        rw [Finset.sum_range_succ, hstep_last s]
        exact congrArg (· + chebExpTerm θ (s + 2) (s + 2))
          (Finset.sum_congr rfl fun j _ => hstep_neg s j)
      calc (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I)) *
              (∑ j ∈ Finset.range (s + 2), chebExpTerm θ (s + 1) j) -
            ∑ j ∈ Finset.range (s + 1), chebExpTerm θ s j
          = (∑ j ∈ Finset.range (s + 2), Complex.exp ((θ : ℂ) * Complex.I) * chebExpTerm θ (s + 1) j) +
            (∑ j ∈ Finset.range (s + 2), Complex.exp (-(θ : ℂ) * Complex.I) * chebExpTerm θ (s + 1) j) -
            ∑ j ∈ Finset.range (s + 1), chebExpTerm θ s j := by rw [add_mul, Finset.mul_sum, Finset.mul_sum]
        _ = (∑ j ∈ Finset.range (s + 2), chebExpTerm θ (s + 2) j) +
            ((∑ j ∈ Finset.range (s + 1), chebExpTerm θ s j) + chebExpTerm θ (s + 2) (s + 2)) -
            ∑ j ∈ Finset.range (s + 1), chebExpTerm θ s j := by rw [hplus, hminus]
        _ = (∑ j ∈ Finset.range (s + 2), chebExpTerm θ (s + 2) j) + chebExpTerm θ (s + 2) (s + 2) := by abel
        _ = ∑ j ∈ Finset.range (s + 3), chebExpTerm θ (s + 2) j := (Finset.sum_range_succ _ _).symm

lemma norm_gl2SatakePow_le_two {lam : ℂ} (hre : lam.im = 0) (hbd : ‖lam‖ ≤ 2) (r : ℕ) :
    ‖gl2SatakePow lam r‖ ≤ 2 := by
  have hlam : lam = ((lam.re : ℝ) : ℂ) := (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hre)).symm
  have habs : |lam.re| ≤ 2 := by rw [hlam, Complex.norm_real, Real.norm_eq_abs] at hbd; exact hbd
  set θ : ℝ := Real.arccos (lam.re / 2)
  have hcos : 2 * Real.cos θ = lam.re := by
    rw [Real.cos_arccos (by linarith [(abs_le.mp habs).1]) (by linarith [(abs_le.mp habs).2])]; ring
  rw [hlam, ← hcos, gl2SatakePow_two_cos, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos zero_lt_two]
  linarith [Real.abs_cos_le_one (r * θ)]

lemma norm_gl2ChebU_le_succ {lam : ℂ} (hre : lam.im = 0) (hbd : ‖lam‖ ≤ 2) (r : ℕ) :
    ‖gl2ChebU lam r‖ ≤ (r + 1 : ℝ) := by
  have hlam : lam = ((lam.re : ℝ) : ℂ) := (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hre)).symm
  have habs : |lam.re| ≤ 2 := by rw [hlam, Complex.norm_real, Real.norm_eq_abs] at hbd; exact hbd
  set θ : ℝ := Real.arccos (lam.re / 2)
  have hcos : 2 * Real.cos θ = lam.re := by
    rw [Real.cos_arccos (by linarith [(abs_le.mp habs).1]) (by linarith [(abs_le.mp habs).2])]; ring
  rw [hlam, ← hcos, gl2ChebU_two_cos]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  calc ∑ j ∈ Finset.range (r + 1), ‖Complex.exp ((((r : ℝ) - 2 * (j : ℝ)) * θ : ℝ) * Complex.I)‖
      = ∑ _j ∈ Finset.range (r + 1), (1 : ℝ) := by
        refine Finset.sum_congr rfl fun j _ => Complex.norm_exp_ofReal_mul_I _
    _ = (r + 1 : ℝ) := by simp

private lemma normHeckeCoeff_prime_im_eq_zero {q : ℕ} [NeZero q] {k : ℤ}
    {f : CuspForm (Gamma0 q) k} (hf : IsNormalizedNewform q k f)
    {p : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ q) :
    (normHeckeCoeff f p).im = 0 := by
  obtain ⟨c, hc⟩ := hf.hecke_eigen p hp hpq
  have him_c : c.im = 0 := heckeEigenvalue_im_eq_zero hf.ne_zero hp hpq hc
  have hTp : heckeOpGamma0 q k p f = c • f := by
    rw [heckeOpGamma0_prime hp, heckePrimeOpGamma0_eq_smul_iff hp hpq]; exact hc
  have hc_eq : c = RamanujanPeterssonGeneral.coeff f p := by
    have h := congrArg (fun g => RamanujanPeterssonGeneral.coeff g 1) hTp
    have hL : RamanujanPeterssonGeneral.coeff (heckeOpGamma0 q k p f) 1 =
        RamanujanPeterssonGeneral.coeff f p :=
      coeff_one_heckeOpChi hp.ne_zero (gamma0EquivNebentypusOne q k f)
    have hR : RamanujanPeterssonGeneral.coeff (c • f) 1 = c * RamanujanPeterssonGeneral.coeff f 1 := by
      change coeffGamma0LinearMap q k 1 (c • f) = _; rw [map_smul, smul_eq_mul]; rfl
    rw [hL, hR, hf.coeff_one, mul_one] at h; exact h.symm
  unfold normHeckeCoeff
  simp only [hp.ne_zero, ↓reduceIte, ← hc_eq, Complex.div_ofReal_im, him_c, zero_div]

/-- **Deligne + Steinberg Global Divisor Bound (`‖λ_f(n)‖ ≤ τ(n)` for ALL `n`):** -/
theorem norm_normHeckeCoeff_le_divisors
    (hRP : RamanujanPeterssonDeligneInput) {q : ℕ} [NeZero q] (hsqf : Squarefree q)
    {k : ℤ} (hk : 2 ≤ k) {f : CuspForm (Gamma0 q) k} (hf : IsNormalizedNewform q k f) (n : ℕ) :
    ‖normHeckeCoeff f n‖ ≤ ((Nat.divisors n).card : ℝ) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp [normHeckeCoeff]
  | one => simp [normHeckeCoeff_one hf]
  | prime_pow p r hp hr =>
    have hcard : (Nat.divisors (p ^ r)).card = r + 1 := by
      rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
    rw [hcard, Nat.cast_add, Nat.cast_one]
    by_cases hpq : p ∣ q
    · rw [normHeckeCoeff_prime_pow_ramified hsqf hf hp hpq r, norm_pow]
      have hcop : Nat.Coprime p (q / p) := by
        rw [hp.coprime_iff_not_dvd]; intro hd; obtain ⟨t, ht⟩ := hd
        exact hp.not_isUnit (hsqf p ⟨t, by rw [← Nat.mul_div_cancel' hpq, ht]; ring⟩)
      obtain ⟨εp, hε, heig⟩ := hf.al_eigen p hp hpq hcop
      rw [steinberg_normHeckeCoeff_norm hp hpq hcop hf.newform hf.coeff_one hε heig]
      have hle1 : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_lt.le) (by norm_num)
      have hpow1 : ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ r ≤ 1 :=
        pow_le_one₀ (Real.rpow_nonneg (Nat.cast_nonneg p) _) hle1
      linarith [Nat.cast_nonneg (α := ℝ) r]
    · rw [normHeckeCoeff_prime_pow_eq_chebU hf hp hpq r]
      exact norm_gl2ChebU_le_succ (normHeckeCoeff_prime_im_eq_zero hf hp hpq)
        (normHeckeCoeff_bound_all_primes hRP hsqf hk hf.newform hf.coeff_one hf.hecke_eigen hf.al_eigen hp) r
  | coprime a b ha hb hcop iha ihb =>
    rw [normHeckeCoeff_mul_coprime_all hsqf hf hcop, norm_mul, hcop.card_divisors_mul, Nat.cast_mul]
    exact mul_le_mul iha ihb (norm_nonneg _) (Nat.cast_nonneg _)

/-! ## 4. `GL₂` Von Mangoldt & Kowalski–Michel Lemma 9 Möbius Definitions & Bounds -/

/-- `GL₂` von Mangoldt arithmetic function `Λ_f(n)`:
for `n = p^r` (`p` prime, `r ≥ 1`), equals `λ_f(p)^r log p` if `p ∣ q` and
`(α_p^r + β_p^r) log p = gl2SatakePow (λ_f(p)) r * log p` if `p ∤ q`; zero otherwise. -/
noncomputable def gl2VonMangoldt (q : ℕ) {k : ℤ} (f : CuspForm (Gamma0 q) k) (n : ℕ) : ℂ :=
  if IsPrimePow n then
    let p := n.minFac
    let r := n.factorization p
    (if p ∣ q then normHeckeCoeff f p ^ r else gl2SatakePow (normHeckeCoeff f p) r) *
      (Real.log p : ℂ)
  else 0

lemma gl2VonMangoldt_prime_pow (q : ℕ) {k : ℤ} (f : CuspForm (Gamma0 q) k)
    {p : ℕ} (hp : p.Prime) {r : ℕ} (hr : 0 < r) :
    gl2VonMangoldt q f (p ^ r) =
      (if p ∣ q then normHeckeCoeff f p ^ r else gl2SatakePow (normHeckeCoeff f p) r) *
        (Real.log p : ℂ) := by
  have hpp : IsPrimePow (p ^ r) := hp.isPrimePow.pow hr.ne'
  have hmf : (p ^ r).minFac = p := by
    have hdvd : (p ^ r).minFac ∣ p ^ r := Nat.minFac_dvd _
    have hmp : (p ^ r).minFac.Prime := Nat.minFac_prime (by have := one_lt_pow₀ hp.one_lt hr.ne'; omega)
    exact (Nat.prime_dvd_prime_iff_eq hmp hp).mp (hmp.dvd_of_dvd_pow hdvd)
  have hfac : (p ^ r).factorization p = r := by simp [hp.factorization_pow]
  simp only [gl2VonMangoldt, hpp, ↓reduceIte, hmf, hfac]

theorem gl2VonMangoldt_prime (q : ℕ) {k : ℤ} (f : CuspForm (Gamma0 q) k)
    {p : ℕ} (hp : p.Prime) :
    gl2VonMangoldt q f p = normHeckeCoeff f p * (Real.log p : ℂ) := by
  have h := gl2VonMangoldt_prime_pow q f hp zero_lt_one
  simp only [pow_one, gl2SatakePow, ite_self] at h
  exact h

theorem gl2VonMangoldt_prime_sq_unramified {q : ℕ} [NeZero q] {k : ℤ}
    {f : CuspForm (Gamma0 q) k} (hf : IsNormalizedNewform q k f)
    {p : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ q) :
    gl2VonMangoldt q f (p ^ 2) = (normHeckeCoeff f (p ^ 2) - 1) * (Real.log p : ℂ) := by
  rw [gl2VonMangoldt_prime_pow q f hp (by omega)]
  simp only [hpq, ↓reduceIte, gl2SatakePow]
  have h2 := normHeckeCoeff_prime_pow_succ hf hp hpq 0
  simp only [zero_add, pow_one, pow_zero, normHeckeCoeff_one hf] at h2
  rw [h2]; ring

theorem norm_gl2VonMangoldt_le_two_mul_vonMangoldt
    (hRP : RamanujanPeterssonDeligneInput) {q : ℕ} [NeZero q] (hsqf : Squarefree q)
    {k : ℤ} (hk : 2 ≤ k) {f : CuspForm (Gamma0 q) k} (hf : IsNormalizedNewform q k f) (n : ℕ) :
    ‖gl2VonMangoldt q f n‖ ≤ 2 * ArithmeticFunction.vonMangoldt n := by
  by_cases hpp : IsPrimePow n
  · obtain ⟨p, r, hp_nat, hr, rfl⟩ := hpp
    have hp : p.Prime := Nat.prime_iff.mpr hp_nat
    rw [gl2VonMangoldt_prime_pow q f hp hr, ArithmeticFunction.vonMangoldt_apply_pow hr.ne',
      ArithmeticFunction.vonMangoldt_apply_prime hp, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))]
    refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))
    by_cases hpq : p ∣ q
    · simp only [hpq, ↓reduceIte, norm_pow]
      have hcop : Nat.Coprime p (q / p) := by
        rw [hp.coprime_iff_not_dvd]; intro hd; obtain ⟨t, ht⟩ := hd
        exact hp.not_isUnit (hsqf p ⟨t, by rw [← Nat.mul_div_cancel' hpq, ht]; ring⟩)
      obtain ⟨εp, hε, heig⟩ := hf.al_eigen p hp hpq hcop
      rw [steinberg_normHeckeCoeff_norm hp hpq hcop hf.newform hf.coeff_one hε heig]
      have hle1 : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_lt.le) (by norm_num)
      exact (pow_le_one₀ (Real.rpow_nonneg (Nat.cast_nonneg p) _) hle1).trans one_le_two
    · simp only [hpq, ↓reduceIte]
      exact norm_gl2SatakePow_le_two (normHeckeCoeff_prime_im_eq_zero hf hp hpq)
        (normHeckeCoeff_bound_all_primes hRP hsqf hk hf.newform hf.coeff_one hf.hecke_eigen hf.al_eigen hp) r
  · simp [gl2VonMangoldt, hpp, ArithmeticFunction.vonMangoldt_apply]

/-- **Kowalski–Michel Lemma 9 Exact Inverse Coefficients `μ_f(n)` (`L(s, f)^{-1} = ∑ μ_f(n) n^{-s}`):** -/
noncomputable def gl2Mobius (q : ℕ) {k : ℤ} (f : CuspForm (Gamma0 q) k) (n : ℕ) : ℂ :=
  if n = 0 then 0
  else ∏ p ∈ n.primeFactors,
    if n.factorization p = 1 then -normHeckeCoeff f p
    else if n.factorization p = 2 ∧ ¬ p ∣ q then 1
    else 0

lemma gl2Mobius_one (q : ℕ) {k : ℤ} (f : CuspForm (Gamma0 q) k) : gl2Mobius q f 1 = 1 := by
  simp [gl2Mobius]

lemma gl2Mobius_prime_pow (q : ℕ) {k : ℤ} (f : CuspForm (Gamma0 q) k)
    {p : ℕ} (hp : p.Prime) {r : ℕ} (hr : 0 < r) :
    gl2Mobius q f (p ^ r) =
      if r = 1 then -normHeckeCoeff f p else if r = 2 ∧ ¬ p ∣ q then 1 else 0 := by
  unfold gl2Mobius
  simp only [pow_ne_zero r hp.ne_zero, ↓reduceIte, Nat.primeFactors_pow p hr.ne',
    hp.primeFactors, Finset.prod_singleton, hp.factorization_pow, Finsupp.single_eq_same]

lemma gl2Mobius_mul_coprime (q : ℕ) {k : ℤ} (f : CuspForm (Gamma0 q) k)
    {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    gl2Mobius q f (a * b) = gl2Mobius q f a * gl2Mobius q f b := by
  unfold gl2Mobius
  simp only [mul_ne_zero ha hb, ha, hb, ↓reduceIte, hcop.primeFactors_mul]
  rw [Finset.prod_union hcop.disjoint_primeFactors]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hpb : ¬ p ∣ b := by
      intro hd
      have hpa : p ∣ a := Nat.dvd_of_mem_primeFactors hp
      exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hd)
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hpb, add_zero]
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hpa : ¬ p ∣ a := by
      intro hd
      have hpb : p ∣ b := Nat.dvd_of_mem_primeFactors hp
      exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd hpb)
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hpa, zero_add]

/-- **Deligne + Steinberg Bound on `μ_f(n)` (`‖μ_f(n)‖ ≤ τ(n)` for ALL `n`):** -/
theorem norm_gl2Mobius_le_divisors
    (hRP : RamanujanPeterssonDeligneInput) {q : ℕ} [NeZero q] (hsqf : Squarefree q)
    {k : ℤ} (hk : 2 ≤ k) {f : CuspForm (Gamma0 q) k} (hf : IsNormalizedNewform q k f) (n : ℕ) :
    ‖gl2Mobius q f n‖ ≤ ((Nat.divisors n).card : ℝ) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp [gl2Mobius]
  | one => simp [gl2Mobius]
  | prime_pow p r hp hr =>
    rw [gl2Mobius_prime_pow q f hp hr, Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
    split_ifs with h1 h2
    · rw [h1, norm_neg]; push_cast
      exact normHeckeCoeff_bound_all_primes hRP hsqf hk hf.newform hf.coeff_one hf.hecke_eigen hf.al_eigen hp
    · rw [h2.1, norm_one]; push_cast; norm_num
    · rw [norm_zero]; positivity
  | coprime a b ha hb hcop iha ihb =>
    rw [gl2Mobius_mul_coprime q f (by omega) (by omega) hcop, norm_mul,
      hcop.card_divisors_mul, Nat.cast_mul]
    exact mul_le_mul iha ihb (norm_nonneg _) (Nat.cast_nonneg _)

/-- Concrete non-vacuity witness: `Δ ∈ S₁₂(Γ₀(1))` is a normalized newform with `W₁ Δ = Δ`,
`λ_Δ(1) = 1`, `Λ_Δ(2) = λ_Δ(2) log 2`, and `Λ_Δ(4) = (λ_Δ(4) - 1) log 2`. -/
example :
    IsNormalizedNewform 1 12 discriminantGamma0 ∧
      frickeOp 1 12 discriminantGamma0 = discriminantGamma0 ∧
      gl2VonMangoldt 1 discriminantGamma0 2 = normHeckeCoeff discriminantGamma0 2 * (Real.log 2 : ℂ) ∧
      gl2VonMangoldt 1 discriminantGamma0 4 = (normHeckeCoeff discriminantGamma0 4 - 1) * (Real.log 2 : ℂ) := by
  have hΔ := isNormalizedNewform_discriminantGamma0
  refine ⟨hΔ, frickeOp_discriminantGamma0, gl2VonMangoldt_prime 1 _ Nat.prime_two, ?_⟩
  simpa using gl2VonMangoldt_prime_sq_unramified hΔ Nat.prime_two (by decide)

end Foundations.LibGL2
