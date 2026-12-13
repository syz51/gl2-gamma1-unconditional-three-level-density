/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Foundations.LibGL2Gamma1.ExplicitFormula.HeckeSatake
import Foundations.LibGL2Gamma1.ReducedFractionPetersson
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

set_option autoImplicit false

namespace Foundations.LibGL2Gamma1.ExplicitFormula

open Complex UpperHalfPlane ModularForm CongruenceSubgroup Filter Set
open FormalMath.ModularForms Foundations.LibGL2
open Foundations.LibGL2Gamma1
open scoped Real BigOperators ArithmeticFunction ComplexConjugate Classical

/-! ## 1. Twisted Chebyshev, Satake Power Sums, `gl2VonMangoldtChi` & `gl2MobiusChi` -/

/-- Twisted Chebyshev `U_r` recurrence: `u_0 = 1, u_1 = lam, u_{r+2} = lam * u_{r+1} - c * u_r`. -/
def gl2ChebUChi (lam c : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => lam
  | r + 2 => lam * gl2ChebUChi lam c (r + 1) - c * gl2ChebUChi lam c r

/-- Twisted Satake power-sum recurrence `α^r + β^r`:
`s_0 = 2, s_1 = lam, s_{r+2} = lam * s_{r+1} - c * s_r`. -/
def gl2SatakePowChi (lam c : ℂ) : ℕ → ℂ
  | 0 => 2
  | 1 => lam
  | r + 2 => lam * gl2SatakePowChi lam c (r + 1) - c * gl2SatakePowChi lam c r

lemma gl2ChebUChi_zero_right (lam : ℂ) (r : ℕ) : gl2ChebUChi lam 0 r = lam ^ r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    match r with
    | 0 => simp [gl2ChebUChi]
    | 1 => simp [gl2ChebUChi]
    | s + 2 => rw [gl2ChebUChi, ih (s + 1) (by omega), zero_mul, sub_zero, ← pow_succ']

lemma gl2SatakePowChi_zero_right (lam : ℂ) {r : ℕ} (hr : 0 < r) :
    gl2SatakePowChi lam 0 r = lam ^ r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    match r with
    | 0 => omega
    | 1 => simp [gl2SatakePowChi]
    | s + 2 => rw [gl2SatakePowChi, ih (s + 1) (by omega) (by omega), zero_mul, sub_zero, ← pow_succ']

lemma gl2ChebUChi_eq_sum_roots {α β lam c : ℂ} (hsum : α + β = lam) (hprod : α * β = c) (r : ℕ) :
    gl2ChebUChi lam c r = ∑ j ∈ Finset.range (r + 1), α ^ j * β ^ (r - j) := by
  let u : ℕ → ℂ := fun m => ∑ j ∈ Finset.range (m + 1), α ^ j * β ^ (m - j)
  have hu_rec : ∀ m : ℕ, u (m + 2) = lam * u (m + 1) - c * u m := fun m => by
    rw [← hsum, ← hprod]
    have h1 : α * u (m + 1) = ∑ j ∈ Finset.range (m + 2), α ^ (j + 1) * β ^ (m + 1 - j) := by
      simp only [u, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']; ring
    have h2 : β * u (m + 1) = ∑ j ∈ Finset.range (m + 2), α ^ j * β ^ (m + 2 - j) := by
      simp only [u, Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
      have hj_le : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show m + 2 - j = (m + 1 - j) + 1 by omega, pow_succ]; ring
    have h3 : u (m + 2) = β ^ (m + 2) + ∑ j ∈ Finset.range (m + 2), α ^ (j + 1) * β ^ (m + 1 - j) := by
      change (∑ j ∈ Finset.range ((m + 2) + 1), α ^ j * β ^ (m + 2 - j)) = _
      rw [Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero, add_comm]
      congr 1; refine Finset.sum_congr rfl fun j _ => by rw [show m + 2 - (j + 1) = m + 1 - j by omega]
    have h4 : ∑ j ∈ Finset.range (m + 2), α ^ j * β ^ (m + 2 - j) = β ^ (m + 2) + α * β * u m := by
      rw [Finset.sum_range_succ']; simp only [pow_zero, one_mul, Nat.sub_zero, add_comm]
      congr 1; simp only [u, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show m + 2 - (j + 1) = (m - j) + 1 by omega, pow_succ, pow_succ]; ring
    rw [add_mul, h1, h2, h3, h4]; ring
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    match r with
    | 0 => simp [gl2ChebUChi]
    | 1 => simp [gl2ChebUChi, Finset.sum_range_succ, hsum, add_comm]
    | s + 2 => rw [gl2ChebUChi, ih (s + 1) (by omega), ih s (by omega)]; exact (hu_rec s).symm

lemma gl2SatakePowChi_eq_pow_add_pow {α β lam c : ℂ} (hsum : α + β = lam) (hprod : α * β = c) (r : ℕ) :
    gl2SatakePowChi lam c r = α ^ r + β ^ r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    match r with
    | 0 => simp [gl2SatakePowChi]; norm_num
    | 1 => simp [gl2SatakePowChi, hsum]
    | s + 2 =>
      rw [gl2SatakePowChi, ih (s + 1) (by omega), ih s (by omega), ← hsum, ← hprod]; ring

lemma gl2SatakePowChi_eq_chebU_sub (lam c : ℂ) (r : ℕ) :
    gl2SatakePowChi lam c (r + 2) = gl2ChebUChi lam c (r + 2) - c * gl2ChebUChi lam c r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    match r with
    | 0 => simp [gl2SatakePowChi, gl2ChebUChi]; ring
    | 1 => simp [gl2SatakePowChi, gl2ChebUChi]; ring
    | s + 2 =>
      change lam * gl2SatakePowChi lam c (s + 3) - c * gl2SatakePowChi lam c (s + 2) =
        (lam * gl2ChebUChi lam c (s + 3) - c * gl2ChebUChi lam c (s + 2)) -
        c * (lam * gl2ChebUChi lam c (s + 1) - c * gl2ChebUChi lam c s)
      rw [ih (s + 1) (by omega), ih s (by omega)]; ring

lemma normHeckeCoeffGamma1_prime_pow_eq_chebUChi {q : ℕ} [NeZero q] {k : ℤ} {χ : DirichletCharacter ℂ q}
    {f : nebentypusSubmodule q k χ} (hf : IsNebentypusHeckeEigenform q k χ f)
    {p : ℕ} (hp : p.Prime) (r : ℕ) :
    normHeckeCoeffGamma1 f.1 (p ^ r) = gl2ChebUChi (normHeckeCoeffGamma1 f.1 p) (χ (p : ZMod q)) r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    match r with
    | 0 => simp [gl2ChebUChi, normHeckeCoeffGamma1_one hf]
    | 1 => simp [gl2ChebUChi]
    | s + 2 =>
      rw [normHeckeCoeffGamma1_prime_pow_succ hf hp s, gl2ChebUChi, ih (s + 1) (by omega), ih s (by omega)]

lemma gl2SatakePowChi_conj (lam c : ℂ) (r : ℕ) :
    gl2SatakePowChi (conj lam) (conj c) r = conj (gl2SatakePowChi lam c r) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    match r with
    | 0 => change (2 : ℂ) = conj 2; rw [map_ofNat]
    | 1 => simp [gl2SatakePowChi]
    | s + 2 =>
      change conj lam * gl2SatakePowChi (conj lam) (conj c) (s + 1) -
          conj c * gl2SatakePowChi (conj lam) (conj c) s =
        conj (lam * gl2SatakePowChi lam c (s + 1) - c * gl2SatakePowChi lam c s)
      rw [ih (s + 1) (by omega), ih s (by omega), map_sub, map_mul, map_mul]

/-- Nebentypus `GL₂` von Mangoldt function `Λ_{f,χ}(n)` (unified across both `p ∤ q` and `p ∣ q`). -/
noncomputable def gl2VonMangoldtChi (q : ℕ) {k : ℤ} (χ : DirichletCharacter ℂ q)
    (f : CuspForm (Gamma1 q) k) (n : ℕ) : ℂ :=
  if IsPrimePow n then
    let p := n.minFac
    let r := n.factorization p
    gl2SatakePowChi (normHeckeCoeffGamma1 f p) (χ (p : ZMod q)) r * (Real.log p : ℂ)
  else 0

lemma gl2VonMangoldtChi_prime_pow (q : ℕ) {k : ℤ} (χ : DirichletCharacter ℂ q)
    (f : CuspForm (Gamma1 q) k) {p : ℕ} (hp : p.Prime) {r : ℕ} (hr : 0 < r) :
    gl2VonMangoldtChi q χ f (p ^ r) =
      gl2SatakePowChi (normHeckeCoeffGamma1 f p) (χ (p : ZMod q)) r * (Real.log p : ℂ) := by
  have hpp : IsPrimePow (p ^ r) := hp.isPrimePow.pow hr.ne'
  have hmf : (p ^ r).minFac = p := by
    have hdvd : (p ^ r).minFac ∣ p ^ r := Nat.minFac_dvd _
    have hmp : (p ^ r).minFac.Prime := Nat.minFac_prime (by have := one_lt_pow₀ hp.one_lt hr.ne'; omega)
    exact (Nat.prime_dvd_prime_iff_eq hmp hp).mp (hmp.dvd_of_dvd_pow hdvd)
  have hfac : (p ^ r).factorization p = r := by simp [hp.factorization_pow]
  simp only [gl2VonMangoldtChi, hpp, ↓reduceIte, hmf, hfac]

theorem gl2VonMangoldtChi_prime (q : ℕ) {k : ℤ} (χ : DirichletCharacter ℂ q)
    (f : CuspForm (Gamma1 q) k) {p : ℕ} (hp : p.Prime) :
    gl2VonMangoldtChi q χ f p = normHeckeCoeffGamma1 f p * (Real.log p : ℂ) := by
  simpa [pow_one, gl2SatakePowChi] using gl2VonMangoldtChi_prime_pow q χ f hp zero_lt_one

/-- Exact prime-power difference identity for ALL primes `p` (ramified AND unramified!) and `r ≥ 0`:
`Λ_{f,χ}(p^{r+2}) = (λ_f(p^{r+2}) - χ(p) λ_f(p^r)) log p`. -/
theorem gl2VonMangoldtChi_prime_pow_eq_sub {q : ℕ} [NeZero q] {k : ℤ} {χ : DirichletCharacter ℂ q}
    {f : nebentypusSubmodule q k χ} (hf : IsNebentypusHeckeEigenform q k χ f)
    {p : ℕ} (hp : p.Prime) (r : ℕ) :
    gl2VonMangoldtChi q χ f.1 (p ^ (r + 2)) =
      (normHeckeCoeffGamma1 f.1 (p ^ (r + 2)) - χ (p : ZMod q) * normHeckeCoeffGamma1 f.1 (p ^ r)) *
        (Real.log p : ℂ) := by
  rw [gl2VonMangoldtChi_prime_pow q χ f.1 hp (by omega), gl2SatakePowChi_eq_chebU_sub,
    ← normHeckeCoeffGamma1_prime_pow_eq_chebUChi hf hp (r + 2),
    ← normHeckeCoeffGamma1_prime_pow_eq_chebUChi hf hp r]

/-- Exact prime-square identity for ALL primes `p` (producing `+ ∑ α₂(p) χ(p)` in `Gamma1ExplicitFormulaInput`):
`Λ_{f,χ}(p^2) = (λ_f(p^2) - χ(p)) log p`. -/
theorem gl2VonMangoldtChi_prime_sq {q : ℕ} [NeZero q] {k : ℤ} {χ : DirichletCharacter ℂ q}
    {f : nebentypusSubmodule q k χ} (hf : IsNebentypusHeckeEigenform q k χ f)
    {p : ℕ} (hp : p.Prime) :
    gl2VonMangoldtChi q χ f.1 (p ^ 2) =
      (normHeckeCoeffGamma1 f.1 (p ^ 2) - χ (p : ZMod q)) * (Real.log p : ℂ) := by
  have h := gl2VonMangoldtChi_prime_pow_eq_sub hf hp 0
  simpa only [zero_add, pow_zero, normHeckeCoeffGamma1_one hf, mul_one] using h

lemma gl2VonMangoldtChi_conj (q : ℕ) {k : ℤ} (χ : DirichletCharacter ℂ q)
    (f : CuspForm (Gamma1 q) k) (n : ℕ) :
    gl2VonMangoldtChi q χ⁻¹ (conjCuspFormGamma1 f) n = conj (gl2VonMangoldtChi q χ f n) := by
  unfold gl2VonMangoldtChi
  split_ifs with hpp
  · have hchi : χ⁻¹ (n.minFac : ZMod q) = conj (χ (n.minFac : ZMod q)) := by
      rw [← RCLike.star_def, MulChar.star_apply' χ]
    dsimp only
    rw [normHeckeCoeffGamma1_conj, hchi, gl2SatakePowChi_conj, map_mul, Complex.conj_ofReal]
  · simp

/-- Exact inverse Dirichlet coefficients `μ_{f,χ}(n)` (`L(s, f)⁻¹ = ∑ μ_{f,χ}(n) n^{-s}`),
unified across `p ∤ q` and `p ∣ q` since `χ(p) = 0` for `p ∣ q`. -/
noncomputable def gl2MobiusChi (q : ℕ) {k : ℤ} (χ : DirichletCharacter ℂ q)
    (f : CuspForm (Gamma1 q) k) (n : ℕ) : ℂ :=
  if n = 0 then 0
  else ∏ p ∈ n.primeFactors,
    if n.factorization p = 1 then -normHeckeCoeffGamma1 f p
    else if n.factorization p = 2 then χ (p : ZMod q)
    else 0

lemma gl2MobiusChi_one (q : ℕ) {k : ℤ} (χ : DirichletCharacter ℂ q) (f : CuspForm (Gamma1 q) k) :
    gl2MobiusChi q χ f 1 = 1 := by simp [gl2MobiusChi]

lemma gl2MobiusChi_prime_pow (q : ℕ) {k : ℤ} (χ : DirichletCharacter ℂ q) (f : CuspForm (Gamma1 q) k)
    {p : ℕ} (hp : p.Prime) {r : ℕ} (hr : 0 < r) :
    gl2MobiusChi q χ f (p ^ r) =
      if r = 1 then -normHeckeCoeffGamma1 f p else if r = 2 then χ (p : ZMod q) else 0 := by
  unfold gl2MobiusChi
  simp only [pow_ne_zero r hp.ne_zero, ↓reduceIte, Nat.primeFactors_pow p hr.ne',
    hp.primeFactors, Finset.prod_singleton, hp.factorization_pow, Finsupp.single_eq_same]

lemma gl2MobiusChi_mul_coprime (q : ℕ) {k : ℤ} (χ : DirichletCharacter ℂ q) (f : CuspForm (Gamma1 q) k)
    {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    gl2MobiusChi q χ f (a * b) = gl2MobiusChi q χ f a * gl2MobiusChi q χ f b := by
  unfold gl2MobiusChi
  simp only [mul_ne_zero ha hb, ha, hb, ↓reduceIte, hcop.primeFactors_mul]
  rw [Finset.prod_union hcop.disjoint_primeFactors]; congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hpb : ¬ p ∣ b := fun hd =>
      (Nat.prime_of_mem_primeFactors hp).not_dvd_one
        (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hd)
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hpb, add_zero]
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hpa : ¬ p ∣ a := fun hd =>
      (Nat.prime_of_mem_primeFactors hp).not_dvd_one
        (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors hp))
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hpa, zero_add]

/-! ## 2. Global Zero-Deligne Bounds (`‖λ_f(n)‖ ≤ τ(n)√n`, `‖Λ_{f,χ}(n)‖ ≤ 2√n Λ(n)`, `‖μ_{f,χ}(n)‖ ≤ τ(n)√n`) -/

private lemma sqrt_nat_pow (p r : ℕ) : Real.sqrt ((p ^ r : ℕ) : ℝ) = (Real.sqrt (p : ℝ)) ^ r := by
  rw [Nat.cast_pow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  rcases eq_or_ne p 0 with rfl | hp0
  · rcases eq_or_ne r 0 with rfl | hr0
    · simp
    · simp [zero_pow hr0]
  · have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp0)
    rw [← Real.rpow_natCast (p : ℝ) r, ← Real.rpow_mul hp_pos.le,
      ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, mul_comm]

/-- **Zero-Deligne All-`n` Hecke Bound on `nebentypusSubmodule q k χ` (`‖λ_f(n)‖ ≤ τ(n) √n`):** -/
theorem norm_normHeckeCoeffGamma1_le_divisors_mul_sqrt {q : ℕ} [NeZero q] {k : ℤ}
    {χ : DirichletCharacter ℂ q} {f : nebentypusSubmodule q k χ}
    (hf : IsNebentypusHeckeEigenform q k χ f) (n : ℕ) :
    ‖normHeckeCoeffGamma1 f.1 n‖ ≤ ((Nat.divisors n).card : ℝ) * Real.sqrt (n : ℝ) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp [normHeckeCoeffGamma1]
  | one => simp [normHeckeCoeffGamma1_one hf]
  | prime_pow p r hp _ =>
    have hcard : ((Nat.divisors (p ^ r)).card : ℝ) = (r : ℝ) + 1 := by
      rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]; push_cast; ring
    rw [hcard, sqrt_nat_pow, normHeckeCoeffGamma1_prime_pow_eq_chebUChi hf hp r]
    by_cases hpq : p ∣ q
    · have hnu : ¬ IsUnit (p : ZMod q) := by
        rw [ZMod.isUnit_iff_coprime]; intro hcop
        exact hp.not_dvd_one (hcop.dvd_of_dvd_mul_left (dvd_mul_of_dvd_left hpq 1))
      rw [MulChar.map_nonunit χ hnu, gl2ChebUChi_zero_right, norm_pow]
      have hp_bd := norm_normHeckeCoeffGamma1_prime_le hf hp
      simp only [hpq, ↓reduceIte] at hp_bd
      calc ‖normHeckeCoeffGamma1 f.1 p‖ ^ r ≤ (Real.sqrt (p : ℝ)) ^ r :=
            pow_le_pow_left₀ (norm_nonneg _) hp_bd r
        _ ≤ ((r : ℝ) + 1) * (Real.sqrt (p : ℝ)) ^ r :=
            le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) r])
    · obtain ⟨α, β, hsum, hprod, hα, hβ⟩ := exists_satake_roots_zero_deligne hf hp hpq
      rw [gl2ChebUChi_eq_sum_roots hsum hprod]
      calc ‖∑ j ∈ Finset.range (r + 1), α ^ j * β ^ (r - j)‖
          ≤ ∑ j ∈ Finset.range (r + 1), ‖α ^ j * β ^ (r - j)‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range (r + 1), (Real.sqrt (p : ℝ)) ^ r := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [norm_mul, norm_pow, norm_pow]
            calc ‖α‖ ^ j * ‖β‖ ^ (r - j) ≤ (Real.sqrt (p : ℝ)) ^ j * (Real.sqrt (p : ℝ)) ^ (r - j) :=
                  mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hα j) (pow_le_pow_left₀ (norm_nonneg _) hβ _)
                    (by positivity) (by positivity)
              _ = (Real.sqrt (p : ℝ)) ^ r := by rw [← pow_add, Nat.add_sub_of_le hj_le]
        _ = ((r : ℝ) + 1) * (Real.sqrt (p : ℝ)) ^ r := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  | coprime a b _ _ hcop iha ihb =>
    rw [normHeckeCoeffGamma1_mul_coprime hf hcop, norm_mul, hcop.card_divisors_mul, Nat.cast_mul,
      Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg a)]
    calc ‖normHeckeCoeffGamma1 f.1 a‖ * ‖normHeckeCoeffGamma1 f.1 b‖
        ≤ (((Nat.divisors a).card : ℝ) * Real.sqrt (a : ℝ)) *
            (((Nat.divisors b).card : ℝ) * Real.sqrt (b : ℝ)) :=
          mul_le_mul iha ihb (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-- **Zero-Deligne All-`n` Von Mangoldt Bound (`‖Λ_{f,χ}(n)‖ ≤ 2 √n Λ(n)`):** -/
theorem norm_gl2VonMangoldtChi_le_two_sqrt_mul_vonMangoldt {q : ℕ} [NeZero q] {k : ℤ}
    {χ : DirichletCharacter ℂ q} {f : nebentypusSubmodule q k χ}
    (hf : IsNebentypusHeckeEigenform q k χ f) (n : ℕ) :
    ‖gl2VonMangoldtChi q χ f.1 n‖ ≤ 2 * Real.sqrt (n : ℝ) * ArithmeticFunction.vonMangoldt n := by
  by_cases hpp : IsPrimePow n
  · obtain ⟨p, r, hp_nat, hr, rfl⟩ := hpp
    have hp : p.Prime := Nat.prime_iff.mpr hp_nat
    rw [gl2VonMangoldtChi_prime_pow q χ f.1 hp hr, ArithmeticFunction.vonMangoldt_apply_pow hr.ne',
      ArithmeticFunction.vonMangoldt_apply_prime hp, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_lt.le)), sqrt_nat_pow]
    refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))
    by_cases hpq : p ∣ q
    · have hnu : ¬ IsUnit (p : ZMod q) := by
        rw [ZMod.isUnit_iff_coprime]; intro hcop
        exact hp.not_dvd_one (hcop.dvd_of_dvd_mul_left (dvd_mul_of_dvd_left hpq 1))
      rw [MulChar.map_nonunit χ hnu, gl2SatakePowChi_zero_right _ hr, norm_pow]
      have hp_bd := norm_normHeckeCoeffGamma1_prime_le hf hp
      simp only [hpq, ↓reduceIte] at hp_bd
      calc ‖normHeckeCoeffGamma1 f.1 p‖ ^ r ≤ (Real.sqrt (p : ℝ)) ^ r :=
            pow_le_pow_left₀ (norm_nonneg _) hp_bd r
        _ ≤ 2 * (Real.sqrt (p : ℝ)) ^ r := by linarith [pow_nonneg (Real.sqrt_nonneg (p : ℝ)) r]
    · obtain ⟨α, β, hsum, hprod, hα, hβ⟩ := exists_satake_roots_zero_deligne hf hp hpq
      rw [gl2SatakePowChi_eq_pow_add_pow hsum hprod]
      calc ‖α ^ r + β ^ r‖ ≤ ‖α ^ r‖ + ‖β ^ r‖ := norm_add_le _ _
        _ = ‖α‖ ^ r + ‖β‖ ^ r := by rw [norm_pow, norm_pow]
        _ ≤ (Real.sqrt (p : ℝ)) ^ r + (Real.sqrt (p : ℝ)) ^ r :=
            add_le_add (pow_le_pow_left₀ (norm_nonneg _) hα r) (pow_le_pow_left₀ (norm_nonneg _) hβ r)
        _ = 2 * (Real.sqrt (p : ℝ)) ^ r := by ring
  · simp [gl2VonMangoldtChi, hpp, ArithmeticFunction.vonMangoldt_apply]

/-- **Zero-Deligne All-`n` Möbius Bound (`‖μ_{f,χ}(n)‖ ≤ τ(n) √n`):** -/
theorem norm_gl2MobiusChi_le_divisors_mul_sqrt {q : ℕ} [NeZero q] {k : ℤ}
    {χ : DirichletCharacter ℂ q} {f : nebentypusSubmodule q k χ}
    (hf : IsNebentypusHeckeEigenform q k χ f) (n : ℕ) :
    ‖gl2MobiusChi q χ f.1 n‖ ≤ ((Nat.divisors n).card : ℝ) * Real.sqrt (n : ℝ) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp [gl2MobiusChi]
  | one => simp [gl2MobiusChi]
  | prime_pow p r hp hr =>
    rw [gl2MobiusChi_prime_pow q χ f.1 hp hr, Nat.divisors_prime_pow hp, Finset.card_map,
      Finset.card_range, sqrt_nat_pow]
    have hsq_ge1 : 1 ≤ Real.sqrt (p : ℝ) := by rw [Real.one_le_sqrt]; exact_mod_cast hp.one_lt.le
    split_ifs with h1 h2
    · subst h1; simp only [pow_one, norm_neg, Nat.cast_add, Nat.cast_one]
      have hp_bd := norm_normHeckeCoeffGamma1_prime_le hf hp
      have hinv : (Real.sqrt (p : ℝ))⁻¹ ≤ Real.sqrt (p : ℝ) :=
        (inv_le_one_of_one_le₀ hsq_ge1).trans hsq_ge1
      split_ifs at hp_bd <;> linarith
    · subst h2; simp only [Nat.cast_add, Nat.cast_one]
      have hchi := χ.norm_le_one (p : ZMod q)
      have hsq2 : 1 ≤ (Real.sqrt (p : ℝ)) ^ 2 := one_le_pow₀ hsq_ge1
      nlinarith
    · rw [norm_zero]; positivity
  | coprime a b _ _ hcop iha ihb =>
    rw [gl2MobiusChi_mul_coprime q χ f.1 (by omega) (by omega) hcop, norm_mul,
      hcop.card_divisors_mul, Nat.cast_mul, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg a)]
    calc ‖gl2MobiusChi q χ f.1 a‖ * ‖gl2MobiusChi q χ f.1 b‖
        ≤ (((Nat.divisors a).card : ℝ) * Real.sqrt (a : ℝ)) *
            (((Nat.divisors b).card : ℝ) * Real.sqrt (b : ℝ)) :=
          mul_le_mul iha ihb (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-! ## 3. Non-Vacuous `q = 5` & `q = 1` Primitive Parity Character Witnesses -/

private lemma zmod5_unit_cases (u : (ZMod 5)ˣ) :
    u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 := by
  have hne : u.val ≠ 0 := fun h => by
    have h1 : u.val * u⁻¹.val = 1 := Units.mul_inv u
    rw [h, zero_mul] at h1; exact (by decide : (0 : ZMod 5) ≠ 1) h1
  have hlt : u.val.val < 5 := u.val.val_lt
  have h0 : 0 < u.val.val := Nat.pos_of_ne_zero fun h =>
    hne (by rw [← ZMod.natCast_zmod_val u.val, h]; rfl)
  interval_cases h : u.val.val
  · exact Or.inl (by rw [← ZMod.natCast_zmod_val u.val, h]; rfl)
  · exact Or.inr (Or.inl (by rw [← ZMod.natCast_zmod_val u.val, h]; rfl))
  · exact Or.inr (Or.inr (Or.inl (by rw [← ZMod.natCast_zmod_val u.val, h]; rfl)))
  · exact Or.inr (Or.inr (Or.inr (by rw [← ZMod.natCast_zmod_val u.val, h]; rfl)))

/-- Even primitive quadratic Dirichlet character mod `5`: `χ₅⁺(1)=χ₅⁺(4)=1`, `χ₅⁺(2)=χ₅⁺(3)=-1`. -/
noncomputable def chi5Even : DirichletCharacter ℂ 5 :=
  MulChar.ofUnitHom
    { toFun := fun u => if u.val = 1 ∨ u.val = 4 then (1 : ℂˣ) else (-1 : ℂˣ)
      map_one' := by simp
      map_mul' := fun x y => by
        rcases zmod5_unit_cases x with hx | hx | hx | hx <;>
          rcases zmod5_unit_cases y with hy | hy | hy | hy <;>
          (apply Units.ext; simp [Units.val_mul, hx, hy,
            show (2 : ZMod 5) * 2 = 4 by decide, show (2 : ZMod 5) * 3 = 1 by decide,
            show (2 : ZMod 5) * 4 = 3 by decide, show (3 : ZMod 5) * 2 = 1 by decide,
            show (3 : ZMod 5) * 3 = 4 by decide, show (3 : ZMod 5) * 4 = 2 by decide,
            show (4 : ZMod 5) * 2 = 3 by decide, show (4 : ZMod 5) * 3 = 2 by decide,
            show (4 : ZMod 5) * 4 = 1 by decide,
            show (2 : ZMod 5) ≠ 1 by decide, show (2 : ZMod 5) ≠ 4 by decide,
            show (3 : ZMod 5) ≠ 1 by decide, show (3 : ZMod 5) ≠ 4 by decide,
            show (4 : ZMod 5) ≠ 1 by decide]) }

/-- Odd primitive quartic Dirichlet character mod `5`: `χ₅⁻(1)=1, χ₅⁻(2)=I, χ₅⁻(4)=-1, χ₅⁻(3)=-I`. -/
noncomputable def chi5Odd : DirichletCharacter ℂ 5 :=
  MulChar.ofUnitHom
    { toFun := fun u =>
        if u.val = 1 then (1 : ℂˣ)
        else if u.val = 2 then Units.mk0 Complex.I Complex.I_ne_zero
        else if u.val = 4 then (-1 : ℂˣ)
        else Units.mk0 (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero)
      map_one' := by simp
      map_mul' := fun x y => by
        rcases zmod5_unit_cases x with hx | hx | hx | hx <;>
          rcases zmod5_unit_cases y with hy | hy | hy | hy <;>
          (apply Units.ext; simp [Units.val_mul, hx, hy,
            show (2 : ZMod 5) * 2 = 4 by decide, show (2 : ZMod 5) * 3 = 1 by decide,
            show (2 : ZMod 5) * 4 = 3 by decide, show (3 : ZMod 5) * 2 = 1 by decide,
            show (3 : ZMod 5) * 3 = 4 by decide, show (3 : ZMod 5) * 4 = 2 by decide,
            show (4 : ZMod 5) * 2 = 3 by decide, show (4 : ZMod 5) * 3 = 2 by decide,
            show (4 : ZMod 5) * 4 = 1 by decide,
            show (2 : ZMod 5) ≠ 1 by decide, show (3 : ZMod 5) ≠ 1 by decide,
            show (3 : ZMod 5) ≠ 2 by decide, show (3 : ZMod 5) ≠ 4 by decide,
            show (4 : ZMod 5) ≠ 1 by decide, show (4 : ZMod 5) ≠ 2 by decide]) }

private lemma isPrimitive_of_prime_ne_one {p : ℕ} [NeZero p] (hp : p.Prime)
    {χ : DirichletCharacter ℂ p} (hne : χ ≠ 1) : χ.IsPrimitive := by
  have hdvd : χ.conductor ∣ p := χ.conductor_dvd_level
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
  · exfalso; apply hne
    have : Subsingleton (DirichletCharacter ℂ χ.conductor) := by rw [h1]; infer_instance
    have htriv : χ.primitiveCharacter = 1 := Subsingleton.elim _ _
    have hmod : χ = DirichletCharacter.changeLevel hdvd χ.primitiveCharacter :=
      (DirichletCharacter.changeLevel_primitiveCharacter χ).symm
    rw [hmod, htriv]; ext u
    rw [DirichletCharacter.changeLevel_eq_cast_of_dvd _ hdvd u, MulChar.one_apply, MulChar.one_apply]
    · exact u.isUnit
    · exact u.isUnit.map (ZMod.castHom hdvd (ZMod χ.conductor))
  · exact hp'

lemma chi5Even_mem_primParityChars {k : ℕ} (hk : Even k) :
    chi5Even ∈ primParityChars 5 k := by
  have h2_unit : IsUnit (2 : ZMod 5) := by decide
  have hne : chi5Even ≠ 1 := fun h => by
    have hval := congrArg (fun ψ : DirichletCharacter ℂ 5 => ψ (2 : ZMod 5)) h
    have hL : chi5Even (2 : ZMod 5) = -1 := by
      have hu : (h2_unit.unit.val : ZMod 5) = (2 : ZMod 5) := IsUnit.unit_spec h2_unit
      rw [← hu, chi5Even, MulChar.ofUnitHom_eq, MulChar.equivToUnitHom_symm_coe]
      change (((if (h2_unit.unit : (ZMod 5)ˣ).val = 1 ∨ (h2_unit.unit : (ZMod 5)ˣ).val = 4 then (1 : ℂˣ) else (-1 : ℂˣ)) : ℂˣ) : ℂ) = -1
      rw [hu]; simp [show (2 : ZMod 5) ≠ 1 by decide, show (2 : ZMod 5) ≠ 4 by decide]
    rw [hL, MulChar.one_apply h2_unit] at hval; norm_num at hval
  have hneg1 : chi5Even (-1 : ZMod 5) = 1 := by
    have hu : IsUnit (-1 : ZMod 5) := isUnit_one.neg
    have hval : (hu.unit.val : ZMod 5) = (-1 : ZMod 5) := IsUnit.unit_spec hu
    have h4 : (-1 : ZMod 5) = (4 : ZMod 5) := by decide
    rw [← hval, chi5Even, MulChar.ofUnitHom_eq, MulChar.equivToUnitHom_symm_coe]
    change (((if (hu.unit : (ZMod 5)ˣ).val = 1 ∨ (hu.unit : (ZMod 5)ˣ).val = 4 then (1 : ℂˣ) else (-1 : ℂˣ)) : ℂˣ) : ℂ) = 1
    rw [hval, h4]; simp
  rw [primParityChars, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, isPrimitive_of_prime_ne_one (by decide) hne, ?_⟩
  rw [hneg1, Even.neg_one_pow hk]

lemma chi5Odd_mem_primParityChars {k : ℕ} (hk : Odd k) :
    chi5Odd ∈ primParityChars 5 k := by
  have hu : IsUnit (-1 : ZMod 5) := isUnit_one.neg
  have hneg1 : chi5Odd (-1 : ZMod 5) = -1 := by
    have hval : (hu.unit.val : ZMod 5) = (-1 : ZMod 5) := IsUnit.unit_spec hu
    have h4 : (-1 : ZMod 5) = (4 : ZMod 5) := by decide
    rw [← hval, chi5Odd, MulChar.ofUnitHom_eq, MulChar.equivToUnitHom_symm_coe]
    change (((if (hu.unit : (ZMod 5)ˣ).val = 1 then (1 : ℂˣ)
      else if (hu.unit : (ZMod 5)ˣ).val = 2 then Units.mk0 Complex.I Complex.I_ne_zero
      else if (hu.unit : (ZMod 5)ˣ).val = 4 then (-1 : ℂˣ)
      else Units.mk0 (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero)) : ℂˣ) : ℂ) = -1
    rw [hval, h4]; simp [show (4 : ZMod 5) ≠ 1 by decide, show (4 : ZMod 5) ≠ 2 by decide]
  have hne : chi5Odd ≠ 1 := fun h => by
    have hval := congrArg (fun ψ : DirichletCharacter ℂ 5 => ψ (-1 : ZMod 5)) h
    rw [hneg1, MulChar.one_apply hu] at hval; norm_num at hval
  rw [primParityChars, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, isPrimitive_of_prime_ne_one (by decide) hne, ?_⟩
  rw [hneg1, Odd.neg_one_pow hk]

/-- **Non-Vacuity of `primParityChars 5 k` for ALL `k : ℕ` (both even and odd weights!):** -/
theorem primParityChars_five_nonempty (k : ℕ) : (primParityChars 5 k).Nonempty := by
  rcases Nat.even_or_odd k with he | ho
  · exact ⟨chi5Even, chi5Even_mem_primParityChars he⟩
  · exact ⟨chi5Odd, chi5Odd_mem_primParityChars ho⟩

lemma one_mem_primParityChars_one_even {k : ℕ} (hk : Even k) :
    (1 : DirichletCharacter ℂ 1) ∈ primParityChars 1 k := by
  rw [primParityChars, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, Nat.dvd_one.mp (1 : DirichletCharacter ℂ 1).conductor_dvd_level, ?_⟩
  rw [MulChar.one_apply isUnit_one.neg, Even.neg_one_pow hk]

/-- Concrete non-vacuity witness: zero-Deligne `τ(6)√6` bound and prime-square nebentypus
identity on `Δ`, plus non-vacuous primitive parity characters at `q = 5` for both `k = 3` and `k = 4`. -/
example :
    ‖normHeckeCoeffGamma1 discriminantGamma1 6‖ ≤ ((Nat.divisors 6).card : ℝ) * Real.sqrt (6 : ℝ) ∧
      gl2VonMangoldtChi 1 1 discriminantGamma1 4 =
        (normHeckeCoeffGamma1 discriminantGamma1 4 - 1) * (Real.log 2 : ℂ) ∧
      chi5Odd ∈ primParityChars 5 3 ∧ chi5Even ∈ primParityChars 5 4 := by
  have hΔ := isNebentypusHeckeNewform_discriminantGamma1.toIsNebentypusHeckeEigenform
  refine ⟨norm_normHeckeCoeffGamma1_le_divisors_mul_sqrt hΔ 6,
    ?_, chi5Odd_mem_primParityChars (by decide), chi5Even_mem_primParityChars (by decide)⟩
  simpa [discriminantNebentypus] using gl2VonMangoldtChi_prime_sq hΔ Nat.prime_two

end Foundations.LibGL2Gamma1.ExplicitFormula
