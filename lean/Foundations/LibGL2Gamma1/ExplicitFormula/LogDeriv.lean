/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Foundations.LibGL2Gamma1.ExplicitFormula.VonMangoldt
import Foundations.LibGL2.GL2LogDeriv

set_option autoImplicit false

namespace Foundations.LibGL2Gamma1.ExplicitFormula

open Complex UpperHalfPlane ModularForm CongruenceSubgroup Filter Set
open FormalMath.ModularForms Foundations.LibGL2
open scoped BigOperators Real ArithmeticFunction LSeries.notation

/-! ## 1. Exact Global Nebentypus Von Mangoldt & Möbius Convolutions -/

/-- Twisted Chebyshev convolution identity: `∑_{j=1}^m s_j u_{m-j} = m · u_m`. -/
private lemma sum_gl2SatakePowChi_mul_chebUChi (lam c : ℂ) (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, gl2SatakePowChi lam c j * gl2ChebUChi lam c (m - j) =
      (m : ℂ) * gl2ChebUChi lam c m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => simp
    | 1 => simp [gl2SatakePowChi, gl2ChebUChi]
    | s + 2 =>
      have hsplit : ∑ j ∈ Finset.Icc 1 (s + 2), gl2SatakePowChi lam c j * gl2ChebUChi lam c (s + 2 - j) =
          (∑ j ∈ Finset.Icc 1 s, gl2SatakePowChi lam c j * gl2ChebUChi lam c (s + 2 - j)) +
          gl2SatakePowChi lam c (s + 1) * gl2ChebUChi lam c 1 +
          gl2SatakePowChi lam c (s + 2) * gl2ChebUChi lam c 0 := by
        rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]; simp
      have hinner : ∑ j ∈ Finset.Icc 1 s, gl2SatakePowChi lam c j * gl2ChebUChi lam c (s + 2 - j) =
          lam * (∑ j ∈ Finset.Icc 1 s, gl2SatakePowChi lam c j * gl2ChebUChi lam c (s + 1 - j)) -
          c * (∑ j ∈ Finset.Icc 1 s, gl2SatakePowChi lam c j * gl2ChebUChi lam c (s - j)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjs : j ≤ s := (Finset.mem_Icc.mp hj).2
        rw [show s + 2 - j = (s - j) + 2 by omega, show s + 1 - j = (s - j) + 1 by omega, gl2ChebUChi]
        ring
      have hih1 : ∑ j ∈ Finset.Icc 1 s, gl2SatakePowChi lam c j * gl2ChebUChi lam c (s + 1 - j) =
          ((s + 1 : ℕ) : ℂ) * gl2ChebUChi lam c (s + 1) -
          gl2SatakePowChi lam c (s + 1) * gl2ChebUChi lam c 0 := by
        have h := ih (s + 1) (by omega)
        rw [Finset.sum_Icc_succ_top (by omega), Nat.sub_self] at h
        linear_combination h
      have hih0 := ih s (by omega)
      have hs2 := gl2SatakePowChi_eq_chebU_sub lam c s
      rw [hsplit, hinner, hih1, hih0, hs2]
      have hg0 : gl2ChebUChi lam c 0 = 1 := rfl
      have hg1 : gl2ChebUChi lam c 1 = lam := rfl
      have hg2 : gl2ChebUChi lam c (s + 2) = lam * gl2ChebUChi lam c (s + 1) - c * gl2ChebUChi lam c s := rfl
      rw [hg0, hg1, hg2]; push_cast; ring

/-- **Global Nebentypus Von Mangoldt Convolution (`Λ_{f,χ} ⍟ λ_f = λ_f · log`, arbitrary `q ≥ 1`):** -/
theorem gl2VonMangoldtChi_convolution_normHeckeCoeffGamma1
    {q : ℕ} [NeZero q] {k : ℤ} {χ : DirichletCharacter ℂ q}
    {f : nebentypusSubmodule q k χ} (hf : IsNebentypusHeckeEigenform q k χ f) (n : ℕ) :
    (gl2VonMangoldtChi q χ f.1 ⍟ normHeckeCoeffGamma1 f.1) n =
      normHeckeCoeffGamma1 f.1 n * (Real.log n : ℂ) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp [LSeries.convolution]
  | one =>
    simp only [LSeries.convolution_def, Nat.divisorsAntidiagonal_one, Finset.sum_singleton]
    simp [gl2VonMangoldtChi, not_isPrimePow_one]
  | prime_pow p r hp hr =>
    simp only [LSeries.convolution_def]
    rw [Nat.sum_divisorsAntidiagonal (f := fun d e => gl2VonMangoldtChi q χ f.1 d * normHeckeCoeffGamma1 f.1 e),
      Nat.divisors_prime_pow hp, Finset.sum_map, Finset.sum_range_succ']
    simp only [Function.Embedding.coeFn_mk]
    have h0 : gl2VonMangoldtChi q χ f.1 (p ^ 0) = 0 := by simp [gl2VonMangoldtChi, not_isPrimePow_one]
    rw [h0, zero_mul, add_zero]
    have hsum_eq : ∑ j ∈ Finset.range r,
        gl2VonMangoldtChi q χ f.1 (p ^ (j + 1)) * normHeckeCoeffGamma1 f.1 (p ^ r / p ^ (j + 1)) =
        (∑ j ∈ Finset.Icc 1 r,
          gl2SatakePowChi (normHeckeCoeffGamma1 f.1 p) (χ (p : ZMod q)) j *
            gl2ChebUChi (normHeckeCoeffGamma1 f.1 p) (χ (p : ZMod q)) (r - j)) * (Real.log p : ℂ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_bij (fun j _ => j + 1)
        (fun j hj => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
        (fun _ _ _ _ h => by omega)
        (fun b hb => ⟨b - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hb; omega),
          by have := Finset.mem_Icc.mp hb; omega⟩)
        (fun j hj => ?_)
      have hjr : j + 1 ≤ r := by have := Finset.mem_range.mp hj; omega
      rw [Nat.pow_div hjr hp.pos, gl2VonMangoldtChi_prime_pow q χ f.1 hp (by omega),
        normHeckeCoeffGamma1_prime_pow_eq_chebUChi hf hp (r - (j + 1))]
      ring
    rw [hsum_eq, sum_gl2SatakePowChi_mul_chebUChi, ← normHeckeCoeffGamma1_prime_pow_eq_chebUChi hf hp r,
      Nat.cast_pow, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast]; ring
  | coprime a b ha hb hcop iha ihb =>
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    simp only [LSeries.convolution_def]
    rw [Nat.sum_divisorsAntidiagonal (f := fun d e => gl2VonMangoldtChi q χ f.1 d * normHeckeCoeffGamma1 f.1 e)]
    have hsplit : ∑ d ∈ (a * b).divisors, gl2VonMangoldtChi q χ f.1 d * normHeckeCoeffGamma1 f.1 (a * b / d) =
        (∑ d ∈ a.divisors, gl2VonMangoldtChi q χ f.1 d * normHeckeCoeffGamma1 f.1 (a * b / d)) +
        (∑ d ∈ b.divisors, gl2VonMangoldtChi q χ f.1 d * normHeckeCoeffGamma1 f.1 (a * b / d)) := by
      have hdisj : Disjoint (a.divisors.erase 1) (b.divisors.erase 1) := by
        rw [Finset.disjoint_left]; intro d hda hdb
        exact (Finset.mem_erase.mp hda).1 (Nat.dvd_one.mp (hcop.gcd_eq_one ▸
          Nat.dvd_gcd (Nat.mem_divisors.mp (Finset.mem_erase.mp hda).2).1
            (Nat.mem_divisors.mp (Finset.mem_erase.mp hdb).2).1))
      have hsub : (a.divisors.erase 1 ∪ b.divisors.erase 1) ⊆ (a * b).divisors := fun d hd => by
        rcases Finset.mem_union.mp hd with h1 | h2
        · exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp (Finset.mem_erase.mp h1).2).1.trans (dvd_mul_right a b), mul_ne_zero ha0 hb0⟩
        · exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp (Finset.mem_erase.mp h2).2).1.trans (dvd_mul_left b a), mul_ne_zero ha0 hb0⟩
      have hzero_out : ∀ d ∈ (a * b).divisors, d ∉ a.divisors.erase 1 ∪ b.divisors.erase 1 →
          gl2VonMangoldtChi q χ f.1 d * normHeckeCoeffGamma1 f.1 (a * b / d) = 0 := fun d hd hnot => by
        by_cases hpp : IsPrimePow d
        · exfalso
          obtain ⟨p, r, hp_nat, hr, rfl⟩ := hpp
          have hp : p.Prime := Nat.prime_iff.mpr hp_nat
          have hdvd : p ^ r ∣ a * b := (Nat.mem_divisors.mp hd).1
          have hne1 : p ^ r ≠ 1 := by have := one_lt_pow₀ hp.one_lt hr.ne'; omega
          rcases hp.dvd_mul.mp ((dvd_pow_self p hr.ne').trans hdvd) with hpa | hpb
          · have hcop_pb : Nat.Coprime (p ^ r) b :=
              (hp.coprime_iff_not_dvd.mpr fun h => hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa h)).pow_left r
            exact hnot (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne1,
              Nat.mem_divisors.mpr ⟨hcop_pb.dvd_of_dvd_mul_right hdvd, ha0⟩⟩))
          · have hcop_pa : Nat.Coprime (p ^ r) a :=
              (hp.coprime_iff_not_dvd.mpr fun h => hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h hpb)).pow_left r
            exact hnot (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne1,
              Nat.mem_divisors.mpr ⟨hcop_pa.dvd_of_dvd_mul_left hdvd, hb0⟩⟩))
        · simp [gl2VonMangoldtChi, hpp]
      rw [← Finset.sum_subset hsub hzero_out, Finset.sum_union hdisj]
      have h1a : gl2VonMangoldtChi q χ f.1 1 * normHeckeCoeffGamma1 f.1 (a * b / 1) = 0 := by
        simp [gl2VonMangoldtChi, not_isPrimePow_one]
      rw [← Finset.add_sum_erase _ _ (Nat.one_mem_divisors.mpr ha0),
        ← Finset.add_sum_erase _ _ (Nat.one_mem_divisors.mpr hb0), h1a, zero_add, zero_add]
    have hA : ∑ d ∈ a.divisors, gl2VonMangoldtChi q χ f.1 d * normHeckeCoeffGamma1 f.1 (a * b / d) =
        (gl2VonMangoldtChi q χ f.1 ⍟ normHeckeCoeffGamma1 f.1) a * normHeckeCoeffGamma1 f.1 b := by
      simp only [LSeries.convolution_def]
      rw [Nat.sum_divisorsAntidiagonal (f := fun d e => gl2VonMangoldtChi q χ f.1 d * normHeckeCoeffGamma1 f.1 e),
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hda : d ∣ a := (Nat.mem_divisors.mp hd).1
      rw [Nat.mul_div_right_comm hda b, normHeckeCoeffGamma1_mul_coprime hf
        (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hda)), mul_assoc]
    have hB : ∑ d ∈ b.divisors, gl2VonMangoldtChi q χ f.1 d * normHeckeCoeffGamma1 f.1 (a * b / d) =
        normHeckeCoeffGamma1 f.1 a * (gl2VonMangoldtChi q χ f.1 ⍟ normHeckeCoeffGamma1 f.1) b := by
      simp only [LSeries.convolution_def]
      rw [Nat.sum_divisorsAntidiagonal (f := fun d e => gl2VonMangoldtChi q χ f.1 d * normHeckeCoeffGamma1 f.1 e),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdb : d ∣ b := (Nat.mem_divisors.mp hd).1
      rw [Nat.mul_div_assoc a hdb, normHeckeCoeffGamma1_mul_coprime hf
        (hcop.coprime_dvd_right (Nat.div_dvd_of_dvd hdb))]; ring
    rw [hsplit, hA, hB, iha, ihb, normHeckeCoeffGamma1_mul_coprime hf hcop, Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.mpr ha0) (Nat.cast_ne_zero.mpr hb0), Complex.ofReal_add]; ring

/-- **Exact Nebentypus Inverse Convolution (`μ_{f,χ} ⍟ λ_f = δ₁`, arbitrary `q ≥ 1`):** -/
theorem gl2MobiusChi_convolution_normHeckeCoeffGamma1
    {q : ℕ} [NeZero q] {k : ℤ} {χ : DirichletCharacter ℂ q}
    {f : nebentypusSubmodule q k χ} (hf : IsNebentypusHeckeEigenform q k χ f) (n : ℕ) :
    (gl2MobiusChi q χ f.1 ⍟ normHeckeCoeffGamma1 f.1) n = if n = 1 then 1 else 0 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp [LSeries.convolution]
  | one =>
    simp only [LSeries.convolution_def, Nat.divisorsAntidiagonal_one, Finset.sum_singleton, ↓reduceIte]
    simp [gl2MobiusChi_one, normHeckeCoeffGamma1_one hf]
  | prime_pow p r hp hr =>
    have hne1 : p ^ r ≠ 1 := by have := one_lt_pow₀ hp.one_lt hr.ne'; omega
    simp only [LSeries.convolution_def, hne1, ↓reduceIte]
    rw [Nat.sum_divisorsAntidiagonal (f := fun d e => gl2MobiusChi q χ f.1 d * normHeckeCoeffGamma1 f.1 e),
      Nat.divisors_prime_pow hp, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    match r with
    | 1 =>
      rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, gl2MobiusChi_one, one_mul,
        gl2MobiusChi_prime_pow q χ f.1 hp zero_lt_one, pow_one, Nat.div_one, Nat.div_self hp.pos,
        normHeckeCoeffGamma1_one hf]; simp
    | s + 2 =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
      have htail : ∑ x ∈ Finset.range s,
          gl2MobiusChi q χ f.1 (p ^ (x + 1 + 1 + 1)) *
            normHeckeCoeffGamma1 f.1 (p ^ (s + 2) / p ^ (x + 1 + 1 + 1)) = 0 :=
        Finset.sum_eq_zero fun x _ => by rw [gl2MobiusChi_prime_pow q χ f.1 hp (by omega)]; simp
      rw [htail, zero_add]
      have hd0 : p ^ (s + 2) / p ^ 0 = p ^ (s + 2) := by simp
      have hd1 : p ^ (s + 2) / p ^ 1 = p ^ (s + 1) := by rw [Nat.pow_div (by omega) hp.pos]; rfl
      have hd2 : p ^ (s + 2) / p ^ 2 = p ^ s := by rw [Nat.pow_div (by omega) hp.pos]; rfl
      rw [hd0, hd1, hd2, pow_zero, gl2MobiusChi_one, one_mul,
        gl2MobiusChi_prime_pow q χ f.1 hp (by omega), gl2MobiusChi_prime_pow q χ f.1 hp (by omega)]
      simp only [Nat.succ_ne_self, ↓reduceIte, normHeckeCoeffGamma1_prime_pow_succ hf hp s]; ring
  | coprime a b ha hb hcop iha ihb =>
    have hne1 : a * b ≠ 1 := by nlinarith
    have ha1 : a ≠ 1 := by omega
    have hb1 : b ≠ 1 := by omega
    simp only [hne1, ↓reduceIte]
    have hconv_mul : (gl2MobiusChi q χ f.1 ⍟ normHeckeCoeffGamma1 f.1) (a * b) =
        (gl2MobiusChi q χ f.1 ⍟ normHeckeCoeffGamma1 f.1) a *
          (gl2MobiusChi q χ f.1 ⍟ normHeckeCoeffGamma1 f.1) b := by
      simp only [LSeries.convolution_def]
      rw [Nat.sum_divisorsAntidiagonal (f := fun d e => gl2MobiusChi q χ f.1 d * normHeckeCoeffGamma1 f.1 e),
        Nat.sum_divisorsAntidiagonal (f := fun d e => gl2MobiusChi q χ f.1 d * normHeckeCoeffGamma1 f.1 e),
        Nat.sum_divisorsAntidiagonal (f := fun d e => gl2MobiusChi q χ f.1 d * normHeckeCoeffGamma1 f.1 e),
        Finset.sum_mul]
      simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']; symm
      refine Finset.sum_bij (fun x : ℕ × ℕ => fun _ => x.1 * x.2) ?_ ?_ ?_ ?_
      · intro x hx
        have h1 := Nat.mem_divisors.mp (Finset.mem_product.mp hx).1
        have h2 := Nat.mem_divisors.mp (Finset.mem_product.mp hx).2
        exact Nat.mem_divisors.mpr ⟨mul_dvd_mul h1.1 h2.1, mul_ne_zero h1.2 h2.2⟩
      · rintro ⟨d₁, d₂⟩ h1 ⟨e₁, e₂⟩ h2 heq
        have hd₁ : d₁ ∣ a := (Nat.mem_divisors.mp (Finset.mem_product.mp h1).1).1
        have hd₂ : d₂ ∣ b := (Nat.mem_divisors.mp (Finset.mem_product.mp h1).2).1
        have he₁ : e₁ ∣ a := (Nat.mem_divisors.mp (Finset.mem_product.mp h2).1).1
        have he₂ : e₂ ∣ b := (Nat.mem_divisors.mp (Finset.mem_product.mp h2).2).1
        have h1' : d₁ = e₁ := Nat.dvd_antisymm
          ((hcop.coprime_dvd_left hd₁ |>.coprime_dvd_right he₂).dvd_of_dvd_mul_right ⟨d₂, heq.symm⟩)
          ((hcop.coprime_dvd_left he₁ |>.coprime_dvd_right hd₂).dvd_of_dvd_mul_right ⟨e₂, heq⟩)
        dsimp only at heq
        have h2' : d₂ = e₂ := Nat.mul_left_cancel
          (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (by omega) he₁)) (by rwa [h1'] at heq)
        exact Prod.ext h1' h2'
      · intro d hd
        have hdvd : d ∣ a * b := (Nat.mem_divisors.mp hd).1
        have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero (Nat.mem_divisors.mp hd).2 hdvd
        refine ⟨(Nat.gcd d a, Nat.gcd d b), Finset.mem_product.mpr ⟨
          Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, by omega⟩,
          Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, by omega⟩⟩, ?_⟩
        dsimp only
        refine Nat.dvd_antisymm
          ((hcop.coprime_dvd_left (Nat.gcd_dvd_right d a) |>.coprime_dvd_right
            (Nat.gcd_dvd_right d b)).mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_left d b)) ?_
        have hg_pos : 0 < d.gcd a := Nat.gcd_pos_of_pos_left a (Nat.pos_of_ne_zero hd0)
        have hcop_div : Nat.Coprime (d / d.gcd a) (a / d.gcd a) := Nat.coprime_div_gcd_div_gcd hg_pos
        have hd_eq : d = d.gcd a * (d / d.gcd a) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d a)).symm
        have ha_eq : a = d.gcd a * (a / d.gcd a) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right d a)).symm
        have hdiv_ab : d / d.gcd a ∣ (a / d.gcd a) * b :=
          (Nat.mul_dvd_mul_iff_left hg_pos).mp (by rw [← hd_eq, ← mul_assoc, ← ha_eq]; exact hdvd)
        have hdiv_gb : d / d.gcd a ∣ d.gcd b :=
          Nat.dvd_gcd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d a)) (hcop_div.dvd_of_dvd_mul_left hdiv_ab)
        calc d = d.gcd a * (d / d.gcd a) := hd_eq
          _ ∣ d.gcd a * d.gcd b := mul_dvd_mul_left (d.gcd a) hdiv_gb
      · rintro ⟨d₁, d₂⟩ hx
        have h1 : d₁ ∣ a := (Nat.mem_divisors.mp (Finset.mem_product.mp hx).1).1
        have h2 : d₂ ∣ b := (Nat.mem_divisors.mp (Finset.mem_product.mp hx).2).1
        have hd₁0 : d₁ ≠ 0 := ne_zero_of_dvd_ne_zero (by omega) h1
        have hd₂0 : d₂ ≠ 0 := ne_zero_of_dvd_ne_zero (by omega) h2
        have hdiv_eq : a * b / (d₁ * d₂) = (a / d₁) * (b / d₂) := by
          obtain ⟨q₁, rfl⟩ := h1; obtain ⟨q₂, rfl⟩ := h2
          rw [Nat.mul_div_cancel_left q₁ (Nat.pos_of_ne_zero hd₁0),
            Nat.mul_div_cancel_left q₂ (Nat.pos_of_ne_zero hd₂0),
            show d₁ * q₁ * (d₂ * q₂) = (d₁ * d₂) * (q₁ * q₂) by ring,
            Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.pos_of_ne_zero hd₁0) (Nat.pos_of_ne_zero hd₂0))]
        rw [hdiv_eq, gl2MobiusChi_mul_coprime q χ f.1 hd₁0 hd₂0 (hcop.coprime_dvd_left h1 |>.coprime_dvd_right h2),
          normHeckeCoeffGamma1_mul_coprime hf
            (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd h1) |>.coprime_dvd_right (Nat.div_dvd_of_dvd h2))]; ring
    rw [hconv_mul, iha, ihb]; simp [ha1, hb1]

/-! ## 2. Standard `Γ₁(q)` `L`-Function, Zero-Deligne Non-Vanishing (`Re s > 2`) & Log-Deriv -/

/-- Standard analytically normalized `Γ₁(q)` `L`-function `L(s, f) := Λ_std(s, f) / G_{q, k}(s)`. -/
noncomputable def gl2LFunctionGamma1 (q : ℕ) [NeZero q] {k : ℤ} (hk : 0 < k)
    (f : CuspForm (Gamma1 q) k) (s : ℂ) : ℂ :=
  completedLStdGamma1 q hk f s / gl2GammaFactor q k s

lemma hasSum_gl2LFunctionGamma1 {q : ℕ} [NeZero q] {k : ℤ} (hk : 0 < k)
    (f : CuspForm (Gamma1 q) k) {s : ℂ} (hs : (3 / 2 : ℝ) < s.re) :
    HasSum (fun n : ℕ => LSeries.term (normHeckeCoeffGamma1 f) s n) (gl2LFunctionGamma1 q hk f s) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hgam : gl2GammaFactor q k s ≠ 0 := gl2GammaFactor_ne_zero (by linarith)
  refine ((hasSum_completedLStdGamma1 q hk f hs).div_const (gl2GammaFactor q k s)).congr_fun fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term, normHeckeCoeffGamma1]
  · simp only [LSeries.term, hn, ↓reduceIte]
    change normHeckeCoeffGamma1 f n / (n : ℂ) ^ s =
      gl2GammaFactor q k s * normHeckeCoeffGamma1 f n / (n : ℂ) ^ s / gl2GammaFactor q k s
    rw [div_right_comm, mul_div_cancel_left₀ _ hgam]

theorem gl2LFunctionGamma1_eq_LSeries {q : ℕ} [NeZero q] {k : ℤ} (hk : 0 < k)
    (f : CuspForm (Gamma1 q) k) {s : ℂ} (hs : (3 / 2 : ℝ) < s.re) :
    gl2LFunctionGamma1 q hk f s = LSeries (normHeckeCoeffGamma1 f) s :=
  (hasSum_gl2LFunctionGamma1 hk f hs).tsum_eq.symm

/-- Zero-Deligne absolute `LSeries` summability for `‖g n‖ ≤ τ(n) √n` on `Re s > 2`. -/
lemma lSeriesSummable_of_le_divisors_mul_sqrt {g : ℕ → ℂ}
    (hg : ∀ n : ℕ, ‖g n‖ ≤ ((Nat.divisors n).card : ℝ) * Real.sqrt (n : ℝ))
    {s : ℂ} (hs : (2 : ℝ) < s.re) :
    LSeriesSummable g s := by
  have hsum : Summable (fun n : ℕ => 2 * (n : ℝ) ^ ((1 : ℝ) - s.re)) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left 2
  refine Summable.of_norm_bounded (g := fun n => 2 * (n : ℝ) ^ ((1 : ℝ) - s.re)) hsum fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]; positivity
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
  have hτ : ‖g n‖ ≤ 2 * (n : ℝ) := by
    calc ‖g n‖ ≤ (2 * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) :=
          (hg n).trans (mul_le_mul_of_nonneg_right (card_divisors_le_two_sqrt n) (Real.sqrt_nonneg _))
      _ = 2 * (n : ℝ) := by rw [mul_assoc, Real.mul_self_sqrt hnpos.le]
  calc ‖g n‖ / (n : ℝ) ^ s.re ≤ (2 * (n : ℝ)) / (n : ℝ) ^ s.re := by gcongr
    _ = 2 * (n : ℝ) ^ ((1 : ℝ) - s.re) := by
        rw [mul_div_assoc, show (n : ℝ) / (n : ℝ) ^ s.re = (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ s.re by simp,
          ← Real.rpow_sub hnpos]

lemma abscissaOfAbsConv_normHeckeCoeffGamma1_le {q : ℕ} [NeZero q] {k : ℤ}
    {χ : DirichletCharacter ℂ q} {f : nebentypusSubmodule q k χ}
    (hf : IsNebentypusHeckeEigenform q k χ f) :
    LSeries.abscissaOfAbsConv (normHeckeCoeffGamma1 f.1) ≤ (2 : ℝ) :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun x hx =>
    lSeriesSummable_of_le_divisors_mul_sqrt (norm_normHeckeCoeffGamma1_le_divisors_mul_sqrt hf)
      (by simpa using hx)

/-- Zero-Deligne absolute `LSeries` summability of `Λ_{f,χ}` on `Re s > 3/2`. -/
lemma lSeriesSummable_gl2VonMangoldtChi {q : ℕ} [NeZero q] {k : ℤ}
    {χ : DirichletCharacter ℂ q} {f : nebentypusSubmodule q k χ}
    (hf : IsNebentypusHeckeEigenform q k χ f) {s : ℂ} (hs : (3 / 2 : ℝ) < s.re) :
    LSeriesSummable (gl2VonMangoldtChi q χ f.1) s := by
  have hvm : LSeriesSummable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) (s - 1 / 2) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simp; linarith)
  refine Summable.of_norm_bounded
    (g := fun n => 2 * ‖LSeries.term (fun m => (ArithmeticFunction.vonMangoldt m : ℂ)) (s - 1 / 2) n‖)
    (hvm.norm.mul_left 2) fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div, norm_div,
    Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
    Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.norm_real,
    Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  have hsub : (s - 1 / 2 : ℂ).re = s.re - 1 / 2 := by simp
  rw [hsub, Real.rpow_sub hnpos, div_div_eq_mul_div, ← Real.sqrt_eq_rpow]
  calc ‖gl2VonMangoldtChi q χ f.1 n‖ / (n : ℝ) ^ s.re
      ≤ (2 * Real.sqrt (n : ℝ) * Λ n) / (n : ℝ) ^ s.re := by
        gcongr; exact norm_gl2VonMangoldtChi_le_two_sqrt_mul_vonMangoldt hf n
    _ = 2 * (Λ n * Real.sqrt (n : ℝ) / (n : ℝ) ^ s.re) := by ring

/-- **Zero-Deligne Exact Inverse Identity (`Re s > 2`):** -/
theorem gl2LFunctionGamma1_mul_mobius_eq_one {q : ℕ} [NeZero q] {k : ℤ} (hk : 0 < k)
    {χ : DirichletCharacter ℂ q} {f : nebentypusSubmodule q k χ}
    (hf : IsNebentypusHeckeEigenform q k χ f) {s : ℂ} (hs : (2 : ℝ) < s.re) :
    LSeries (gl2MobiusChi q χ f.1) s * gl2LFunctionGamma1 q hk f.1 s = 1 := by
  rw [gl2LFunctionGamma1_eq_LSeries hk f.1 (by linarith),
    ← LSeries_convolution'
      (lSeriesSummable_of_le_divisors_mul_sqrt (norm_gl2MobiusChi_le_divisors_mul_sqrt hf) hs)
      (lSeriesSummable_of_le_divisors_mul_sqrt (norm_normHeckeCoeffGamma1_le_divisors_mul_sqrt hf) hs)]
  have heq : (gl2MobiusChi q χ f.1 ⍟ normHeckeCoeffGamma1 f.1) = fun n => if n = 1 then (1 : ℂ) else 0 :=
    funext (gl2MobiusChi_convolution_normHeckeCoeffGamma1 hf)
  rw [heq, LSeries, tsum_eq_single 1]
  · simp [LSeries.term]
  · intro n hn; simp [LSeries.term, hn]

theorem gl2LFunctionGamma1_ne_zero_of_re_gt_two {q : ℕ} [NeZero q] {k : ℤ} (hk : 0 < k)
    {χ : DirichletCharacter ℂ q} {f : nebentypusSubmodule q k χ}
    (hf : IsNebentypusHeckeEigenform q k χ f) {s : ℂ} (hs : (2 : ℝ) < s.re) :
    gl2LFunctionGamma1 q hk f.1 s ≠ 0 := fun h0 => by
  have h1 := gl2LFunctionGamma1_mul_mobius_eq_one hk hf hs
  rw [h0, mul_zero] at h1; exact zero_ne_one h1

theorem completedLStdGamma1_ne_zero_of_re_gt_two {q : ℕ} [NeZero q] {k : ℤ} (hk : 0 < k)
    {χ : DirichletCharacter ℂ q} {f : nebentypusSubmodule q k χ}
    (hf : IsNebentypusHeckeEigenform q k χ f) {s : ℂ} (hs : (2 : ℝ) < s.re) :
    completedLStdGamma1 q hk f.1 s ≠ 0 := fun h0 => by
  have hL := gl2LFunctionGamma1_ne_zero_of_re_gt_two hk hf hs
  simp [gl2LFunctionGamma1, h0] at hL

/-- **Zero-Deligne Nebentypus Logarithmic Derivative Identity (`Re s > 2`):**
`-logDeriv (gl2LFunctionGamma1 q hk f.1) s = LSeries (gl2VonMangoldtChi q χ f.1) s`. -/
theorem neg_logDeriv_gl2LFunctionGamma1_eq_LSeries {q : ℕ} [NeZero q] {k : ℤ} (hk : 0 < k)
    {χ : DirichletCharacter ℂ q} {f : nebentypusSubmodule q k χ}
    (hf : IsNebentypusHeckeEigenform q k χ f) {s : ℂ} (hs : (2 : ℝ) < s.re) :
    -logDeriv (gl2LFunctionGamma1 q hk f.1) s = LSeries (gl2VonMangoldtChi q χ f.1) s := by
  have hL_ne : gl2LFunctionGamma1 q hk f.1 s ≠ 0 := gl2LFunctionGamma1_ne_zero_of_re_gt_two hk hf hs
  have heq_nhds : gl2LFunctionGamma1 q hk f.1 =ᶠ[nhds s] LSeries (normHeckeCoeffGamma1 f.1) := by
    have hopen : IsOpen {z : ℂ | (3 / 2 : ℝ) < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by change (3 / 2 : ℝ) < s.re; linarith)] with z hz
    exact gl2LFunctionGamma1_eq_LSeries hk f.1 hz
  have habs : LSeries.abscissaOfAbsConv (normHeckeCoeffGamma1 f.1) < s.re :=
    lt_of_le_of_lt (abscissaOfAbsConv_normHeckeCoeffGamma1_le hf) (by exact_mod_cast hs)
  have hderiv : deriv (gl2LFunctionGamma1 q hk f.1) s = -LSeries (LSeries.logMul (normHeckeCoeffGamma1 f.1)) s := by
    rw [heq_nhds.deriv_eq, LSeries_deriv habs]
  have hlogMul_eq : LSeries.logMul (normHeckeCoeffGamma1 f.1) =
      gl2VonMangoldtChi q χ f.1 ⍟ normHeckeCoeffGamma1 f.1 := by
    ext n
    rw [LSeries.logMul, gl2VonMangoldtChi_convolution_normHeckeCoeffGamma1 hf n,
      ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n), mul_comm]
  rw [logDeriv_apply, hderiv, neg_div, neg_neg, hlogMul_eq,
    LSeries_convolution' (lSeriesSummable_gl2VonMangoldtChi hf (by linarith))
      (lSeriesSummable_of_le_divisors_mul_sqrt (norm_normHeckeCoeffGamma1_le_divisors_mul_sqrt hf) hs),
    ← gl2LFunctionGamma1_eq_LSeries hk f.1 (by linarith), mul_div_cancel_right₀ _ hL_ne]

/-! ## 3. Concrete Non-Vacuity Witness -/

/-- Witness: `Δ ∈ S₁₂(Γ₁(1), 1)` satisfies `L(5/2, Δ) ≠ 0` and `-L'/L(5/2, Δ) = LSeries Λ_Δ (5/2)`
with ZERO Deligne! -/
example :
    gl2LFunctionGamma1 1 (by decide : (0 : ℤ) < 12) discriminantGamma1 (5 / 2 : ℂ) ≠ 0 ∧
      -logDeriv (gl2LFunctionGamma1 1 (by decide : (0 : ℤ) < 12) discriminantGamma1) (5 / 2 : ℂ) =
        LSeries (gl2VonMangoldtChi 1 1 discriminantGamma1) (5 / 2 : ℂ) := by
  have hΔ := isNebentypusHeckeNewform_discriminantGamma1.toIsNebentypusHeckeEigenform
  have hre : (2 : ℝ) < (5 / 2 : ℂ).re := by norm_num
  exact ⟨gl2LFunctionGamma1_ne_zero_of_re_gt_two (by decide) hΔ hre,
    neg_logDeriv_gl2LFunctionGamma1_eq_LSeries (by decide) hΔ hre⟩

end Foundations.LibGL2Gamma1.ExplicitFormula
