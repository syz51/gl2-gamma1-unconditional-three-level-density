/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-GL2` :
Pure-Mathlib global Dirichlet convolutions (`Λ_f ⍟ λ_f = λ_f · log`, Kowalski–Michel Lemma 9
inverse `μ_f ⍟ λ_f = δ₁`, and this paper prime-power square factorization), standard `L`-function
`gl2LFunction`, non-vanishing on `Re s > 3/2`, and the exact logarithmic derivative identity
`-logDeriv (gl2LFunction q hk f) s = LSeries (gl2VonMangoldt q f) s`.
-/
import Foundations.LibGL2.GL2HeckeSatake
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Deriv

set_option autoImplicit false

namespace Foundations.LibGL2

open Complex UpperHalfPlane ModularForm CongruenceSubgroup Filter Set
open FormalMath.ModularForms
open scoped BigOperators Real ArithmeticFunction LSeries.notation

/-! ## 1. Exact Global `GL₂` Von Mangoldt, Möbius & Square Convolutions -/

/-- Key Chebyshev convolution identity: `∑_{j=1}^m c_j u_{m-j} = m · u_m`. -/
private lemma sum_gl2SatakePow_mul_chebU (lam : ℂ) (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, gl2SatakePow lam j * gl2ChebU lam (m - j) = (m : ℂ) * gl2ChebU lam m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => simp
    | 1 => simp [gl2SatakePow, gl2ChebU]
    | s + 2 =>
      have hsplit : ∑ j ∈ Finset.Icc 1 (s + 2), gl2SatakePow lam j * gl2ChebU lam (s + 2 - j) =
          (∑ j ∈ Finset.Icc 1 s, gl2SatakePow lam j * gl2ChebU lam (s + 2 - j)) +
          gl2SatakePow lam (s + 1) * gl2ChebU lam 1 + gl2SatakePow lam (s + 2) * gl2ChebU lam 0 := by
        rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
        simp
      have hinner : ∑ j ∈ Finset.Icc 1 s, gl2SatakePow lam j * gl2ChebU lam (s + 2 - j) =
          lam * (∑ j ∈ Finset.Icc 1 s, gl2SatakePow lam j * gl2ChebU lam (s + 1 - j)) -
          ∑ j ∈ Finset.Icc 1 s, gl2SatakePow lam j * gl2ChebU lam (s - j) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjs : j ≤ s := (Finset.mem_Icc.mp hj).2
        have hsub : s + 2 - j = (s - j) + 2 := by omega
        have hsub1 : s + 1 - j = (s - j) + 1 := by omega
        rw [hsub, hsub1, gl2ChebU]; ring
      have hih1 : ∑ j ∈ Finset.Icc 1 s, gl2SatakePow lam j * gl2ChebU lam (s + 1 - j) =
          ((s + 1 : ℕ) : ℂ) * gl2ChebU lam (s + 1) - gl2SatakePow lam (s + 1) * gl2ChebU lam 0 := by
        have h := ih (s + 1) (by omega)
        rw [Finset.sum_Icc_succ_top (by omega), Nat.sub_self] at h
        linear_combination h
      have hih0 := ih s (by omega)
      have hrel : ∀ n : ℕ, gl2SatakePow lam (n + 1) =
          gl2ChebU lam (n + 1) - (if n = 0 then 0 else gl2ChebU lam (n - 1)) := by
        intro n
        induction n using Nat.strong_induction_on with
        | ind n ihn =>
          match n with
          | 0 => simp [gl2SatakePow, gl2ChebU]
          | 1 => simp [gl2SatakePow, gl2ChebU]; ring
          | t + 2 =>
            have h1 := ihn (t + 1) (by omega)
            have h0 := ihn t (by omega)
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h1 ⊢
            change lam * gl2SatakePow lam (t + 2) - gl2SatakePow lam (t + 1) =
              (lam * gl2ChebU lam (t + 2) - gl2ChebU lam (t + 1)) - gl2ChebU lam (t + 1)
            rw [h1, h0]
            cases t with
            | zero => simp [gl2ChebU]; ring
            | succ u => simp [gl2ChebU]; ring
      have hs2 : gl2SatakePow lam (s + 2) = gl2ChebU lam (s + 2) - gl2ChebU lam s := by
        simpa using hrel (s + 1)
      rw [hsplit, hinner, hih1, hih0, hs2]
      have hg0 : gl2ChebU lam 0 = 1 := rfl
      have hg1 : gl2ChebU lam 1 = lam := rfl
      have hg2 : gl2ChebU lam (s + 2) = lam * gl2ChebU lam (s + 1) - gl2ChebU lam s := rfl
      rw [hg0, hg1, hg2]
      push_cast; ring

/-- **Global `GL₂` Von Mangoldt Dirichlet Convolution (`Λ_f ⍟ λ_f = λ_f · log`):** -/
theorem gl2VonMangoldt_convolution_normHeckeCoeff
    {q : ℕ} [NeZero q] (hsqf : Squarefree q) {k : ℤ}
    {f : CuspForm (Gamma0 q) k} (hf : IsNormalizedNewform q k f) (n : ℕ) :
    (gl2VonMangoldt q f ⍟ normHeckeCoeff f) n = normHeckeCoeff f n * (Real.log n : ℂ) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp [LSeries.convolution]
  | one =>
    simp only [LSeries.convolution_def, Nat.divisorsAntidiagonal_one, Finset.sum_singleton]
    simp [gl2VonMangoldt, not_isPrimePow_one]
  | prime_pow p r hp hr =>
    simp only [LSeries.convolution_def]
    rw [Nat.sum_divisorsAntidiagonal (f := fun d e => gl2VonMangoldt q f d * normHeckeCoeff f e),
      Nat.divisors_prime_pow hp, Finset.sum_map, Finset.sum_range_succ']
    simp only [Function.Embedding.coeFn_mk]
    have h0 : gl2VonMangoldt q f (p ^ 0) = 0 := by simp [gl2VonMangoldt, not_isPrimePow_one]
    rw [h0, zero_mul, add_zero]
    have hsum_eq : ∑ j ∈ Finset.range r,
        gl2VonMangoldt q f (p ^ (j + 1)) * normHeckeCoeff f (p ^ r / p ^ (j + 1)) =
        (∑ j ∈ Finset.Icc 1 r,
          (if p ∣ q then normHeckeCoeff f p ^ j else gl2SatakePow (normHeckeCoeff f p) j) *
            normHeckeCoeff f (p ^ (r - j))) * (Real.log p : ℂ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_bij (fun j _ => j + 1) (fun j hj => Finset.mem_Icc.mpr ⟨by omega, by
        have := Finset.mem_range.mp hj; omega⟩) (fun _ _ _ _ h => by omega)
        (fun b hb => ⟨b - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hb; omega), by
          have := Finset.mem_Icc.mp hb; omega⟩) (fun j hj => ?_)
      have hjr : j + 1 ≤ r := by have := Finset.mem_range.mp hj; omega
      rw [Nat.pow_div hjr hp.pos, gl2VonMangoldt_prime_pow q f hp (by omega)]
      ring
    rw [hsum_eq, Nat.cast_pow, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast, ← mul_assoc]
    congr 1
    by_cases hpq : p ∣ q
    · simp only [hpq, ↓reduceIte]
      have hterm : ∀ j ∈ Finset.Icc 1 r,
          normHeckeCoeff f p ^ j * normHeckeCoeff f (p ^ (r - j)) = normHeckeCoeff f (p ^ r) := fun j hj => by
        rw [normHeckeCoeff_prime_pow_ramified hsqf hf hp hpq (r - j),
          normHeckeCoeff_prime_pow_ramified hsqf hf hp hpq r, ← pow_add,
          Nat.add_sub_of_le (Finset.mem_Icc.mp hj).2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
        mul_comm]
    · simp only [hpq, ↓reduceIte]
      have hterm : ∀ j ∈ Finset.Icc 1 r,
          gl2SatakePow (normHeckeCoeff f p) j * normHeckeCoeff f (p ^ (r - j)) =
          gl2SatakePow (normHeckeCoeff f p) j * gl2ChebU (normHeckeCoeff f p) (r - j) := fun j _ => by
        rw [normHeckeCoeff_prime_pow_eq_chebU hf hp hpq]
      rw [Finset.sum_congr rfl hterm, sum_gl2SatakePow_mul_chebU,
        normHeckeCoeff_prime_pow_eq_chebU hf hp hpq r, mul_comm]
  | coprime a b ha hb hcop iha ihb =>
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    simp only [LSeries.convolution_def]
    rw [Nat.sum_divisorsAntidiagonal (f := fun d e => gl2VonMangoldt q f d * normHeckeCoeff f e)]
    have hsplit : ∑ d ∈ (a * b).divisors, gl2VonMangoldt q f d * normHeckeCoeff f (a * b / d) =
        (∑ d ∈ a.divisors, gl2VonMangoldt q f d * normHeckeCoeff f (a * b / d)) +
        (∑ d ∈ b.divisors, gl2VonMangoldt q f d * normHeckeCoeff f (a * b / d)) := by
      have hdisj : Disjoint (a.divisors.erase 1) (b.divisors.erase 1) := by
        rw [Finset.disjoint_left]
        intro d hda hdb
        have hd1 : d ≠ 1 := (Finset.mem_erase.mp hda).1
        have hda' : d ∣ a := (Nat.mem_divisors.mp (Finset.mem_erase.mp hda).2).1
        have hdb' : d ∣ b := (Nat.mem_divisors.mp (Finset.mem_erase.mp hdb).2).1
        exact hd1 (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hda' hdb'))
      have hsub : (a.divisors.erase 1 ∪ b.divisors.erase 1) ⊆ (a * b).divisors := by
        intro d hd
        rcases Finset.mem_union.mp hd with h1 | h2
        · exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp (Finset.mem_erase.mp h1).2).1.trans (dvd_mul_right a b), mul_ne_zero ha0 hb0⟩
        · exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp (Finset.mem_erase.mp h2).2).1.trans (dvd_mul_left b a), mul_ne_zero ha0 hb0⟩
      have hzero_out : ∀ d ∈ (a * b).divisors, d ∉ a.divisors.erase 1 ∪ b.divisors.erase 1 →
          gl2VonMangoldt q f d * normHeckeCoeff f (a * b / d) = 0 := by
        intro d hd hnot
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
        · simp [gl2VonMangoldt, hpp]
      rw [← Finset.sum_subset hsub hzero_out, Finset.sum_union hdisj]
      have h1a : gl2VonMangoldt q f 1 * normHeckeCoeff f (a * b / 1) = 0 := by
        simp [gl2VonMangoldt, not_isPrimePow_one]
      have h1_mem_a : (1 : ℕ) ∈ a.divisors := Nat.one_mem_divisors.mpr ha0
      have h1_mem_b : (1 : ℕ) ∈ b.divisors := Nat.one_mem_divisors.mpr hb0
      rw [← Finset.add_sum_erase _ _ h1_mem_a, ← Finset.add_sum_erase _ _ h1_mem_b, h1a, zero_add, zero_add]
    have hA : ∑ d ∈ a.divisors, gl2VonMangoldt q f d * normHeckeCoeff f (a * b / d) =
        (gl2VonMangoldt q f ⍟ normHeckeCoeff f) a * normHeckeCoeff f b := by
      simp only [LSeries.convolution_def]
      rw [Nat.sum_divisorsAntidiagonal (f := fun d e => gl2VonMangoldt q f d * normHeckeCoeff f e), Finset.sum_mul]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hda : d ∣ a := (Nat.mem_divisors.mp hd).1
      rw [Nat.mul_div_right_comm hda b, normHeckeCoeff_mul_coprime_all hsqf hf
        (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hda)), mul_assoc]
    have hB : ∑ d ∈ b.divisors, gl2VonMangoldt q f d * normHeckeCoeff f (a * b / d) =
        normHeckeCoeff f a * (gl2VonMangoldt q f ⍟ normHeckeCoeff f) b := by
      simp only [LSeries.convolution_def]
      rw [Nat.sum_divisorsAntidiagonal (f := fun d e => gl2VonMangoldt q f d * normHeckeCoeff f e), Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdb : d ∣ b := (Nat.mem_divisors.mp hd).1
      rw [Nat.mul_div_assoc a hdb, normHeckeCoeff_mul_coprime_all hsqf hf
        (hcop.coprime_dvd_right (Nat.div_dvd_of_dvd hdb))]
      ring
    rw [hsplit, hA, hB, iha, ihb, normHeckeCoeff_mul_coprime_all hsqf hf hcop,
      Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr ha0) (Nat.cast_ne_zero.mpr hb0),
      Complex.ofReal_add]
    ring

/-- **Kowalski–Michel Lemma 9 Exact Inverse Convolution (`μ_f ⍟ λ_f = δ₁`):** -/
theorem gl2Mobius_convolution_normHeckeCoeff
    {q : ℕ} [NeZero q] (hsqf : Squarefree q) {k : ℤ}
    {f : CuspForm (Gamma0 q) k} (hf : IsNormalizedNewform q k f) (n : ℕ) :
    (gl2Mobius q f ⍟ normHeckeCoeff f) n = if n = 1 then 1 else 0 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp [LSeries.convolution]
  | one =>
    simp only [LSeries.convolution_def, Nat.divisorsAntidiagonal_one, Finset.sum_singleton, ↓reduceIte]
    simp [gl2Mobius_one, normHeckeCoeff_one hf]
  | prime_pow p r hp hr =>
    have hne1 : p ^ r ≠ 1 := by have := one_lt_pow₀ hp.one_lt hr.ne'; omega
    simp only [LSeries.convolution_def, hne1, ↓reduceIte]
    rw [Nat.sum_divisorsAntidiagonal (f := fun d e => gl2Mobius q f d * normHeckeCoeff f e),
      Nat.divisors_prime_pow hp, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    match r with
    | 1 =>
      rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, gl2Mobius_one, one_mul,
        gl2Mobius_prime_pow q f hp zero_lt_one, pow_one, Nat.div_one, Nat.div_self hp.pos,
        normHeckeCoeff_one hf]
      simp
    | s + 2 =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
      have htail : ∑ x ∈ Finset.range s,
          gl2Mobius q f (p ^ (x + 1 + 1 + 1)) * normHeckeCoeff f (p ^ (s + 2) / p ^ (x + 1 + 1 + 1)) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [gl2Mobius_prime_pow q f hp (by omega)]
        simp
      rw [htail, zero_add]
      have hd0 : p ^ (s + 2) / p ^ 0 = p ^ (s + 2) := by simp
      have hd1 : p ^ (s + 2) / p ^ 1 = p ^ (s + 1) := by rw [Nat.pow_div (by omega) hp.pos]; rfl
      have hd2 : p ^ (s + 2) / p ^ 2 = p ^ s := by rw [Nat.pow_div (by omega) hp.pos]; rfl
      rw [hd0, hd1, hd2, pow_zero, gl2Mobius_one, one_mul,
        gl2Mobius_prime_pow q f hp (by omega), gl2Mobius_prime_pow q f hp (by omega)]
      simp only [Nat.succ_ne_self, ↓reduceIte, true_and]
      by_cases hpq : p ∣ q
      · simp only [hpq, not_true_eq_false, ↓reduceIte, zero_mul, zero_add]
        rw [normHeckeCoeff_prime_pow_ramified hsqf hf hp hpq (s + 2),
          normHeckeCoeff_prime_pow_ramified hsqf hf hp hpq (s + 1)]
        ring
      · simp only [hpq, not_false_eq_true, ↓reduceIte, one_mul]
        rw [normHeckeCoeff_prime_pow_succ hf hp hpq s]; ring
  | coprime a b ha hb hcop iha ihb =>
    have hne1 : a * b ≠ 1 := by nlinarith
    have ha1 : a ≠ 1 := by omega
    have hb1 : b ≠ 1 := by omega
    simp only [hne1, ↓reduceIte]
    have hconv_mul : (gl2Mobius q f ⍟ normHeckeCoeff f) (a * b) =
        (gl2Mobius q f ⍟ normHeckeCoeff f) a * (gl2Mobius q f ⍟ normHeckeCoeff f) b := by
      simp only [LSeries.convolution_def]
      rw [Nat.sum_divisorsAntidiagonal (f := fun d e => gl2Mobius q f d * normHeckeCoeff f e),
        Nat.sum_divisorsAntidiagonal (f := fun d e => gl2Mobius q f d * normHeckeCoeff f e),
        Nat.sum_divisorsAntidiagonal (f := fun d e => gl2Mobius q f d * normHeckeCoeff f e),
        Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      symm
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
        have h2' : d₂ = e₂ := Nat.mul_left_cancel (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (by omega) he₁))
          (by rwa [h1'] at heq)
        exact Prod.ext h1' h2'
      · intro d hd
        have hdvd : d ∣ a * b := (Nat.mem_divisors.mp hd).1
        have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero (Nat.mem_divisors.mp hd).2 hdvd
        refine ⟨(Nat.gcd d a, Nat.gcd d b), Finset.mem_product.mpr ⟨
          Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, by omega⟩,
          Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, by omega⟩⟩, ?_⟩
        dsimp only
        refine Nat.dvd_antisymm ?_ ?_
        · exact (hcop.coprime_dvd_left (Nat.gcd_dvd_right d a) |>.coprime_dvd_right
            (Nat.gcd_dvd_right d b)).mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_left d b)
        · have hg_pos : 0 < d.gcd a := Nat.gcd_pos_of_pos_left a (Nat.pos_of_ne_zero hd0)
          have hcop_div : Nat.Coprime (d / d.gcd a) (a / d.gcd a) :=
            Nat.coprime_div_gcd_div_gcd hg_pos
          have hd_eq : d = d.gcd a * (d / d.gcd a) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d a)).symm
          have ha_eq : a = d.gcd a * (a / d.gcd a) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right d a)).symm
          have hdiv_ab : d / d.gcd a ∣ (a / d.gcd a) * b := by
            have h' : d.gcd a * (d / d.gcd a) ∣ d.gcd a * ((a / d.gcd a) * b) := by
              rw [← hd_eq, ← mul_assoc, ← ha_eq]; exact hdvd
            exact (Nat.mul_dvd_mul_iff_left hg_pos).mp h'
          have hdiv_b : d / d.gcd a ∣ b := hcop_div.dvd_of_dvd_mul_left hdiv_ab
          have hdiv_d : d / d.gcd a ∣ d := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d a)
          have hdiv_gb : d / d.gcd a ∣ d.gcd b := Nat.dvd_gcd hdiv_d hdiv_b
          calc d = d.gcd a * (d / d.gcd a) := hd_eq
            _ ∣ d.gcd a * d.gcd b := mul_dvd_mul_left (d.gcd a) hdiv_gb
      · rintro ⟨d₁, d₂⟩ hx
        have h1 : d₁ ∣ a := (Nat.mem_divisors.mp (Finset.mem_product.mp hx).1).1
        have h2 : d₂ ∣ b := (Nat.mem_divisors.mp (Finset.mem_product.mp hx).2).1
        have hd₁0 : d₁ ≠ 0 := ne_zero_of_dvd_ne_zero (by omega) h1
        have hd₂0 : d₂ ≠ 0 := ne_zero_of_dvd_ne_zero (by omega) h2
        have hcop_d : Nat.Coprime d₁ d₂ := hcop.coprime_dvd_left h1 |>.coprime_dvd_right h2
        have hcop_q : Nat.Coprime (a / d₁) (b / d₂) :=
          hcop.coprime_dvd_left (Nat.div_dvd_of_dvd h1) |>.coprime_dvd_right (Nat.div_dvd_of_dvd h2)
        have hdiv_eq : a * b / (d₁ * d₂) = (a / d₁) * (b / d₂) := by
          obtain ⟨q₁, rfl⟩ := h1
          obtain ⟨q₂, rfl⟩ := h2
          rw [Nat.mul_div_cancel_left q₁ (Nat.pos_of_ne_zero hd₁0),
            Nat.mul_div_cancel_left q₂ (Nat.pos_of_ne_zero hd₂0),
            show d₁ * q₁ * (d₂ * q₂) = (d₁ * d₂) * (q₁ * q₂) by ring,
            Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.pos_of_ne_zero hd₁0) (Nat.pos_of_ne_zero hd₂0))]
        rw [hdiv_eq, gl2Mobius_mul_coprime q f hd₁0 hd₂0 hcop_d,
          normHeckeCoeff_mul_coprime_all hsqf hf hcop_q]; ring
    rw [hconv_mul, iha, ihb]
    simp [ha1, hb1]

/-- Exact Clebsch–Gordan product for Chebyshev `U_a * U_b = ∑_{t=0}^{min a b} U_{a+b-2t}`. -/
private lemma gl2ChebU_mul (lam : ℂ) (a b : ℕ) :
    gl2ChebU lam a * gl2ChebU lam b =
      ∑ t ∈ Finset.range (min a b + 1), gl2ChebU lam (a + b - 2 * t) := by
  induction a using Nat.strong_induction_on with
  | ind a iha =>
    match a with
    | 0 => simp [gl2ChebU]
    | 1 =>
      cases b with
      | zero => simp [gl2ChebU]
      | succ b' =>
        rw [min_eq_left (by omega : 1 ≤ b' + 1), Finset.sum_range_succ, Finset.sum_range_one]
        rw [show 1 + (b' + 1) - 2 * 0 = b' + 2 by omega, show 1 + (b' + 1) - 2 * 1 = b' by omega]
        rw [gl2ChebU, gl2ChebU]; ring
    | u + 2 =>
      have hrec : gl2ChebU lam (u + 2) * gl2ChebU lam b =
          lam * (gl2ChebU lam (u + 1) * gl2ChebU lam b) - gl2ChebU lam u * gl2ChebU lam b := by
        rw [gl2ChebU]; ring
      rw [hrec, iha (u + 1) (by omega), iha u (by omega), Finset.mul_sum]
      have hstep : ∀ n : ℕ, lam * gl2ChebU lam n =
          gl2ChebU lam (n + 1) + (if n = 0 then 0 else gl2ChebU lam (n - 1)) := fun n => by
        cases n with
        | zero => simp [gl2ChebU]
        | succ n' => simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; rw [gl2ChebU]; ring
      simp_rw [hstep, Finset.sum_add_distrib]
      by_cases hbu : b ≤ u
      · rw [min_eq_right hbu, min_eq_right (by omega : b ≤ u + 1), min_eq_right (by omega : b ≤ u + 2)]
        have h1 : ∑ t ∈ Finset.range (b + 1), gl2ChebU lam (u + 1 + b - 2 * t + 1) =
            ∑ t ∈ Finset.range (b + 1), gl2ChebU lam (u + 2 + b - 2 * t) :=
          Finset.sum_congr rfl fun t ht => by have := Finset.mem_range.mp ht; congr 1; omega
        have h2 : ∑ t ∈ Finset.range (b + 1),
            (if u + 1 + b - 2 * t = 0 then 0 else gl2ChebU lam (u + 1 + b - 2 * t - 1)) =
            ∑ t ∈ Finset.range (b + 1), gl2ChebU lam (u + b - 2 * t) :=
          Finset.sum_congr rfl fun t ht => by
            have := Finset.mem_range.mp ht
            simp only [show u + 1 + b - 2 * t ≠ 0 by omega, ↓reduceIte]; congr 1; omega
        rw [h1, h2, add_sub_cancel_right]
      · by_cases hbu1 : b = u + 1
        · subst hbu1
          rw [min_eq_left (by omega : u ≤ u + 1), min_self, min_eq_right (by omega : u + 1 ≤ u + 2)]
          have h1 : ∑ t ∈ Finset.range (u + 1 + 1), gl2ChebU lam (u + 1 + (u + 1) - 2 * t + 1) =
              ∑ t ∈ Finset.range (u + 1 + 1), gl2ChebU lam (u + 2 + (u + 1) - 2 * t) :=
            Finset.sum_congr rfl fun t ht => by have := Finset.mem_range.mp ht; congr 1; omega
          rw [h1, Finset.sum_range_succ (f := fun t => if u + 1 + (u + 1) - 2 * t = 0 then 0 else _)]
          simp only [show u + 1 + (u + 1) - 2 * (u + 1) = 0 by omega, ↓reduceIte, add_zero]
          have h2 : ∑ t ∈ Finset.range (u + 1),
              (if u + 1 + (u + 1) - 2 * t = 0 then 0 else gl2ChebU lam (u + 1 + (u + 1) - 2 * t - 1)) =
              ∑ t ∈ Finset.range (u + 1), gl2ChebU lam (u + (u + 1) - 2 * t) :=
            Finset.sum_congr rfl fun t ht => by
              have := Finset.mem_range.mp ht
              simp only [show u + 1 + (u + 1) - 2 * t ≠ 0 by omega, ↓reduceIte]; congr 1; omega
          rw [h2, add_sub_cancel_right]
        · rw [min_eq_left (by omega : u ≤ b), min_eq_left (by omega : u + 1 ≤ b),
            min_eq_left (by omega : u + 2 ≤ b)]
          rw [Finset.sum_range_succ (n := u + 2) (f := fun t => gl2ChebU lam (u + 2 + b - 2 * t)),
            Finset.sum_range_succ (n := u + 1)
              (f := fun t => if u + 1 + b - 2 * t = 0 then 0 else gl2ChebU lam (u + 1 + b - 2 * t - 1))]
          have h1 : ∑ t ∈ Finset.range (u + 1 + 1), gl2ChebU lam (u + 1 + b - 2 * t + 1) =
              ∑ t ∈ Finset.range (u + 1 + 1), gl2ChebU lam (u + 2 + b - 2 * t) :=
            Finset.sum_congr rfl fun t ht => by have := Finset.mem_range.mp ht; congr 1; omega
          have h2 : ∑ t ∈ Finset.range (u + 1),
              (if u + 1 + b - 2 * t = 0 then 0 else gl2ChebU lam (u + 1 + b - 2 * t - 1)) =
              ∑ t ∈ Finset.range (u + 1), gl2ChebU lam (u + b - 2 * t) :=
            Finset.sum_congr rfl fun t ht => by
              have := Finset.mem_range.mp ht
              simp only [show u + 1 + b - 2 * t ≠ 0 by omega, ↓reduceIte]; congr 1; omega
          simp only [show u + 1 + b - 2 * (u + 1) ≠ 0 by omega, ↓reduceIte,
            show u + 1 + b - 2 * (u + 1) - 1 = u + 2 + b - 2 * (u + 2) by omega]
          rw [h1, h2]; ring

/-- **Exact this paper Prime-Power Square Factorization (`L(s, f)^2 = ζ^{(q)}(2s) · ∑ τ(m) λ_f(m) m^{-s}`):** -/
theorem gl2_square_convolution_prime_pow
    {q : ℕ} [NeZero q] (hsqf : Squarefree q) {k : ℤ}
    {f : CuspForm (Gamma0 q) k} (hf : IsNormalizedNewform q k f)
    {p : ℕ} (hp : p.Prime) (r : ℕ) :
    (normHeckeCoeff f ⍟ normHeckeCoeff f) (p ^ r) =
      ∑ j ∈ Finset.range (r / 2 + 1),
        (if j = 0 ∨ ¬ p ∣ q then ((r - 2 * j + 1 : ℕ) : ℂ) * normHeckeCoeff f (p ^ (r - 2 * j)) else 0) := by
  simp only [LSeries.convolution_def]
  rw [Nat.sum_divisorsAntidiagonal (f := fun d e => normHeckeCoeff f d * normHeckeCoeff f e),
    Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hLHS : ∑ j ∈ Finset.range (r + 1), normHeckeCoeff f (p ^ j) * normHeckeCoeff f (p ^ r / p ^ j) =
      ∑ j ∈ Finset.range (r + 1), normHeckeCoeff f (p ^ j) * normHeckeCoeff f (p ^ (r - j)) :=
    Finset.sum_congr rfl fun j hj => by rw [Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hp.pos]
  rw [hLHS]
  by_cases hpq : p ∣ q
  · have hL : ∑ j ∈ Finset.range (r + 1), normHeckeCoeff f (p ^ j) * normHeckeCoeff f (p ^ (r - j)) =
        ((r + 1 : ℕ) : ℂ) * normHeckeCoeff f (p ^ r) := by
      have ht : ∀ j ∈ Finset.range (r + 1),
          normHeckeCoeff f (p ^ j) * normHeckeCoeff f (p ^ (r - j)) = normHeckeCoeff f (p ^ r) := fun j hj => by
        rw [normHeckeCoeff_prime_pow_ramified hsqf hf hp hpq j,
          normHeckeCoeff_prime_pow_ramified hsqf hf hp hpq (r - j),
          normHeckeCoeff_prime_pow_ramified hsqf hf hp hpq r, ← pow_add,
          Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hL, Finset.sum_range_succ']
    have htail : ∑ x ∈ Finset.range (r / 2),
        (if x + 1 = 0 ∨ ¬ p ∣ q then ((r - 2 * (x + 1) + 1 : ℕ) : ℂ) * normHeckeCoeff f (p ^ (r - 2 * (x + 1))) else 0) = 0 :=
      Finset.sum_eq_zero fun x _ => by simp [hpq]
    rw [htail, zero_add]
    simp
  · simp only [hpq, not_false_eq_true, or_true, ↓reduceIte]
    have hL : ∀ j ∈ Finset.range (r + 1),
        normHeckeCoeff f (p ^ j) * normHeckeCoeff f (p ^ (r - j)) =
          gl2ChebU (normHeckeCoeff f p) j * gl2ChebU (normHeckeCoeff f p) (r - j) := fun j _ => by
      rw [normHeckeCoeff_prime_pow_eq_chebU hf hp hpq, normHeckeCoeff_prime_pow_eq_chebU hf hp hpq]
    have hR : ∀ j ∈ Finset.range (r / 2 + 1),
        ((r - 2 * j + 1 : ℕ) : ℂ) * normHeckeCoeff f (p ^ (r - 2 * j)) =
          ((r - 2 * j + 1 : ℕ) : ℂ) * gl2ChebU (normHeckeCoeff f p) (r - 2 * j) := fun j _ => by
      rw [normHeckeCoeff_prime_pow_eq_chebU hf hp hpq]
    rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR]
    simp_rw [gl2ChebU_mul]
    have h1 : ∑ a ∈ Finset.range (r + 1),
        ∑ t ∈ Finset.range (min a (r - a) + 1), gl2ChebU (normHeckeCoeff f p) (a + (r - a) - 2 * t) =
        ∑ a ∈ Finset.range (r + 1),
          ∑ t ∈ Finset.range (r / 2 + 1),
            if t ≤ a ∧ a ≤ r - t then gl2ChebU (normHeckeCoeff f p) (r - 2 * t) else 0 := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have har : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun t _ => by rw [Nat.add_sub_of_le har]
      ext t; simp only [Finset.mem_range, Finset.mem_filter]; omega
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htr : t ≤ r / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [← Finset.sum_filter]
    have hset : (Finset.range (r + 1)).filter (fun a => t ≤ a ∧ a ≤ r - t) = Finset.Icc t (r - t) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hset, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    congr 2; omega

/-! ## 2. Standard `GL₂` `L`-Function `gl2LFunction`, Non-Vanishing & Logarithmic Derivative -/

/-- Archimedean & conductor factor `G_{q, k}(s) = (√q / 2π)^{s + (k - 1)/2} Γ(s + (k - 1)/2)`. -/
noncomputable def gl2GammaFactor (q : ℕ) (k : ℤ) (s : ℂ) : ℂ :=
  ((Real.sqrt q : ℝ) : ℂ) ^ (s + ((k : ℂ) - 1) / 2) *
    (2 * (π : ℂ)) ^ (-(s + ((k : ℂ) - 1) / 2)) *
    Complex.Gamma (s + ((k : ℂ) - 1) / 2)

/-- Standard analytically normalized `GL₂` `L`-function `L(s, f) := Λ_std(s, f) / G_{q, k}(s)`. -/
noncomputable def gl2LFunction (q : ℕ) [NeZero q] {k : ℤ} (hk : 0 < k)
    (f : CuspForm (Gamma0 q) k) (s : ℂ) : ℂ :=
  completedLStd q hk f s / gl2GammaFactor q k s

lemma gl2GammaFactor_ne_zero {q : ℕ} [NeZero q] {k : ℤ} {s : ℂ}
    (hs : (0 : ℝ) < s.re + ((k : ℝ) - 1) / 2) :
    gl2GammaFactor q k s ≠ 0 := by
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos q))
  have h1 : ((Real.sqrt q : ℝ) : ℂ) ^ (s + ((k : ℂ) - 1) / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hsq.ne'))
  have h2 : (2 * (π : ℂ)) ^ (-(s + ((k : ℂ) - 1) / 2)) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
  have h3 : Complex.Gamma (s + ((k : ℂ) - 1) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simpa [Complex.div_ofNat_re] using hs)
  exact mul_ne_zero (mul_ne_zero h1 h2) h3

lemma hasSum_gl2LFunction {q : ℕ} [NeZero q] {k : ℤ} (hk : 0 < k)
    (f : CuspForm (Gamma0 q) k) {s : ℂ} (hs : (3 / 2 : ℝ) < s.re) :
    HasSum (fun n : ℕ => LSeries.term (normHeckeCoeff f) s n) (gl2LFunction q hk f s) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hgam : gl2GammaFactor q k s ≠ 0 := gl2GammaFactor_ne_zero (by linarith)
  have hcs := (hasSum_completedLStd q hk f hs).div_const (gl2GammaFactor q k s)
  refine hcs.congr_fun fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term, normHeckeCoeff]
  · simp only [LSeries.term, hn, ↓reduceIte]
    change normHeckeCoeff f n / (n : ℂ) ^ s =
      gl2GammaFactor q k s * normHeckeCoeff f n / (n : ℂ) ^ s / gl2GammaFactor q k s
    rw [div_right_comm, mul_div_cancel_left₀ _ hgam]

theorem gl2LFunction_eq_LSeries {q : ℕ} [NeZero q] {k : ℤ} (hk : 0 < k)
    (f : CuspForm (Gamma0 q) k) {s : ℂ} (hs : (3 / 2 : ℝ) < s.re) :
    gl2LFunction q hk f s = LSeries (normHeckeCoeff f) s :=
  (hasSum_gl2LFunction hk f hs).tsum_eq.symm

/-- Elementary divisor bound `τ(n) ≤ 2 √n` for all `n : ℕ`. -/
lemma card_divisors_le_two_sqrt (n : ℕ) : ((Nat.divisors n).card : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  have hsub : Nat.divisors n ⊆ Finset.Icc 1 (Nat.sqrt n) ∪
      (Finset.Icc 1 (Nat.sqrt n)).image (fun e => n / e) := by
    intro d hd
    have ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn_pos
    by_cases hle : d ≤ Nat.sqrt n
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hd_pos, hle⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨n / d, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩)
      · exact Nat.div_pos (Nat.le_of_dvd hn_pos hdvd) hd_pos
      · by_contra hgt
        have h1 : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ d * (n / d) := Nat.mul_le_mul (by omega) (by omega)
        rw [Nat.mul_div_cancel' hdvd] at h1
        exact (Nat.lt_succ_sqrt n).not_ge h1
      · exact Nat.div_div_self hdvd hn_pos.ne'
  have hcard : (Nat.divisors n).card ≤ 2 * Nat.sqrt n := by
    calc (Nat.divisors n).card
        ≤ (Finset.Icc 1 (Nat.sqrt n) ∪ (Finset.Icc 1 (Nat.sqrt n)).image (fun e => n / e)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 (Nat.sqrt n)).card + ((Finset.Icc 1 (Nat.sqrt n)).image (fun e => n / e)).card :=
          Finset.card_union_le _ _
      _ ≤ (Finset.Icc 1 (Nat.sqrt n)).card + (Finset.Icc 1 (Nat.sqrt n)).card :=
          Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * Nat.sqrt n := by simp; omega
  have hsq_le : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg _)]
    exact Real.sqrt_le_sqrt (by rw [sq]; exact_mod_cast Nat.sqrt_le n)
  calc ((Nat.divisors n).card : ℝ) ≤ (2 * Nat.sqrt n : ℕ) := by exact_mod_cast hcard
    _ = 2 * (Nat.sqrt n : ℝ) := by push_cast; rfl
    _ ≤ 2 * Real.sqrt (n : ℝ) := by gcongr

lemma lSeriesSummable_of_le_divisors {g : ℕ → ℂ}
    (hg : ∀ n : ℕ, ‖g n‖ ≤ ((Nat.divisors n).card : ℝ)) {s : ℂ} (hs : (3 / 2 : ℝ) < s.re) :
    LSeriesSummable g s := by
  have hsum : Summable (fun n : ℕ => 2 * (n : ℝ) ^ ((1 / 2 : ℝ) - s.re)) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left 2
  refine Summable.of_norm_bounded (g := fun n => 2 * (n : ℝ) ^ ((1 / 2 : ℝ) - s.re)) hsum fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]; positivity
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
  calc ‖g n‖ / (n : ℝ) ^ s.re
      ≤ (2 * Real.sqrt (n : ℝ)) / (n : ℝ) ^ s.re := by
        gcongr; exact (hg n).trans (card_divisors_le_two_sqrt n)
    _ = 2 * (n : ℝ) ^ ((1 / 2 : ℝ) - s.re) := by
        rw [Real.sqrt_eq_rpow, mul_div_assoc, ← Real.rpow_sub hnpos]

lemma abscissaOfAbsConv_normHeckeCoeff_le
    (hRP : RamanujanPeterssonDeligneInput) {q : ℕ} [NeZero q] (hsqf : Squarefree q)
    {k : ℤ} (hk : 2 ≤ k) {f : CuspForm (Gamma0 q) k} (hf : IsNormalizedNewform q k f) :
    LSeries.abscissaOfAbsConv (normHeckeCoeff f) ≤ (3 / 2 : ℝ) :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun x hx =>
    lSeriesSummable_of_le_divisors (norm_normHeckeCoeff_le_divisors hRP hsqf hk hf) (by simpa using hx)

lemma lSeriesSummable_gl2VonMangoldt
    (hRP : RamanujanPeterssonDeligneInput) {q : ℕ} [NeZero q] (hsqf : Squarefree q)
    {k : ℤ} (hk : 2 ≤ k) {f : CuspForm (Gamma0 q) k} (hf : IsNormalizedNewform q k f)
    {s : ℂ} (hs : (1 : ℝ) < s.re) :
    LSeriesSummable (gl2VonMangoldt q f) s := by
  have hvm : LSeriesSummable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) s :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  refine Summable.of_norm_bounded
    (g := fun n => 2 * ‖LSeries.term (fun m => (ArithmeticFunction.vonMangoldt m : ℂ)) s n‖)
    (hvm.norm.mul_left 2) fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div, norm_div, ← mul_div_assoc]
  gcongr
  simpa [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg] using
    norm_gl2VonMangoldt_le_two_mul_vonMangoldt hRP hsqf hk hf n

/-- **Exact Inverse `L`-Series Identity (`LSeries (gl2Mobius q f) s * gl2LFunction q hk f s = 1`):** -/
theorem gl2LFunction_mul_mobius_eq_one
    (hRP : RamanujanPeterssonDeligneInput) {q : ℕ} [NeZero q] (hsqf : Squarefree q)
    {k : ℤ} (hk : 2 ≤ k) {f : CuspForm (Gamma0 q) k} (hf : IsNormalizedNewform q k f)
    {s : ℂ} (hs : (3 / 2 : ℝ) < s.re) :
    LSeries (gl2Mobius q f) s * gl2LFunction q (by omega) f s = 1 := by
  rw [gl2LFunction_eq_LSeries (by omega) f hs,
    ← LSeries_convolution'
      (lSeriesSummable_of_le_divisors (norm_gl2Mobius_le_divisors hRP hsqf hk hf) hs)
      (lSeriesSummable_of_le_divisors (norm_normHeckeCoeff_le_divisors hRP hsqf hk hf) hs)]
  have heq : (gl2Mobius q f ⍟ normHeckeCoeff f) = fun n => if n = 1 then (1 : ℂ) else 0 :=
    funext (gl2Mobius_convolution_normHeckeCoeff hsqf hf)
  rw [heq, LSeries, tsum_eq_single 1]
  · simp [LSeries.term]
  · intro n hn; simp [LSeries.term, hn]

theorem gl2LFunction_ne_zero_of_re_gt
    (hRP : RamanujanPeterssonDeligneInput) {q : ℕ} [NeZero q] (hsqf : Squarefree q)
    {k : ℤ} (hk : 2 ≤ k) {f : CuspForm (Gamma0 q) k} (hf : IsNormalizedNewform q k f)
    {s : ℂ} (hs : (3 / 2 : ℝ) < s.re) :
    gl2LFunction q (by omega) f s ≠ 0 := by
  intro h0
  have h1 := gl2LFunction_mul_mobius_eq_one hRP hsqf hk hf hs
  rw [h0, mul_zero] at h1
  exact zero_ne_one h1

theorem completedLStd_ne_zero_of_re_gt
    (hRP : RamanujanPeterssonDeligneInput) {q : ℕ} [NeZero q] (hsqf : Squarefree q)
    {k : ℤ} (hk : 2 ≤ k) {f : CuspForm (Gamma0 q) k} (hf : IsNormalizedNewform q k f)
    {s : ℂ} (hs : (3 / 2 : ℝ) < s.re) :
    completedLStd q (by omega) f s ≠ 0 := by
  intro h0
  have hL := gl2LFunction_ne_zero_of_re_gt hRP hsqf hk hf hs
  simp [gl2LFunction, h0] at hL

/-- **Flagship Global `GL₂` Logarithmic Derivative Identity (`Re s > 3/2`):**
`-logDeriv (gl2LFunction q hk f) s = LSeries (gl2VonMangoldt q f) s`. -/
theorem neg_logDeriv_gl2LFunction_eq_LSeries
    (hRP : RamanujanPeterssonDeligneInput) {q : ℕ} [NeZero q] (hsqf : Squarefree q)
    {k : ℤ} (hk : 2 ≤ k) {f : CuspForm (Gamma0 q) k} (hf : IsNormalizedNewform q k f)
    {s : ℂ} (hs : (3 / 2 : ℝ) < s.re) :
    -logDeriv (gl2LFunction q (by omega) f) s = LSeries (gl2VonMangoldt q f) s := by
  have hk0 : 0 < k := by omega
  have hL_ne : gl2LFunction q hk0 f s ≠ 0 := gl2LFunction_ne_zero_of_re_gt hRP hsqf hk hf hs
  have heq_nhds : gl2LFunction q hk0 f =ᶠ[nhds s] LSeries (normHeckeCoeff f) := by
    have hopen : IsOpen {z : ℂ | (3 / 2 : ℝ) < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds hs] with z hz
    exact gl2LFunction_eq_LSeries hk0 f hz
  have habs : LSeries.abscissaOfAbsConv (normHeckeCoeff f) < s.re :=
    lt_of_le_of_lt (abscissaOfAbsConv_normHeckeCoeff_le hRP hsqf hk hf) (by exact_mod_cast hs)
  have hderiv : deriv (gl2LFunction q hk0 f) s = -LSeries (LSeries.logMul (normHeckeCoeff f)) s := by
    rw [heq_nhds.deriv_eq, LSeries_deriv habs]
  have hlogMul_eq : LSeries.logMul (normHeckeCoeff f) = gl2VonMangoldt q f ⍟ normHeckeCoeff f := by
    ext n
    rw [LSeries.logMul, gl2VonMangoldt_convolution_normHeckeCoeff hsqf hf n,
      ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n), mul_comm]
  rw [logDeriv_apply, hderiv, neg_div, neg_neg, hlogMul_eq,
    LSeries_convolution' (lSeriesSummable_gl2VonMangoldt hRP hsqf hk hf (by linarith))
      (lSeriesSummable_of_le_divisors (norm_normHeckeCoeff_le_divisors hRP hsqf hk hf) hs),
    ← gl2LFunction_eq_LSeries hk0 f hs, mul_div_cancel_right₀ _ hL_ne]

/-! ## 3. Concrete Non-Vacuity Witness (`non-vacuity witness check`) -/

/-- Witness: Ramanujan's `Δ ∈ S₁₂(Γ₀(1))` satisfies the exact `μ_Δ ⍟ λ_Δ = δ₁`, `Λ_Δ ⍟ λ_Δ = λ_Δ · log`,
and this paper prime-square convolutions, and `gl2LFunction 1 _ Δ s = LSeries (normHeckeCoeff Δ) s` at `s = 2`. -/
example :
    (gl2Mobius 1 discriminantGamma0 ⍟ normHeckeCoeff discriminantGamma0) 1 = 1 ∧
      (gl2Mobius 1 discriminantGamma0 ⍟ normHeckeCoeff discriminantGamma0) 2 = 0 ∧
      (gl2VonMangoldt 1 discriminantGamma0 ⍟ normHeckeCoeff discriminantGamma0) 2 =
        normHeckeCoeff discriminantGamma0 2 * (Real.log 2 : ℂ) ∧
      gl2LFunction 1 (by decide : (0 : ℤ) < 12) discriminantGamma0 2 =
        LSeries (normHeckeCoeff discriminantGamma0) 2 := by
  have hΔ := isNormalizedNewform_discriminantGamma0
  refine ⟨by simpa using gl2Mobius_convolution_normHeckeCoeff squarefree_one hΔ 1,
    by simpa using gl2Mobius_convolution_normHeckeCoeff squarefree_one hΔ 2,
    by simpa using gl2VonMangoldt_convolution_normHeckeCoeff squarefree_one hΔ 2,
    gl2LFunction_eq_LSeries (by decide) discriminantGamma0 (by simp; norm_num)⟩

end Foundations.LibGL2
