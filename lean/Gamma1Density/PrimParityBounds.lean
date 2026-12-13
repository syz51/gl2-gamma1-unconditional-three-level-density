/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Foundations.LibGL2Gamma1.Gamma1OneLevelSigmaThree

/-!
# `Gamma1Density` — Primitive Parity Character Non-Vacuity & Dyadic Lower Bound

100% pure-Mathlib (`Bucket B = 0`) elementary character-counting bounds for `Gamma1Density`
:
- `card_parityChars_eq_half_totient`: exact `2 · |parityChars q k| = φ(q)` for all `q ≥ 3`.
- `primParityChars_prime_nonempty`: `(primParityChars p k).Nonempty` for every prime `p ≥ 5` and `k : ℕ`.
- `sum_divisors_primParityChars_apply` & `primParityCount_ge_totient_sub`:
  exact conductor partition and `primParityCount q k ≥ φ(q) - (q + 1) / 2`.
- `sum_inv_Ico_le_two_sqrt` & `sum_primParityCount_dyadic_lower`:
  `(1 / 20) Q² ≤ ∑_{Q ≤ q < 2Q} primParityCount q k` for all `Q ≥ 20000` and all `k : ℕ`.
-/

set_option autoImplicit false

namespace Gamma1Density

open Complex Real Finset Filter Topology
open Foundations.LibGL2Gamma1
open scoped Real BigOperators Classical ComplexConjugate

/-! ## 1. Parity Characters, Exact Prime Non-Vacuity & Elementary Dyadic Mass Lower Bound -/

/-- All Dirichlet characters mod `q` (primitive or imprimitive) with parity `χ(-1) = (-1)^k`. -/
noncomputable def parityChars (q k : ℕ) : Finset (DirichletCharacter ℂ q) :=
  (Finset.univ : Finset (DirichletCharacter ℂ q)).filter fun χ => χ (-1 : ZMod q) = (-1 : ℂ) ^ k

lemma char_neg_one_eq_one_or_neg_one {q : ℕ} (χ : DirichletCharacter ℂ q) :
    χ (-1 : ZMod q) = 1 ∨ χ (-1 : ZMod q) = -1 := by
  have hsq : χ (-1 : ZMod q) * χ (-1 : ZMod q) = 1 := by
    rw [← map_mul, neg_mul_neg, one_mul, map_one]
  exact mul_self_eq_one_iff.mp hsq

/-- For every `q ≥ 3` and every `k : ℕ`, exactly half of all Dirichlet characters mod `q` have
parity `(-1)^k`: `2 · |parityChars q k| = φ(q)`. -/
theorem card_parityChars_eq_half_totient {q : ℕ} [NeZero q] (hq : 3 ≤ q) (k : ℕ) :
    2 * (parityChars q k).card = q.totient := by
  have hne : (-1 : ZMod q) ≠ 1 := by
    intro h
    have h2 : (2 : ZMod q) = 0 := by
      have : (1 : ZMod q) + 1 = 0 := by linear_combination -h
      norm_num at this; exact this
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2
    have hle : q ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hsum0 : ∑ χ : DirichletCharacter ℂ q, χ (-1 : ZMod q) = 0 := by
    have h := DirichletCharacter.sum_characters_eq ℂ (-1 : ZMod q)
    simpa [hne] using h
  set E := (Finset.univ : Finset (DirichletCharacter ℂ q)).filter fun χ => χ (-1 : ZMod q) = 1
  set O := (Finset.univ : Finset (DirichletCharacter ℂ q)).filter fun χ => χ (-1 : ZMod q) = -1
  have hpart : E.card + O.card = q.totient := by
    have hdisj : Disjoint E O := Finset.disjoint_left.mpr fun χ h1 h2 => by
      have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2
      rw [a] at b; norm_num at b
    have hunion : E ∪ O = Finset.univ := by
      ext χ; simp only [E, O, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact char_neg_one_eq_one_or_neg_one χ
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, card_dirichletCharacter_eq_totient]
  have heq_card : E.card = O.card := by
    have h1 : ∑ χ : DirichletCharacter ℂ q, χ (-1 : ZMod q) = (E.card : ℂ) - (O.card : ℂ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun χ : DirichletCharacter ℂ q => χ (-1 : ZMod q) = 1)]
      have hE : ∑ χ ∈ E, χ (-1 : ZMod q) = (E.card : ℂ) := by
        rw [Finset.sum_congr rfl fun χ hχ => (Finset.mem_filter.mp hχ).2, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hOeq : (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => ¬ χ (-1 : ZMod q) = 1) = O := by
        ext χ; simp only [O, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases char_neg_one_eq_one_or_neg_one χ with h | h <;> rw [h] <;> norm_num
      have hO : ∑ χ ∈ O, χ (-1 : ZMod q) = -(O.card : ℂ) := by
        rw [Finset.sum_congr rfl fun χ hχ => (Finset.mem_filter.mp hχ).2, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
      change (∑ χ ∈ E, χ (-1 : ZMod q)) + _ = _
      rw [hE, hOeq, hO, sub_eq_add_neg]
    rw [h1] at hsum0
    exact Nat.cast_injective (R := ℂ) (sub_eq_zero.mp hsum0)
  rcases Nat.even_or_odd k with he | ho
  · have : parityChars q k = E := by simp [parityChars, E, he.neg_one_pow]
    rw [this]; omega
  · have : parityChars q k = O := by simp [parityChars, O, ho.neg_one_pow]
    rw [this]; omega

/-- **General Prime Non-Vacuity of `primParityChars p k`:**
For EVERY prime `p ≥ 5` and EVERY weight `k : ℕ` (both even and odd!), `primParityChars p k` is
nonempty (with cardinality `≥ (p - 3) / 2 ≥ 1`). -/
theorem primParityChars_prime_nonempty {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (k : ℕ) :
    (primParityChars p k).Nonempty := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hhalf := card_parityChars_eq_half_totient (q := p) (by omega) k
  rw [Nat.totient_prime hp] at hhalf
  have hsub : (parityChars p k).erase 1 ⊆ primParityChars p k := fun χ hχ => by
    have ⟨hne1, hmem⟩ := Finset.mem_erase.mp hχ
    have hpar := (Finset.mem_filter.mp hmem).2
    have hprim : χ.IsPrimitive := by
      rcases hp.eq_one_or_self_of_dvd _ χ.conductor_dvd_level with h1 | hp'
      · exact absurd (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1) hne1
      · exact hp'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprim, hpar⟩
  have hcard_pos : 0 < (primParityChars p k).card := by
    have h1 : (parityChars p k).card - 1 ≤ ((parityChars p k).erase 1).card := Finset.pred_card_le_card_erase
    have h2 : ((parityChars p k).erase 1).card ≤ (primParityChars p k).card := Finset.card_le_card hsub
    omega
  exact Finset.card_pos.mp hcard_pos

/-- Exact divisor-conductor partition of `parityChars q k`: for any function `f` depending only on
the value at a unit `a` coprime to `q`, `∑_{d ∣ q} ∑_{ψ ∈ primParityChars d k} ψ(a) = ∑_{χ ∈ parityChars q k} χ(a)`. -/
theorem sum_divisors_primParityChars_apply {q : ℕ} [NeZero q] (k : ℕ) (a : ℕ) (hcop : Nat.Coprime a q) :
    ∑ d ∈ q.divisors, ∑ ψ ∈ primParityChars d k, ψ (a : ZMod d) =
      ∑ χ ∈ parityChars q k, χ (a : ZMod q) := by
  classical
  have hq0 : q ≠ 0 := NeZero.ne q
  let S := Σ d : {d : ℕ // d ∈ q.divisors}, {ψ : DirichletCharacter ℂ d.1 // ψ ∈ primParityChars d.1 k}
  let toChar : S → DirichletCharacter ℂ q := fun p =>
    DirichletCharacter.changeLevel (Nat.dvd_of_mem_divisors p.1.2) p.2.1
  have hmaps : ∀ p : S, toChar p ∈ parityChars q k := fun p => by
    have hd : p.1.1 ∣ q := Nat.dvd_of_mem_divisors p.1.2
    have hpar : p.2.1 (-1 : ZMod p.1.1) = (-1 : ℂ) ^ k := (Finset.mem_filter.mp p.2.2).2.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hu : IsUnit (-1 : ZMod q) := isUnit_one.neg
    have hcast_neg : ((-1 : ZMod q).cast : ZMod p.1.1) = (-1 : ZMod p.1.1) := by
      have h1 : ZMod.castHom hd (ZMod p.1.1) (-1 : ZMod q) = -1 := by rw [map_neg, map_one]
      rwa [ZMod.castHom_apply] at h1
    have hcast : DirichletCharacter.changeLevel hd p.2.1 (-1 : ZMod q) = p.2.1 (-1 : ZMod p.1.1) := by
      have h := DirichletCharacter.changeLevel_eq_cast_of_dvd p.2.1 hd hu.unit
      simpa [hcast_neg] using h
    simpa [toChar, hcast] using hpar
  have hinj : Function.Injective toChar := fun p₁ p₂ heq => by
    have hprim₁ : p₁.2.1.IsPrimitive := (Finset.mem_filter.mp p₁.2.2).2.1
    have hprim₂ : p₂.2.1.IsPrimitive := (Finset.mem_filter.mp p₂.2.2).2.1
    have hcond : p₁.1.1 = p₂.1.1 := by
      have h := congrArg DirichletCharacter.conductor heq
      simp only [toChar, DirichletCharacter.conductor_changeLevel] at h
      rwa [show p₁.2.1.conductor = p₁.1.1 from hprim₁, show p₂.2.1.conductor = p₂.1.1 from hprim₂] at h
    rcases p₁ with ⟨⟨d₁, hd₁⟩, ⟨ψ₁, hψ₁⟩⟩; rcases p₂ with ⟨⟨d₂, hd₂⟩, ⟨ψ₂, hψ₂⟩⟩
    dsimp only at hcond; subst hcond
    have hψ : ψ₁ = ψ₂ := DirichletCharacter.changeLevel_injective (Nat.dvd_of_mem_divisors hd₁) heq
    subst hψ; rfl
  have hsurj : ∀ χ ∈ parityChars q k, ∃ p : S, toChar p = χ := fun χ hχ => by
    have hd : χ.conductor ∣ q := χ.conductor_dvd_level
    have hd_mem : χ.conductor ∈ q.divisors := Nat.mem_divisors.mpr ⟨hd, hq0⟩
    have hpar_q : χ (-1 : ZMod q) = (-1 : ℂ) ^ k := (Finset.mem_filter.mp hχ).2
    have hpar_c : χ.primitiveCharacter (-1 : ZMod χ.conductor) = (-1 : ℂ) ^ k := by
      have hmod := DirichletCharacter.changeLevel_primitiveCharacter χ
      have hu : IsUnit (-1 : ZMod q) := isUnit_one.neg
      have hcast_neg : ((-1 : ZMod q).cast : ZMod χ.conductor) = (-1 : ZMod χ.conductor) := by
        have h1 : ZMod.castHom hd (ZMod χ.conductor) (-1 : ZMod q) = -1 := by rw [map_neg, map_one]
        rwa [ZMod.castHom_apply] at h1
      have h := DirichletCharacter.changeLevel_eq_cast_of_dvd χ.primitiveCharacter hd hu.unit
      rw [hmod] at h
      simpa [hcast_neg] using h.symm.trans hpar_q
    have hmem : χ.primitiveCharacter ∈ primParityChars χ.conductor k :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, χ.primitiveCharacter_isPrimitive, hpar_c⟩
    exact ⟨⟨⟨χ.conductor, hd_mem⟩, ⟨χ.primitiveCharacter, hmem⟩⟩, DirichletCharacter.changeLevel_primitiveCharacter χ⟩
  have hval : ∀ p : S, (toChar p) (a : ZMod q) = p.2.1 (a : ZMod p.1.1) := fun p => by
    have hd : p.1.1 ∣ q := Nat.dvd_of_mem_divisors p.1.2
    have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr hcop
    have h := DirichletCharacter.changeLevel_eq_cast_of_dvd p.2.1 hd hu.unit
    have hcast : ((a : ZMod q).cast : ZMod p.1.1) = (a : ZMod p.1.1) := by
      have hm : ZMod.castHom hd (ZMod p.1.1) (a : ZMod q) = (a : ZMod p.1.1) := map_natCast _ a
      rwa [ZMod.castHom_apply] at hm
    simpa [toChar, hcast] using h
  rw [← Finset.sum_attach q.divisors]
  trans ∑ p : S, p.2.1 (a : ZMod p.1.1)
  · rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun d _ => (Finset.sum_attach (primParityChars d.1 k) _).symm
  · refine Finset.sum_bij (fun p _ => toChar p) (fun p _ => hmaps p) (fun _ _ _ _ h => hinj h)
      (fun χ hχ => by obtain ⟨p, hp⟩ := hsurj χ hχ; exact ⟨p, Finset.mem_univ _, hp⟩)
      (fun p _ => (hval p).symm)

/-- Exact divisor-sum identity for `primParityCount`: `∑_{d ∣ q} primParityCount d k = |parityChars q k|`. -/
lemma sum_divisors_primParityCount {q : ℕ} [NeZero q] (k : ℕ) :
    ∑ d ∈ q.divisors, primParityCount d k = (parityChars q k).card := by
  have h := sum_divisors_primParityChars_apply (q := q) k 1 (Nat.coprime_one_left q)
  simp only [Nat.cast_one, map_one, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact Nat.cast_injective (R := ℂ) (by simpa [primParityCount] using h)

/-- Elementary pointwise lower bound `primParityCount q k ≥ φ(q) - (q + 1) / 2` for all `q ≥ 3`. -/
theorem primParityCount_ge_totient_sub {q : ℕ} (hq : 3 ≤ q) (k : ℕ) :
    (q.totient : ℝ) - ((q : ℝ) + 1) / 2 ≤ (primParityCount q k : ℝ) := by
  have : NeZero q := ⟨by omega⟩
  have hsum := sum_divisors_primParityCount (q := q) k
  have hhalf := card_parityChars_eq_half_totient hq k
  have hq_mem : q ∈ q.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  have hsplit : ∑ d ∈ q.divisors.erase q, primParityCount d k + primParityCount q k = (parityChars q k).card := by
    rw [Finset.sum_erase_add _ _ hq_mem, hsum]
  have hprop_le : ∑ d ∈ q.divisors.erase q, (primParityCount d k : ℝ) ≤
      (1 / 2 : ℝ) + (1 / 2 : ℝ) * ∑ d ∈ q.divisors.erase q, (d.totient : ℝ) := by
    have hpt : ∀ d ∈ q.divisors.erase q,
        (primParityCount d k : ℝ) ≤ (if d = 1 then (1 / 2 : ℝ) else 0) + (1 / 2 : ℝ) * (d.totient : ℝ) := by
      intro d hd
      have hd_dvd : d ∣ q := Nat.dvd_of_mem_divisors (Finset.mem_erase.mp hd).2
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
      have : NeZero d := ⟨by omega⟩
      by_cases hd1 : d = 1
      · subst hd1
        have hle1 : primParityCount 1 k ≤ 1 := by simpa using primParityCount_le_totient 1 k
        simp only [↓reduceIte, Nat.totient_one, Nat.cast_one]; linarith [show (primParityCount 1 k : ℝ) ≤ 1 by exact_mod_cast hle1]
      · by_cases hd2 : d = 2
        · subst hd2; simp [primParityCount, primParityChars_two_eq_empty]
        · have hd3 : 3 ≤ d := by omega
          have hle_par : primParityCount d k ≤ (parityChars d k).card :=
            Finset.card_le_card fun χ hχ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hχ).2.2⟩
          have hh := card_parityChars_eq_half_totient (q := d) hd3 k
          simp only [hd1, ↓reduceIte, zero_add]
          have : (2 : ℝ) * (primParityCount d k : ℝ) ≤ (d.totient : ℝ) := by exact_mod_cast (by omega : 2 * primParityCount d k ≤ d.totient)
          linarith
    calc ∑ d ∈ q.divisors.erase q, (primParityCount d k : ℝ)
        ≤ ∑ d ∈ q.divisors.erase q, ((if d = 1 then (1 / 2 : ℝ) else 0) + (1 / 2 : ℝ) * (d.totient : ℝ)) :=
          Finset.sum_le_sum hpt
      _ = (∑ d ∈ q.divisors.erase q, if d = 1 then (1 / 2 : ℝ) else 0) +
            (1 / 2 : ℝ) * ∑ d ∈ q.divisors.erase q, (d.totient : ℝ) := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (1 / 2 : ℝ) + (1 / 2 : ℝ) * ∑ d ∈ q.divisors.erase q, (d.totient : ℝ) := by
          gcongr
          rw [Finset.sum_ite_eq']
          split_ifs <;> norm_num
  have htot_sum : ∑ d ∈ q.divisors.erase q, (d.totient : ℝ) = (q : ℝ) - (q.totient : ℝ) := by
    have h1 := Nat.sum_totient q
    have h2 : ∑ d ∈ q.divisors.erase q, d.totient + q.totient = q := by
      rw [Finset.sum_erase_add _ _ hq_mem, h1]
    have h2R : (∑ d ∈ q.divisors.erase q, (d.totient : ℝ)) + (q.totient : ℝ) = (q : ℝ) := by
      exact_mod_cast h2
    linarith
  have hhalfR : (2 : ℝ) * ((parityChars q k).card : ℝ) = (q.totient : ℝ) := by exact_mod_cast hhalf
  have hsplitR : (∑ d ∈ q.divisors.erase q, (primParityCount d k : ℝ)) + (primParityCount q k : ℝ) =
      ((parityChars q k).card : ℝ) := by exact_mod_cast hsplit
  linarith

private lemma one_sub_prod_le_sum {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf0 : ∀ a ∈ s, 0 ≤ f a) (hf1 : ∀ a ∈ s, f a ≤ 1) :
    1 - ∏ a ∈ s, (1 - f a) ≤ ∑ a ∈ s, f a := by
  have hmain : 0 ≤ ∏ a ∈ s, (1 - f a) ∧ ∏ a ∈ s, (1 - f a) ≤ 1 ∧ 1 - ∏ a ∈ s, (1 - f a) ≤ ∑ a ∈ s, f a := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have hfa0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
      have hfa1 : f a ≤ 1 := hf1 a (Finset.mem_insert_self a s)
      obtain ⟨hp0, hp1, hle⟩ := ih (fun x hx => hf0 x (Finset.mem_insert_of_mem hx))
        (fun x hx => hf1 x (Finset.mem_insert_of_mem hx))
      exact ⟨mul_nonneg (by linarith) hp0, by nlinarith, by nlinarith⟩
  exact hmain.2.2

private lemma sub_totient_le_sum_primeFactors {q : ℕ} (_hq : 1 ≤ q) :
    (q : ℝ) - (q.totient : ℝ) ≤ ∑ p ∈ q.primeFactors, (q : ℝ) / (p : ℝ) := by
  have hprod := Nat.totient_eq_mul_prod_factors q
  have hprodR : (q.totient : ℝ) = (q : ℝ) * ∏ p ∈ q.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
    have hqR := congrArg (fun x : ℚ => (x : ℝ)) hprod
    push_cast at hqR
    refine hqR.trans (congrArg ((q : ℝ) * ·) (Finset.prod_congr rfl fun p _ => by
      simp [one_div]))
  rw [hprodR, show (q : ℝ) - (q : ℝ) * ∏ p ∈ q.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) =
      (q : ℝ) * (1 - ∏ p ∈ q.primeFactors, (1 - (1 : ℝ) / (p : ℝ))) by ring]
  have h1 := one_sub_prod_le_sum q.primeFactors (fun p => (1 : ℝ) / (p : ℝ))
    (fun p _ => by positivity)
    (fun p hp => by
      have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
      rw [div_le_one (by exact_mod_cast (by omega : 0 < p))]; exact_mod_cast (by omega : 1 ≤ p))
  calc (q : ℝ) * (1 - ∏ p ∈ q.primeFactors, (1 - (1 : ℝ) / (p : ℝ)))
      ≤ (q : ℝ) * ∑ p ∈ q.primeFactors, (1 : ℝ) / (p : ℝ) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = ∑ p ∈ q.primeFactors, (q : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring

private lemma sum_inv_prime_sq_ge_five_le (N : ℕ) :
    ∑ p ∈ (Finset.Ico 5 N).filter Nat.Prime, ((p : ℝ) ^ 2)⁻¹ ≤ 3 / 20 := by
  have hsub : (Finset.Ico 5 N).filter Nat.Prime ⊆ (Finset.Ico 2 (N / 2 + 2)).image (fun r => 2 * r + 1) := by
    intro p hp
    have ⟨hI, hpr⟩ := Finset.mem_filter.mp hp
    have ⟨hp5, hpN⟩ := Finset.mem_Ico.mp hI
    have hodd : p % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
      · have h2dvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp h2dvd; omega
      · exact h1
    exact Finset.mem_image.mpr ⟨p / 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  have hinj : Set.InjOn (fun r : ℕ => 2 * r + 1) (Finset.Ico 2 (N / 2 + 2) : Set ℕ) :=
    fun _ _ _ _ h => by dsimp only at h; omega
  have hle_odd : ∑ p ∈ (Finset.Ico 5 N).filter Nat.Prime, ((p : ℝ) ^ 2)⁻¹ ≤
      ∑ r ∈ Finset.Ico 2 (N / 2 + 2), (((2 * r + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    calc ∑ p ∈ (Finset.Ico 5 N).filter Nat.Prime, ((p : ℝ) ^ 2)⁻¹
        ≤ ∑ p ∈ (Finset.Ico 2 (N / 2 + 2)).image (fun r : ℕ => 2 * r + 1), ((p : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = ∑ r ∈ Finset.Ico 2 (N / 2 + 2), (((2 * r + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
          Finset.sum_image (f := fun p : ℕ => ((p : ℝ) ^ 2)⁻¹) hinj
  have htail : ∀ M : ℕ, 4 ≤ M →
      ∑ r ∈ Finset.Ico 4 M, (((2 * r + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 1 / 12 := by
    intro M hM
    have hpt : ∀ r ∈ Finset.Ico 4 M,
        (((2 * r + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (1 / 4 : ℝ) * (1 / ((r - 1 : ℕ) : ℝ) - 1 / (r : ℝ)) := fun r hr => by
      have hr4 : 4 ≤ r := (Finset.mem_Ico.mp hr).1
      have hrm1 : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hrp : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiff : (1 / 4 : ℝ) * (1 / ((r - 1 : ℕ) : ℝ) - 1 / (r : ℝ)) =
          1 / (4 * ((r - 1 : ℕ) : ℝ) * (r : ℝ)) := by
        have hsub1 : (r : ℝ) - ((r - 1 : ℕ) : ℝ) = 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]; ring
        field_simp [hrm1.ne', hrp.ne']; linarith
      rw [hdiff, one_div, inv_le_inv₀ (by positivity) (by positivity)]
      have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
      rw [hcast]; push_cast; nlinarith
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    have hbij : ∑ r ∈ Finset.Ico 4 M, (1 / ((r - 1 : ℕ) : ℝ) - 1 / (r : ℝ)) =
        ∑ j ∈ Finset.range (M - 4), (1 / ((3 + j : ℕ) : ℝ) - 1 / ((3 + (j + 1) : ℕ) : ℝ)) := by
      symm; refine Finset.sum_bij (fun j _ => 4 + j)
        (fun j hj => Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
        (fun _ _ _ _ h => by omega)
        (fun r hr => ⟨r - 4, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hr; omega),
          by have := Finset.mem_Ico.mp hr; omega⟩)
        (fun j _ => by rw [show 4 + j - 1 = 3 + j by omega, show 4 + j = 3 + (j + 1) by omega])
    rw [hbij, Finset.sum_range_sub' (fun j => 1 / ((3 + j : ℕ) : ℝ)), add_zero]
    have hnn : 0 ≤ 1 / ((3 + (M - 4) : ℕ) : ℝ) := by positivity
    rw [show (1 : ℝ) / ((3 : ℕ) : ℝ) = 1 / 3 by norm_num]
    linarith
  refine hle_odd.trans ?_
  by_cases hM : 4 ≤ N / 2 + 2
  · have hsplit : Finset.Ico 2 (N / 2 + 2) = {2, 3} ∪ Finset.Ico 4 (N / 2 + 2) := by
      ext r; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; omega
    have hdisj : Disjoint ({2, 3} : Finset ℕ) (Finset.Ico 4 (N / 2 + 2)) :=
      Finset.disjoint_left.mpr fun r h1 h2 => by simp at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have h23 : ∑ r ∈ ({2, 3} : Finset ℕ), (((2 * r + 1 : ℕ) : ℝ) ^ 2)⁻¹ = 1 / 25 + 1 / 49 := by norm_num
    rw [h23]; linarith [htail (N / 2 + 2) hM]
  · have hsub23 : Finset.Ico 2 (N / 2 + 2) ⊆ ({2, 3} : Finset ℕ) := fun r hr => by
      simp only [Finset.mem_Ico] at hr; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    calc ∑ r ∈ Finset.Ico 2 (N / 2 + 2), (((2 * r + 1 : ℕ) : ℝ) ^ 2)⁻¹
        ≤ ∑ r ∈ ({2, 3} : Finset ℕ), (((2 * r + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub23 fun _ _ _ => by positivity
      _ ≤ 3 / 20 := by norm_num

lemma sum_inv_Ico_le_two_sqrt {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Ico 1 N, ((n : ℝ))⁻¹ ≤ 2 * Real.sqrt (N : ℝ) := by
  let K : ℕ := Nat.sqrt N
  have hK_pos : 0 < K := Nat.sqrt_pos.mpr hN
  have hsplit : Finset.Ico 1 N = (Finset.Ico 1 N).filter (· ≤ K) ∪ (Finset.Ico 1 N).filter (fun n => ¬ n ≤ K) :=
    (Finset.filter_union_filter_not_eq _ _).symm
  have hdisj : Disjoint ((Finset.Ico 1 N).filter (· ≤ K)) ((Finset.Ico 1 N).filter (fun n => ¬ n ≤ K)) :=
    Finset.disjoint_filter_filter_not _ _ _
  rw [hsplit, Finset.sum_union hdisj]
  have h1 : ∑ n ∈ (Finset.Ico 1 N).filter (· ≤ K), ((n : ℝ))⁻¹ ≤ Real.sqrt (N : ℝ) := by
    have hsub : (Finset.Ico 1 N).filter (· ≤ K) ⊆ Finset.Icc 1 K := fun n hn =>
      Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1, (Finset.mem_filter.mp hn).2⟩
    calc _ ≤ ∑ _n ∈ (Finset.Ico 1 N).filter (· ≤ K), (1 : ℝ) := Finset.sum_le_sum fun n hn => by
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1
            exact inv_le_one_of_one_le₀ hn1
      _ = (((Finset.Ico 1 N).filter (· ≤ K)).card : ℝ) := by simp
      _ ≤ (K : ℝ) := by
            have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc
            exact_mod_cast (by omega : ((Finset.Ico 1 N).filter (· ≤ K)).card ≤ K)
      _ ≤ Real.sqrt (N : ℝ) := by
            rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
            exact_mod_cast Nat.sqrt_le N
  have h2 : ∑ n ∈ (Finset.Ico 1 N).filter (fun n => ¬ n ≤ K), ((n : ℝ))⁻¹ ≤ Real.sqrt (N : ℝ) := by
    have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
    have hpt : ∀ n ∈ (Finset.Ico 1 N).filter (fun n => ¬ n ≤ K), ((n : ℝ))⁻¹ ≤ (Real.sqrt (N : ℝ))⁻¹ := fun n hn => by
      have hgt : K + 1 ≤ n := by have := (Finset.mem_filter.mp hn).2; omega
      have hsq_lt : Real.sqrt (N : ℝ) ≤ (n : ℝ) := by
        rw [Real.sqrt_le_left (Nat.cast_nonneg _)]
        have : N < (K + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt N
        exact_mod_cast (lt_of_lt_of_le this (Nat.pow_le_pow_left hgt 2)).le
      exact inv_anti₀ hsq_pos hsq_lt
    have hcard : (((Finset.Ico 1 N).filter (fun n => ¬ n ≤ K)).card : ℝ) ≤ (N : ℝ) := by
      have hc := (Finset.card_filter_le (Finset.Ico 1 N) (fun n => ¬ n ≤ K)).trans_eq (Nat.card_Ico 1 N)
      exact_mod_cast (by omega : ((Finset.Ico 1 N).filter (fun n => ¬ n ≤ K)).card ≤ N)
    calc _ ≤ ∑ _n ∈ (Finset.Ico 1 N).filter (fun n => ¬ n ≤ K), (Real.sqrt (N : ℝ))⁻¹ := Finset.sum_le_sum hpt
      _ = (((Finset.Ico 1 N).filter (fun n => ¬ n ≤ K)).card : ℝ) * (Real.sqrt (N : ℝ))⁻¹ := by simp
      _ ≤ (N : ℝ) * (Real.sqrt (N : ℝ))⁻¹ := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = Real.sqrt (N : ℝ) := by
            conv_lhs => arg 1; rw [← Real.mul_self_sqrt (Nat.cast_nonneg N)]
            rw [mul_assoc, mul_inv_cancel₀ hsq_pos.ne', mul_one]
  linarith

/-- **Elementary Dyadic Lower Bound on Primitive Parity Character Counts:**
For EVERY weight `k : ℕ` and EVERY `Q ≥ 20000`,
`(1 / 20) Q² ≤ ∑_{Q ≤ q < 2Q} primParityCount q k`. -/
theorem sum_primParityCount_dyadic_lower {Q : ℕ} (hQ : 20000 ≤ Q) (k : ℕ) :
    (1 / 20 : ℝ) * (Q : ℝ) ^ 2 ≤ ∑ q ∈ Finset.Ico Q (2 * Q), (primParityCount q k : ℝ) := by
  let S : Finset ℕ := (Finset.Ico Q (2 * Q)).filter (fun q => Nat.Coprime q 6)
  have hS_sub : S ⊆ Finset.Ico Q (2 * Q) := Finset.filter_subset _ _
  have hstep1 : ∑ q ∈ S, ((q : ℝ) / 2 - 1 / 2) - ∑ q ∈ S, ((q : ℝ) - (q.totient : ℝ)) ≤
      ∑ q ∈ Finset.Ico Q (2 * Q), (primParityCount q k : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum fun q hq => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ => Nat.cast_nonneg _)
    have hq3 : 3 ≤ q := by have := (Finset.mem_Ico.mp (hS_sub hq)).1; omega
    linarith [primParityCount_ge_totient_sub hq3 k]
  -- Lower bound `∑_{q ∈ S} (q / 2 - 1 / 2) ≥ (1 / 4) Q² - 6 Q`.
  let a : ℕ := (Q + 5) / 6
  let b : ℕ := (2 * Q - 5) / 6
  have hab : a ≤ b := by omega
  have hsum_q_lower : (1 / 2 : ℝ) * (Q : ℝ) ^ 2 - 11 * (Q : ℝ) ≤ ∑ q ∈ S, (q : ℝ) := by
    let S1 := (Finset.Ico a b).image (fun j => 6 * j + 1)
    let S5 := (Finset.Ico a b).image (fun j => 6 * j + 5)
    have hdisj : Disjoint S1 S5 := Finset.disjoint_left.mpr fun x h1 h5 => by
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨j₂, _, h⟩ := Finset.mem_image.mp h5; omega
    have hsub15 : S1 ∪ S5 ⊆ S := fun x hx => by
      rcases Finset.mem_union.mp hx with h1 | h5
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h1; have ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
        rw [show Nat.Coprime (6 * j + 1) 6 ↔ Nat.Coprime 1 6 by
          rw [Nat.coprime_comm, Nat.coprime_mul_left_add_right, Nat.coprime_comm]]
        decide
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h5; have ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
        rw [show Nat.Coprime (6 * j + 5) 6 ↔ Nat.Coprime 5 6 by
          rw [Nat.coprime_comm, Nat.coprime_mul_left_add_right, Nat.coprime_comm]]
        decide
    have hsum15 : ∑ q ∈ S1 ∪ S5, (q : ℝ) = ∑ j ∈ Finset.Ico a b, (12 * (j : ℝ) + 6) := by
      rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => by omega),
        Finset.sum_image (fun _ _ _ _ h => by omega), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by push_cast; ring
    have hteles : ∑ j ∈ Finset.Ico a b, (12 * (j : ℝ) + 6) = 6 * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) := by
      have hbij : ∑ j ∈ Finset.Ico a b, (12 * (j : ℝ) + 6) =
          ∑ i ∈ Finset.range (b - a), (6 * ((a + (i + 1) : ℕ) : ℝ) ^ 2 - 6 * ((a + i : ℕ) : ℝ) ^ 2) := by
        symm; refine Finset.sum_bij (fun i _ => a + i)
          (fun i hi => Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩)
          (fun _ _ _ _ h => by omega)
          (fun j hj => ⟨j - a, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega),
            by have := Finset.mem_Ico.mp hj; omega⟩)
          (fun i _ => by push_cast; ring)
      rw [hbij, Finset.sum_range_sub (fun i => 6 * ((a + i : ℕ) : ℝ) ^ 2), add_zero,
        Nat.add_sub_cancel' hab]; ring
    have ha_le : (a : ℝ) ≤ ((Q : ℝ) + 5) / 6 := by
      have : 6 * a ≤ Q + 5 := by dsimp only [a]; omega
      linarith [show (6 : ℝ) * (a : ℝ) ≤ (Q : ℝ) + 5 by exact_mod_cast this]
    have hb_ge : (2 * (Q : ℝ) - 10) / 6 ≤ (b : ℝ) := by
      have : 2 * Q - 10 ≤ 6 * b := by dsimp only [b]; omega
      have hR : ((2 * Q - 10 : ℕ) : ℝ) ≤ 6 * (b : ℝ) := by exact_mod_cast this
      rw [Nat.cast_sub (by omega : 10 ≤ 2 * Q)] at hR; push_cast at hR; linarith
    have hQR : (20000 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    have h6ba : (1 / 2 : ℝ) * (Q : ℝ) ^ 2 - 11 * (Q : ℝ) ≤ 6 * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) := by
      have h1 : 0 ≤ (b : ℝ) := Nat.cast_nonneg _
      have h2 : 0 ≤ (a : ℝ) := Nat.cast_nonneg _
      nlinarith
    calc (1 / 2 : ℝ) * (Q : ℝ) ^ 2 - 11 * (Q : ℝ) ≤ 6 * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) := h6ba
      _ = ∑ q ∈ S1 ∪ S5, (q : ℝ) := (hsum15.trans hteles).symm
      _ ≤ ∑ q ∈ S, (q : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg hsub15 fun _ _ _ => Nat.cast_nonneg _
  have hcardS : (S.card : ℝ) ≤ (Q : ℝ) := by
    have hc := (Finset.card_le_card hS_sub).trans_eq (Nat.card_Ico Q (2 * Q))
    exact_mod_cast (by omega : S.card ≤ Q)
  have hmain_lower : (1 / 4 : ℝ) * (Q : ℝ) ^ 2 - 6 * (Q : ℝ) ≤ ∑ q ∈ S, ((q : ℝ) / 2 - 1 / 2) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul]; linarith
  -- Upper bound `∑_{q ∈ S} (q - φ(q)) ≤ (3 / 20) Q² + 4 √2 Q^{3/2} + 2 Q`.
  let Pset : Finset ℕ := (Finset.Ico 5 (2 * Q)).filter Nat.Prime
  have hsub_pf : ∀ q ∈ S, q.primeFactors ⊆ Pset := fun q hq p hp => by
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ q := Nat.dvd_of_mem_primeFactors hp
    have hcop6 : Nat.Coprime q 6 := (Finset.mem_filter.mp hq).2
    have hq_Ico := Finset.mem_Ico.mp (hS_sub hq)
    have hp_lt : p < 2 * Q := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hdvd) hq_Ico.2
    have hne2 : p ≠ 2 := fun h => by
      subst h; have h2 : 2 ∣ Nat.gcd q 6 := Nat.dvd_gcd hdvd (by decide)
      rw [hcop6.gcd_eq_one] at h2; omega
    have hne3 : p ≠ 3 := fun h => by
      subst h; have h3 : 3 ∣ Nat.gcd q 6 := Nat.dvd_gcd hdvd (by decide)
      rw [hcop6.gcd_eq_one] at h3; omega
    have hp5 : 5 ≤ p := by
      have := hpr.two_le
      have hne4 : p ≠ 4 := fun h => by subst h; norm_num at hpr
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp5, hp_lt⟩, hpr⟩
  have htot_err : ∑ q ∈ S, ((q : ℝ) - (q.totient : ℝ)) ≤
      (3 / 20 : ℝ) * (Q : ℝ) ^ 2 + 4 * Real.sqrt (2 * (Q : ℝ)) * (Q : ℝ) + 2 * (Q : ℝ) := by
    have hswap : ∑ q ∈ S, ∑ p ∈ q.primeFactors, (q : ℝ) / (p : ℝ) ≤
        ∑ p ∈ Pset, ∑ q ∈ S.filter (fun q => p ∣ q), (q : ℝ) / (p : ℝ) := by
      calc ∑ q ∈ S, ∑ p ∈ q.primeFactors, (q : ℝ) / (p : ℝ)
          ≤ ∑ q ∈ S, ∑ p ∈ Pset, if p ∣ q then (q : ℝ) / (p : ℝ) else 0 := Finset.sum_le_sum fun q hq => by
              rw [← Finset.sum_filter]
              exact Finset.sum_le_sum_of_subset_of_nonneg (fun p hp =>
                Finset.mem_filter.mpr ⟨hsub_pf q hq hp, Nat.dvd_of_mem_primeFactors hp⟩) fun _ _ _ => by positivity
        _ = ∑ p ∈ Pset, ∑ q ∈ S, if p ∣ q then (q : ℝ) / (p : ℝ) else 0 := Finset.sum_comm
        _ = ∑ p ∈ Pset, ∑ q ∈ S.filter (fun q => p ∣ q), (q : ℝ) / (p : ℝ) :=
            Finset.sum_congr rfl fun p _ => (Finset.sum_filter _ _).symm
    have hinner : ∀ p ∈ Pset, ∑ q ∈ S.filter (fun q => p ∣ q), (q : ℝ) / (p : ℝ) ≤
        (Q : ℝ) ^ 2 * ((p : ℝ) ^ 2)⁻¹ + 2 * (Q : ℝ) * ((p : ℝ))⁻¹ + 1 := fun p hp => by
      have hpr : p.Prime := (Finset.mem_filter.mp hp).2
      have hp_pos : 0 < p := hpr.pos
      have hpR_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
      let M : ℕ := (2 * Q) / p
      have hsub_odd : S.filter (fun q => p ∣ q) ⊆ (Finset.range ((M + 1) / 2)).image (fun j => p * (2 * j + 1)) := by
        intro q hq
        have ⟨hqS, hpq⟩ := Finset.mem_filter.mp hq
        obtain ⟨m, rfl⟩ := hpq
        have hq_lt : p * m < 2 * Q := (Finset.mem_Ico.mp (hS_sub hqS)).2
        have hm_lt : m ≤ M := (Nat.le_div_iff_mul_le hp_pos).mpr (by linarith)
        have hcop6 : Nat.Coprime (p * m) 6 := (Finset.mem_filter.mp hqS).2
        have hm_odd : m % 2 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
          · exfalso; have h2 : 2 ∣ Nat.gcd (p * m) 6 := Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) p) (by decide)
            rw [hcop6.gcd_eq_one] at h2; omega
          · exact h1
        exact Finset.mem_image.mpr ⟨m / 2, Finset.mem_range.mpr (by omega), by congr 1; omega⟩
      have hinj : Set.InjOn (fun j : ℕ => p * (2 * j + 1)) (Finset.range ((M + 1) / 2) : Set ℕ) :=
        fun _ _ _ _ h => by have := Nat.eq_of_mul_eq_mul_left hp_pos h; omega
      have hodd_sum : ∀ K : ℕ, ∑ j ∈ Finset.range K, ((2 * j + 1 : ℕ) : ℝ) = (K : ℝ) ^ 2 := by
        intro K; induction K with
        | zero => simp
        | succ K ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
      have hMR : (M : ℝ) ≤ 2 * (Q : ℝ) / (p : ℝ) := by
        simpa [M] using (Nat.cast_div_le (m := 2 * Q) (n := p) (α := ℝ))
      have hK_le : (((M + 1) / 2 : ℕ) : ℝ) ≤ (Q : ℝ) / (p : ℝ) + 1 := by
        have hnat : 2 * ((M + 1) / 2) ≤ M + 1 := Nat.mul_div_le (M + 1) 2
        have hR : 2 * (((M + 1) / 2 : ℕ) : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast hnat
        rw [mul_div_assoc] at hMR; linarith
      calc ∑ q ∈ S.filter (fun q => p ∣ q), (q : ℝ) / (p : ℝ)
          ≤ ∑ q ∈ (Finset.range ((M + 1) / 2)).image (fun j => p * (2 * j + 1)), (q : ℝ) / (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_odd fun _ _ _ => by positivity
        _ = ∑ j ∈ Finset.range ((M + 1) / 2), ((2 * j + 1 : ℕ) : ℝ) := by
            rw [Finset.sum_image hinj]; refine Finset.sum_congr rfl fun j _ => by
              rw [Nat.cast_mul, mul_div_cancel_left₀ _ hpR_pos.ne']
        _ = (((M + 1) / 2 : ℕ) : ℝ) ^ 2 := hodd_sum _
        _ ≤ ((Q : ℝ) / (p : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hK_le 2
        _ = (Q : ℝ) ^ 2 * ((p : ℝ) ^ 2)⁻¹ + 2 * (Q : ℝ) * ((p : ℝ))⁻¹ + 1 := by field_simp [hpR_pos.ne']; ring
    have hPsub : Pset ⊆ Finset.Ico 1 (2 * Q) := fun p hp =>
      Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1; omega,
        (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2⟩
    have hPinv : ∑ p ∈ Pset, ((p : ℝ))⁻¹ ≤ 2 * Real.sqrt (2 * (Q : ℝ)) := by
      have h := (Finset.sum_le_sum_of_subset_of_nonneg hPsub fun _ _ _ => by positivity).trans
        (sum_inv_Ico_le_two_sqrt (N := 2 * Q) (by omega))
      simpa [Nat.cast_mul, Nat.cast_ofNat] using h
    have hPcard : (Pset.card : ℝ) ≤ 2 * (Q : ℝ) := by
      have hc := (Finset.card_le_card hPsub).trans_eq (Nat.card_Ico 1 (2 * Q))
      exact_mod_cast (by omega : Pset.card ≤ 2 * Q)
    calc ∑ q ∈ S, ((q : ℝ) - (q.totient : ℝ))
        ≤ ∑ q ∈ S, ∑ p ∈ q.primeFactors, (q : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum fun q hq => sub_totient_le_sum_primeFactors (by have := (Finset.mem_Ico.mp (hS_sub hq)).1; omega)
      _ ≤ ∑ p ∈ Pset, ((Q : ℝ) ^ 2 * ((p : ℝ) ^ 2)⁻¹ + 2 * (Q : ℝ) * ((p : ℝ))⁻¹ + 1) :=
          hswap.trans (Finset.sum_le_sum hinner)
      _ = (Q : ℝ) ^ 2 * (∑ p ∈ Pset, ((p : ℝ) ^ 2)⁻¹) + 2 * (Q : ℝ) * (∑ p ∈ Pset, ((p : ℝ))⁻¹) + (Pset.card : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (Q : ℝ) ^ 2 * (3 / 20 : ℝ) + 2 * (Q : ℝ) * (2 * Real.sqrt (2 * (Q : ℝ))) + 2 * (Q : ℝ) := by
          gcongr; exact sum_inv_prime_sq_ge_five_le (2 * Q)
      _ = _ := by ring
  have hQR : (20000 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hsqrt_le : 4 * Real.sqrt (2 * (Q : ℝ)) ≤ (1 / 25 : ℝ) * (Q : ℝ) := by
    have hsq : (4 * Real.sqrt (2 * (Q : ℝ))) ^ 2 ≤ ((1 / 25 : ℝ) * (Q : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
    exact le_of_sq_le_sq hsq (by positivity)
  have h4sq : 4 * Real.sqrt (2 * (Q : ℝ)) * (Q : ℝ) ≤ (1 / 25 : ℝ) * (Q : ℝ) ^ 2 := by nlinarith
  nlinarith


/-! ## Concrete Non-Vacuity Witness (`p = 5, 7`, `k = 2, 3, 4`) -/

/-- Non-vacuity witness: prime primitive-character nonemptiness at `p = 5, 7` (both parities)
and pointwise lower bound at `q = 7`. -/
example :
    (primParityChars 5 2).Nonempty ∧
    (primParityChars 5 3).Nonempty ∧
    (primParityChars 7 4).Nonempty ∧
    ((7 : ℕ).totient : ℝ) - ((7 : ℝ) + 1) / 2 ≤ (primParityCount 7 3 : ℝ) :=
  ⟨primParityChars_prime_nonempty (by decide) (by decide) 2,
   primParityChars_prime_nonempty (by decide) (by decide) 3,
   primParityChars_prime_nonempty (by decide) (by decide) 4,
   primParityCount_ge_totient_sub (by omega) 3⟩

end Gamma1Density
