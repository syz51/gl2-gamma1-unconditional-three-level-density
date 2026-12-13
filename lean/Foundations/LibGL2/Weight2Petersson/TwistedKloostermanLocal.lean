/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Foundations.LibGL2.KloostermanSalie
import Foundations.LibGL2.Weight2Petersson.DivisorAndKloostermanCRT

/-!
# Local Prime-Power Hensel-Salié Bound for Generalized Kloosterman Sums

Proves the pure-Mathlib local prime-power bound for `generalizedKloosterman (p ^ a) (p ^ e) w m n`
(`p` prime, `a ≥ 1`) by splitting `d = u + t p^{j₁}` (`j = ⌊(e - v_p(|m|)) / 2⌋`, `j₁ = e - j ≥ a`)
so the congruence weight `w(d mod p^a)` is constant in `t` and character orthogonality collapses the
inner `t`-sum to a quadratic congruence with at most `4 ≤ e + 1` solutions mod `p^{j - g}`.

* `generalizedKloosterman_prime_pow_bound`:
  `‖generalizedKloosterman (p^a) (p^e) w m n‖ ≤ (e + 1) · p^{2a + 2 v_p(|m|) + 1} · √(p^e)`.
-/

set_option autoImplicit false

namespace Foundations.LibGL2.Weight2Petersson

open Complex Real Finset
open Foundations.LibGL2
open scoped Real BigOperators

/-- **Local Prime-Power Generalized Weil/Salié Bound:**
For any prime `p`, `a ≥ 1`, `e : ℕ`, bounded weight `‖w x‖ ≤ 1`, nonzero `m : ℤ`, and arbitrary `n : ℤ`:
`‖generalizedKloosterman (p^a) (p^e) w m n‖ ≤ (e + 1) * p^(2a + 2 v_p(|m|) + 1) * √(p^e)`. -/
theorem generalizedKloosterman_prime_pow_bound {p a e : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (w : ZMod (p ^ a) → ℂ) (hw : ∀ x, ‖w x‖ ≤ 1) {m : ℤ} (hm : m ≠ 0) (n : ℤ) :
    ‖generalizedKloosterman (p ^ a) (p ^ e) w m n‖ ≤
      ((e + 1 : ℕ) : ℝ) * ((p ^ (2 * a + 2 * m.natAbs.factorization p + 1) : ℕ) : ℝ) *
        Real.sqrt ((p ^ e : ℕ) : ℝ) := by
  set g : ℕ := m.natAbs.factorization p
  have hp_ne : p ≠ 0 := hp.ne_zero
  have hpa_ne : p ^ a ≠ 0 := pow_ne_zero a hp_ne
  have hpe_ne : p ^ e ≠ 0 := pow_ne_zero e hp_ne
  have hpae_ne : p ^ a * p ^ e ≠ 0 := mul_ne_zero hpa_ne hpe_ne
  have : NeZero (p ^ a) := ⟨hpa_ne⟩
  have : NeZero (p ^ e) := ⟨hpe_ne⟩
  have : NeZero (p ^ a * p ^ e) := ⟨hpae_ne⟩
  have htriv : ‖generalizedKloosterman (p ^ a) (p ^ e) w m n‖ ≤ ((p ^ (a + e) : ℕ) : ℝ) := by
    unfold generalizedKloosterman
    rw [dite_eq_right hpae_ne]
    calc ‖∑ d : ZMod (p ^ a * p ^ e), _‖
        ≤ ∑ d : ZMod (p ^ a * p ^ e),
            ‖if hd : IsUnit (ZMod.castHom (dvd_mul_left (p ^ e) (p ^ a)) (ZMod (p ^ e)) d) then
              w (ZMod.castHom (dvd_mul_right (p ^ a) (p ^ e)) (ZMod (p ^ a)) d) *
                addCharMod (p ^ e) ((m : ZMod (p ^ e)) * ((hd.unit⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e))) *
                addCharMod (p ^ a * p ^ e) ((n : ZMod (p ^ a * p ^ e)) * d)
            else 0‖ := norm_sum_le _ _
      _ ≤ ∑ _d : ZMod (p ^ a * p ^ e), (1 : ℝ) := Finset.sum_le_sum fun d _ => by
          split_ifs with hd
          · rw [norm_mul, norm_mul, norm_addCharMod, norm_addCharMod, mul_one, mul_one]; exact hw _
          · simp
      _ = ((p ^ (a + e) : ℕ) : ℝ) := by simp [ZMod.card, pow_add]
  by_cases hsmall : e ≤ 2 * a + 3 * g + 2
  · refine htriv.trans ?_
    have hsq : ((p ^ (a + e) : ℕ) : ℝ) ^ 2 ≤
        (((p ^ (2 * a + 2 * g + 1) : ℕ) : ℝ) * Real.sqrt ((p ^ e : ℕ) : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul,
        ← pow_mul, ← pow_mul, ← pow_add]
      exact_mod_cast Nat.pow_le_pow_right hp.pos (by omega : (a + e) * 2 ≤ (2 * a + 2 * g + 1) * 2 + e)
    have h1 : ((p ^ (a + e) : ℕ) : ℝ) ≤
        ((p ^ (2 * a + 2 * g + 1) : ℕ) : ℝ) * Real.sqrt ((p ^ e : ℕ) : ℝ) :=
      le_of_sq_le_sq hsq (by positivity)
    have he1 : (1 : ℝ) ≤ ((e + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos e
    calc ((p ^ (a + e) : ℕ) : ℝ)
        ≤ 1 * (((p ^ (2 * a + 2 * g + 1) : ℕ) : ℝ) * Real.sqrt ((p ^ e : ℕ) : ℝ)) := by rw [one_mul]; exact h1
      _ ≤ ((e + 1 : ℕ) : ℝ) * (((p ^ (2 * a + 2 * g + 1) : ℕ) : ℝ) * Real.sqrt ((p ^ e : ℕ) : ℝ)) := by gcongr
      _ = _ := by ring
  · -- Large exponent `e ≥ 2a + 3g + 3`: Hensel stationary-phase collapse.
    have he_big : 2 * a + 3 * g + 3 ≤ e := by omega
    set j : ℕ := (e - g) / 2
    set j₁ : ℕ := e - j
    have hj_ge_g1 : g + 1 ≤ j := by omega
    have hj_ge_a1 : a + 1 ≤ j := by omega
    have hj1_ge_j : j ≤ j₁ := by omega
    have hj1_ge_a : a ≤ j₁ := by omega
    have hj1_add_j : j₁ + j = e := by omega
    have h2j1_ge_e : e ≤ 2 * j₁ := by omega
    have h4_le_e1 : 4 ≤ e + 1 := by omega
    have hpj1_ne : p ^ j₁ ≠ 0 := pow_ne_zero j₁ hp_ne
    have hpaj_ne : p ^ (a + j) ≠ 0 := pow_ne_zero (a + j) hp_ne
    have hpjg_ne : p ^ (j - g) ≠ 0 := pow_ne_zero (j - g) hp_ne
    have : NeZero (p ^ j₁) := ⟨hpj1_ne⟩
    have : NeZero (p ^ (a + j)) := ⟨hpaj_ne⟩
    have : NeZero (p ^ (j - g)) := ⟨hpjg_ne⟩
    have hmul_split : p ^ a * p ^ e = p ^ j₁ * p ^ (a + j) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    -- Bijection `d ∈ ZMod (p^a * p^e)` ↔ `(u, t) ∈ ZMod (p^j₁) × ZMod (p^(a+j))` via `d = u + t * p^j₁`.
    let encode : ZMod (p ^ j₁) × ZMod (p ^ (a + j)) → ZMod (p ^ a * p ^ e) := fun p' =>
      ((p'.1.val + p'.2.val * p ^ j₁ : ℕ) : ZMod (p ^ a * p ^ e))
    have hencode_lt : ∀ p' : ZMod (p ^ j₁) × ZMod (p ^ (a + j)),
        p'.1.val + p'.2.val * p ^ j₁ < p ^ a * p ^ e := fun ⟨u, t⟩ => by
      rw [hmul_split]
      have hu : u.val < p ^ j₁ := u.val_lt
      have ht : t.val + 1 ≤ p ^ (a + j) := t.val_lt
      calc u.val + t.val * p ^ j₁ < p ^ j₁ + t.val * p ^ j₁ := by omega
        _ = (t.val + 1) * p ^ j₁ := by ring
        _ ≤ p ^ (a + j) * p ^ j₁ := Nat.mul_le_mul_right _ ht
        _ = p ^ j₁ * p ^ (a + j) := mul_comm _ _
    have hencode_val : ∀ p' : ZMod (p ^ j₁) × ZMod (p ^ (a + j)),
        (encode p').val = p'.1.val + p'.2.val * p ^ j₁ := fun p' =>
      ZMod.val_natCast_of_lt (hencode_lt p')
    have hencode_bij : Function.Bijective encode := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun ⟨u₁, t₁⟩ ⟨u₂, t₂⟩ h => ?_, by simp [ZMod.card, hmul_split]⟩
      have hv := congrArg ZMod.val h
      rw [hencode_val, hencode_val] at hv
      have hu1 := u₁.val_lt; have hu2 := u₂.val_lt
      have ht_eq : t₁.val = t₂.val := by
        have h1 := congrArg (· / p ^ j₁) hv
        rw [Nat.add_mul_div_right _ _ (pow_pos hp.pos j₁),
          Nat.add_mul_div_right _ _ (pow_pos hp.pos j₁),
          Nat.div_eq_of_lt hu1, Nat.div_eq_of_lt hu2, zero_add, zero_add] at h1
        exact h1
      have hu_eq : u₁.val = u₂.val := by dsimp only at hv; rw [ht_eq] at hv; omega
      exact Prod.ext (ZMod.val_injective _ hu_eq) (ZMod.val_injective _ ht_eq)
    let eUT := Equiv.ofBijective encode hencode_bij
    -- Rewrite the sum over `(u, t)` and collapse the `t`-sum by character orthogonality.
    have hunit_iff : ∀ u : ZMod (p ^ j₁), ∀ t : ZMod (p ^ (a + j)),
        IsUnit (ZMod.castHom (dvd_mul_left (p ^ e) (p ^ a)) (ZMod (p ^ e)) (encode (u, t))) ↔
          IsUnit u := fun u t => by
      have hcast : ZMod.castHom (dvd_mul_left (p ^ e) (p ^ a)) (ZMod (p ^ e)) (encode (u, t)) =
          ((u.val + t.val * p ^ j₁ : ℕ) : ZMod (p ^ e)) := by
        dsimp only [encode]; exact map_natCast _ _
      rw [hcast, ZMod.isUnit_iff_coprime, ← ZMod.natCast_zmod_val u, ZMod.isUnit_iff_coprime]
      rw [Nat.coprime_pow_right_iff (by omega : 0 < e), Nat.coprime_pow_right_iff (by omega : 0 < j₁)]
      have hdvd : p ∣ t.val * p ^ j₁ := dvd_mul_of_dvd_right (dvd_pow_self p (by omega : j₁ ≠ 0)) _
      obtain ⟨r, hr⟩ := hdvd
      rw [hr, Nat.coprime_comm, mul_comm p r, Nat.coprime_add_mul_right_right, Nat.coprime_comm,
        ZMod.natCast_zmod_val]
    have hsum_eq : generalizedKloosterman (p ^ a) (p ^ e) w m n =
        ∑ u : ZMod (p ^ j₁), ∑ t : ZMod (p ^ (a + j)),
          if hd : IsUnit (ZMod.castHom (dvd_mul_left (p ^ e) (p ^ a)) (ZMod (p ^ e)) (encode (u, t))) then
            w (ZMod.castHom (dvd_mul_right (p ^ a) (p ^ e)) (ZMod (p ^ a)) (encode (u, t))) *
              addCharMod (p ^ e) ((m : ZMod (p ^ e)) * ((hd.unit⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e))) *
              addCharMod (p ^ a * p ^ e) ((n : ZMod (p ^ a * p ^ e)) * encode (u, t))
          else 0 := by
      unfold generalizedKloosterman
      rw [dite_eq_right hpae_ne]
      rw [← Fintype.sum_equiv eUT
        (fun x : ZMod (p ^ j₁) × ZMod (p ^ (a + j)) =>
          if hd : IsUnit (ZMod.castHom (dvd_mul_left (p ^ e) (p ^ a)) (ZMod (p ^ e)) (encode x)) then
            w (ZMod.castHom (dvd_mul_right (p ^ a) (p ^ e)) (ZMod (p ^ a)) (encode x)) *
              addCharMod (p ^ e) ((m : ZMod (p ^ e)) * ((hd.unit⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e))) *
              addCharMod (p ^ a * p ^ e) ((n : ZMod (p ^ a * p ^ e)) * encode x)
          else 0) _ (fun _ => rfl)]
      exact Fintype.sum_prod_type _
    -- Evaluate each inner `t`-sum for a fixed `u : ZMod (p ^ j₁)`.
    have hinner_norm : ∀ u : ZMod (p ^ j₁),
        ‖∑ t : ZMod (p ^ (a + j)),
          if hd : IsUnit (ZMod.castHom (dvd_mul_left (p ^ e) (p ^ a)) (ZMod (p ^ e)) (encode (u, t))) then
            w (ZMod.castHom (dvd_mul_right (p ^ a) (p ^ e)) (ZMod (p ^ a)) (encode (u, t))) *
              addCharMod (p ^ e) ((m : ZMod (p ^ e)) * ((hd.unit⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e))) *
              addCharMod (p ^ a * p ^ e) ((n : ZMod (p ^ a * p ^ e)) * encode (u, t))
          else 0‖ ≤
        if IsUnit u ∧ ((n : ZMod (p ^ (a + j))) * ((u.val : ZMod (p ^ (a + j))) ^ 2) =
            ((p ^ a : ℕ) : ZMod (p ^ (a + j))) * (m : ZMod (p ^ (a + j)))) then
          ((p ^ (a + j) : ℕ) : ℝ) else 0 := by
      intro u
      by_cases hu : IsUnit u
      · have hu_pe : IsUnit (u.val : ZMod (p ^ e)) := by
          rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega : 0 < e)]
          have h1 := (ZMod.isUnit_iff_coprime u.val (p ^ j₁)).mp (by simpa using hu)
          exact (Nat.coprime_pow_right_iff (by omega : 0 < j₁) u.val p).mp h1
        let invU : ZMod (p ^ e) := (hu_pe.unit⁻¹ : (ZMod (p ^ e))ˣ)
        have hinvU_mul : (u.val : ZMod (p ^ e)) * invU = 1 := hu_pe.mul_val_inv
        have hpj1_sq : ((p ^ j₁ : ℕ) : ZMod (p ^ e)) ^ 2 = 0 := by
          rw [← Nat.cast_pow, ← pow_mul, ZMod.natCast_eq_zero_iff]
          exact Nat.pow_dvd_pow p (by omega)
        have hinv_t : ∀ t : ZMod (p ^ (a + j)),
            ∀ hd : IsUnit (ZMod.castHom (dvd_mul_left (p ^ e) (p ^ a)) (ZMod (p ^ e)) (encode (u, t))),
              ((hd.unit⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) =
                invU - invU ^ 2 * (t.val : ZMod (p ^ e)) * (p ^ j₁ : ℕ) := by
          intro t hd
          apply hd.mul_left_cancel
          rw [IsUnit.mul_val_inv]
          have hcast : ZMod.castHom (dvd_mul_left (p ^ e) (p ^ a)) (ZMod (p ^ e)) (encode (u, t)) =
              (u.val : ZMod (p ^ e)) + (t.val : ZMod (p ^ e)) * (p ^ j₁ : ℕ) := by
            dsimp only [encode]; rw [map_natCast, Nat.cast_add, Nat.cast_mul]
          rw [hcast]
          symm
          calc ((u.val : ZMod (p ^ e)) + (t.val : ZMod (p ^ e)) * (p ^ j₁ : ℕ)) *
                (invU - invU ^ 2 * (t.val : ZMod (p ^ e)) * (p ^ j₁ : ℕ))
              = (u.val : ZMod (p ^ e)) * invU +
                (1 - (u.val : ZMod (p ^ e)) * invU) * (invU * (t.val : ZMod (p ^ e)) * (p ^ j₁ : ℕ)) -
                invU ^ 2 * (t.val : ZMod (p ^ e)) ^ 2 * ((p ^ j₁ : ℕ) : ZMod (p ^ e)) ^ 2 := by ring
            _ = 1 := by rw [hinvU_mul, hpj1_sq]; ring
        have hw_const : ∀ t : ZMod (p ^ (a + j)),
            ZMod.castHom (dvd_mul_right (p ^ a) (p ^ e)) (ZMod (p ^ a)) (encode (u, t)) =
              (u.val : ZMod (p ^ a)) := fun t => by
          dsimp only [encode]
          rw [map_natCast, Nat.cast_add, Nat.cast_mul]
          have h0 : ((p ^ j₁ : ℕ) : ZMod (p ^ a)) = 0 :=
            (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.pow_dvd_pow p hj1_ge_a)
          rw [h0, mul_zero, add_zero]
        let invUZ : ℤ := (invU.val : ℤ)
        let linCoeff : ℤ := n - ((p ^ a : ℕ) : ℤ) * m * invUZ ^ 2
        have hterm_t : ∀ t : ZMod (p ^ (a + j)),
            (if hd : IsUnit (ZMod.castHom (dvd_mul_left (p ^ e) (p ^ a)) (ZMod (p ^ e)) (encode (u, t))) then
              w (ZMod.castHom (dvd_mul_right (p ^ a) (p ^ e)) (ZMod (p ^ a)) (encode (u, t))) *
                addCharMod (p ^ e) ((m : ZMod (p ^ e)) * ((hd.unit⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e))) *
                addCharMod (p ^ a * p ^ e) ((n : ZMod (p ^ a * p ^ e)) * encode (u, t))
            else 0) =
            (w (u.val : ZMod (p ^ a)) *
              addCharMod (p ^ e) ((m : ZMod (p ^ e)) * invU) *
              addCharMod (p ^ a * p ^ e) ((n : ZMod (p ^ a * p ^ e)) * (u.val : ZMod (p ^ a * p ^ e)))) *
              addCharMod (p ^ (a + j)) ((linCoeff : ZMod (p ^ (a + j))) * t) := fun t => by
          have hd : IsUnit (ZMod.castHom (dvd_mul_left (p ^ e) (p ^ a)) (ZMod (p ^ e)) (encode (u, t))) :=
            (hunit_iff u t).mpr hu
          simp only [hd, ↓reduceDIte, hw_const t, hinv_t t hd]
          have h1 : addCharMod (p ^ e)
                ((m : ZMod (p ^ e)) * (invU - invU ^ 2 * (t.val : ZMod (p ^ e)) * (p ^ j₁ : ℕ))) =
              addCharMod (p ^ e) ((m : ZMod (p ^ e)) * invU) *
                addCharMod (p ^ (a + j)) (((-((p ^ a : ℕ) : ℤ) * m * invUZ ^ 2 : ℤ) : ZMod (p ^ (a + j))) * t) := by
            have harg1 : (m : ZMod (p ^ e)) * (invU - invU ^ 2 * (t.val : ZMod (p ^ e)) * (p ^ j₁ : ℕ)) =
                (m : ZMod (p ^ e)) * invU + ((((p ^ j₁ : ℕ) : ℤ) * (-(m * invUZ ^ 2 * (t.val : ℤ))) : ℤ) : ZMod (p ^ e)) := by
              simp only [invUZ, Int.cast_mul, Int.cast_neg, Int.cast_pow, Int.cast_natCast, ZMod.natCast_zmod_val]; ring
            rw [harg1, addCharMod_add]
            congr 1
            let kZ : ℤ := -(m * invUZ ^ 2 * (t.val : ℤ))
            have hcancel1 : addCharMod (p ^ e) ((((p ^ j₁ : ℕ) : ℤ) * kZ : ℤ) : ZMod (p ^ e)) =
                addCharMod (p ^ j) (kZ : ZMod (p ^ j)) := by
              rw [show p ^ e = p ^ j₁ * p ^ j by rw [← pow_add, hj1_add_j]]
              exact addCharMod_mul_left_cancel hpj1_ne (pow_ne_zero j hp_ne) kZ
            have hcancel2 : addCharMod (p ^ (a + j)) ((((p ^ a : ℕ) : ℤ) * kZ : ℤ) : ZMod (p ^ (a + j))) =
                addCharMod (p ^ j) (kZ : ZMod (p ^ j)) := by
              rw [pow_add]
              exact addCharMod_mul_left_cancel hpa_ne (pow_ne_zero j hp_ne) kZ
            rw [hcancel1, ← hcancel2]
            congr 1; simp only [kZ, Int.cast_mul, Int.cast_neg, Int.cast_pow, Int.cast_natCast, ZMod.natCast_zmod_val]; ring
          have h2 : addCharMod (p ^ a * p ^ e) ((n : ZMod (p ^ a * p ^ e)) * encode (u, t)) =
              addCharMod (p ^ a * p ^ e) ((n : ZMod (p ^ a * p ^ e)) * (u.val : ZMod (p ^ a * p ^ e))) *
                addCharMod (p ^ (a + j)) ((n : ZMod (p ^ (a + j))) * t) := by
            have harg2 : (n : ZMod (p ^ a * p ^ e)) * encode (u, t) =
                (n : ZMod (p ^ a * p ^ e)) * (u.val : ZMod (p ^ a * p ^ e)) +
                  ((((p ^ j₁ : ℕ) : ℤ) * (n * (t.val : ℤ)) : ℤ) : ZMod (p ^ a * p ^ e)) := by
              simp only [encode, Nat.cast_add, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]; ring
            rw [harg2, addCharMod_add]
            congr 1
            have hcancel := addCharMod_mul_left_cancel hpj1_ne hpaj_ne (n * (t.val : ℤ))
            rw [← hmul_split] at hcancel
            rw [hcancel]; congr 1
            simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
          rw [h1, h2]
          have hlin : addCharMod (p ^ (a + j)) (((-((p ^ a : ℕ) : ℤ) * m * invUZ ^ 2 : ℤ) : ZMod (p ^ (a + j))) * t) *
              addCharMod (p ^ (a + j)) ((n : ZMod (p ^ (a + j))) * t) =
              addCharMod (p ^ (a + j)) ((linCoeff : ZMod (p ^ (a + j))) * t) := by
            rw [← addCharMod_add]; congr 1
            simp only [linCoeff, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_pow, Int.cast_natCast]; ring
          calc w (u.val : ZMod (p ^ a)) *
                (addCharMod (p ^ e) ((m : ZMod (p ^ e)) * invU) *
                  addCharMod (p ^ (a + j)) (((-((p ^ a : ℕ) : ℤ) * m * invUZ ^ 2 : ℤ) : ZMod (p ^ (a + j))) * t)) *
                (addCharMod (p ^ a * p ^ e) ((n : ZMod (p ^ a * p ^ e)) * (u.val : ZMod (p ^ a * p ^ e))) *
                  addCharMod (p ^ (a + j)) ((n : ZMod (p ^ (a + j))) * t))
              = (w (u.val : ZMod (p ^ a)) * addCharMod (p ^ e) ((m : ZMod (p ^ e)) * invU) *
                  addCharMod (p ^ a * p ^ e) ((n : ZMod (p ^ a * p ^ e)) * (u.val : ZMod (p ^ a * p ^ e)))) *
                (addCharMod (p ^ (a + j)) (((-((p ^ a : ℕ) : ℤ) * m * invUZ ^ 2 : ℤ) : ZMod (p ^ (a + j))) * t) *
                  addCharMod (p ^ (a + j)) ((n : ZMod (p ^ (a + j))) * t)) := by ring
            _ = _ := by rw [hlin]
        simp_rw [hterm_t, ← Finset.mul_sum, sum_addCharMod_mul]
        have hu_aj : IsUnit (u.val : ZMod (p ^ (a + j))) := by
          rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega : 0 < a + j)]
          exact (Nat.coprime_pow_right_iff (by omega : 0 < j₁) u.val p).mp
            ((ZMod.isUnit_iff_coprime u.val (p ^ j₁)).mp (by simpa using hu))
        have hinv_aj : (u.val : ZMod (p ^ (a + j))) * (invUZ : ZMod (p ^ (a + j))) = 1 := by
          have hdvd_aj : p ^ (a + j) ∣ p ^ e := Nat.pow_dvd_pow p (by omega)
          have hproj := congrArg (ZMod.castHom hdvd_aj (ZMod (p ^ (a + j)))) hinvU_mul
          rw [map_mul, map_one, map_natCast] at hproj
          have hinv_cast : ZMod.castHom hdvd_aj (ZMod (p ^ (a + j))) invU = (invUZ : ZMod (p ^ (a + j))) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val invU, map_natCast]
            simp [invUZ]
          rwa [hinv_cast] at hproj
        have hlin_iff : (linCoeff : ZMod (p ^ (a + j))) = 0 ↔
            (n : ZMod (p ^ (a + j))) * (u.val : ZMod (p ^ (a + j))) ^ 2 =
              ((p ^ a : ℕ) : ZMod (p ^ (a + j))) * (m : ZMod (p ^ (a + j))) := by
          have hmul_u2 : (linCoeff : ZMod (p ^ (a + j))) * (u.val : ZMod (p ^ (a + j))) ^ 2 =
              (n : ZMod (p ^ (a + j))) * (u.val : ZMod (p ^ (a + j))) ^ 2 -
                ((p ^ a : ℕ) : ZMod (p ^ (a + j))) * (m : ZMod (p ^ (a + j))) := by
            simp only [linCoeff, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
            calc ((n : ZMod (p ^ (a + j))) - ((p ^ a : ℕ) : ZMod (p ^ (a + j))) * (m : ZMod (p ^ (a + j))) *
                    (invUZ : ZMod (p ^ (a + j))) ^ 2) * (u.val : ZMod (p ^ (a + j))) ^ 2
                = (n : ZMod (p ^ (a + j))) * (u.val : ZMod (p ^ (a + j))) ^ 2 -
                    ((p ^ a : ℕ) : ZMod (p ^ (a + j))) * (m : ZMod (p ^ (a + j))) *
                      ((u.val : ZMod (p ^ (a + j))) * (invUZ : ZMod (p ^ (a + j)))) ^ 2 := by ring
              _ = _ := by rw [hinv_aj, one_pow, mul_one]
          constructor
          · intro h0; rw [h0, zero_mul] at hmul_u2; exact sub_eq_zero.mp hmul_u2.symm
          · intro heq; rw [heq, sub_self] at hmul_u2
            exact (hu_aj.pow 2).mul_left_eq_zero.mp hmul_u2
        by_cases hcond : (n : ZMod (p ^ (a + j))) * (u.val : ZMod (p ^ (a + j))) ^ 2 =
            ((p ^ a : ℕ) : ZMod (p ^ (a + j))) * (m : ZMod (p ^ (a + j)))
        · have h0 : (linCoeff : ZMod (p ^ (a + j))) = 0 := hlin_iff.mpr hcond
          simp only [h0, hu, hcond, and_self, ↓reduceIte, norm_mul, norm_addCharMod, mul_one,
            Complex.norm_natCast]
          calc ‖w (u.val : ZMod (p ^ a))‖ * ((p ^ (a + j) : ℕ) : ℝ)
              ≤ 1 * ((p ^ (a + j) : ℕ) : ℝ) := by gcongr; exact hw _
            _ = _ := one_mul _
        · have hne : (linCoeff : ZMod (p ^ (a + j))) ≠ 0 := fun h => hcond (hlin_iff.mp h)
          simp only [hne, ↓reduceIte, hcond, and_false, mul_zero, norm_zero, le_refl]
      · have h0 : ∀ t : ZMod (p ^ (a + j)),
            ¬ IsUnit (ZMod.castHom (dvd_mul_left (p ^ e) (p ^ a)) (ZMod (p ^ e)) (encode (u, t))) :=
          fun t h => hu ((hunit_iff u t).mp h)
        simp only [hu, false_and, ↓reduceIte, h0, ↓reduceDIte, Finset.sum_const_zero, norm_zero, le_refl]
    -- Count how many `u : ZMod (p^j₁)` satisfy the quadratic congruence.
    let S : Finset (ZMod (p ^ j₁)) := Finset.univ.filter fun u =>
      IsUnit u ∧ (n : ZMod (p ^ (a + j))) * (u.val : ZMod (p ^ (a + j))) ^ 2 =
        ((p ^ a : ℕ) : ZMod (p ^ (a + j))) * (m : ZMod (p ^ (a + j)))
    have hcard_S : S.card ≤ 4 * p ^ (j₁ - (j - g)) := by
      by_cases hne : S.Nonempty
      · obtain ⟨u₀, hu₀⟩ := hne
        have ⟨hu₀_u, hu₀_eq⟩ := (Finset.mem_filter.mp hu₀).2
        have hm_dvd : ((p ^ g : ℕ) : ℤ) ∣ m :=
          Int.ofNat_dvd_left.mpr (Nat.ordProj_dvd m.natAbs p)
        obtain ⟨m', hm'⟩ := hm_dvd
        have hm'_not_dvd : ¬ (p : ℤ) ∣ m' := by
          intro hpm'
          have hdvd_g1 : p ^ (g + 1) ∣ m.natAbs := by
            obtain ⟨r, rfl⟩ := hpm'
            have h1 : m = ((p ^ (g + 1) : ℕ) : ℤ) * r := by
              rw [hm', pow_succ]; push_cast; ring
            exact Int.ofNat_dvd_left.mp ⟨r, h1⟩
          have hle := (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hm)).mp hdvd_g1
          omega
        have hn_dvd : ((p ^ (a + g) : ℕ) : ℤ) ∣ n := by
          have hdvd_ag : p ^ (a + g) ∣ p ^ (a + j) := Nat.pow_dvd_pow p (by omega)
          have hproj := congrArg (ZMod.castHom hdvd_ag (ZMod (p ^ (a + g)))) hu₀_eq
          simp only [map_mul, map_pow, map_intCast, map_natCast] at hproj
          have hrhs0 : ((p ^ a : ℕ) : ZMod (p ^ (a + g))) * (m : ZMod (p ^ (a + g))) = 0 := by
            rw [hm', Int.cast_mul, Int.cast_natCast, ← mul_assoc, ← Nat.cast_mul, ← pow_add,
              ZMod.natCast_self, zero_mul]
          rw [hrhs0] at hproj
          have hu₀_ag : IsUnit (u₀.val : ZMod (p ^ (a + g))) := by
            rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega : 0 < a + g)]
            exact (Nat.coprime_pow_right_iff (by omega : 0 < j₁) u₀.val p).mp
              ((ZMod.isUnit_iff_coprime u₀.val (p ^ j₁)).mp (by simpa using hu₀_u))
          have hn0 : (n : ZMod (p ^ (a + g))) = 0 := (hu₀_ag.pow 2).mul_left_eq_zero.mp hproj
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hn0
        obtain ⟨n', hn'⟩ := hn_dvd
        have hcong_jg : ∀ u ∈ S,
            (n' : ZMod (p ^ (j - g))) * (u.val : ZMod (p ^ (j - g))) ^ 2 = (m' : ZMod (p ^ (j - g))) := by
          intro u hu
          have heq := (Finset.mem_filter.mp hu).2.2
          have hz0 : ((n * (u.val : ℤ) ^ 2 - ((p ^ a : ℕ) : ℤ) * m : ℤ) : ZMod (p ^ (a + j))) = 0 := by
            simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
            exact sub_eq_zero.mpr heq
          have hdvd_all := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz0
          have hfac_eq : n * (u.val : ℤ) ^ 2 - ((p ^ a : ℕ) : ℤ) * m =
              ((p ^ (a + g) : ℕ) : ℤ) * (n' * (u.val : ℤ) ^ 2 - m') := by
            rw [hn', hm', pow_add]; push_cast; ring
          have hpow_eq : ((p ^ (a + j) : ℕ) : ℤ) = ((p ^ (a + g) : ℕ) : ℤ) * ((p ^ (j - g) : ℕ) : ℤ) := by
            exact_mod_cast (show p ^ (a + j) = p ^ (a + g) * p ^ (j - g) by rw [← pow_add]; congr 1; omega)
          rw [hfac_eq, hpow_eq] at hdvd_all
          have hdvd_jg : ((p ^ (j - g) : ℕ) : ℤ) ∣ (n' * (u.val : ℤ) ^ 2 - m') :=
            (mul_dvd_mul_iff_left (by exact_mod_cast pow_ne_zero (a + g) hp_ne)).mp hdvd_all
          have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_jg
          simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast] at h0
          exact sub_eq_zero.mp h0
        have hn'_unit : IsUnit (n' : ZMod (p ^ (j - g))) := by
          have hcop : Nat.Coprime n'.natAbs p := by
            refine (hp.coprime_iff_not_dvd.mpr fun hpn' => hm'_not_dvd ?_).symm
            have h1 := hcong_jg u₀ hu₀
            have h2 := congrArg (ZMod.castHom (dvd_pow_self p (by omega : j - g ≠ 0)) (ZMod p)) h1
            simp only [map_mul, map_pow, map_intCast, map_natCast] at h2
            have hn0 : (n' : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.ofNat_dvd_left.mpr hpn')
            rw [hn0, zero_mul] at h2
            exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h2.symm
          have hu_abs : IsUnit ((n'.natAbs : ℕ) : ZMod (p ^ (j - g))) :=
            (ZMod.isUnit_iff_coprime _ _).mpr (hcop.pow_right (j - g))
          rcases Int.natAbs_eq n' with hpos | hneg
          · rw [hpos]; simpa using hu_abs
          · have : (n' : ZMod (p ^ (j - g))) = -((n'.natAbs : ℕ) : ZMod (p ^ (j - g))) := by
              simpa using congrArg (Int.cast (R := ZMod (p ^ (j - g)))) hneg
            rw [this]; exact hu_abs.neg
        let hdvd_proj : p ^ (j - g) ∣ p ^ j₁ := Nat.pow_dvd_pow p (by omega)
        let proj : ZMod (p ^ j₁) → ZMod (p ^ (j - g)) := ZMod.castHom hdvd_proj (ZMod (p ^ (j - g)))
        let a_sq : ZMod (p ^ (j - g)) := ((hn'_unit.unit⁻¹ : (ZMod (p ^ (j - g)))ˣ) : ZMod (p ^ (j - g))) *
          (m' : ZMod (p ^ (j - g)))
        let T : Finset (ZMod (p ^ (j - g))) := (Finset.univ.filter fun r : (ZMod (p ^ (j - g)))ˣ =>
            (r : ZMod (p ^ (j - g))) ^ 2 = a_sq).image (fun r : (ZMod (p ^ (j - g)))ˣ => (r : ZMod (p ^ (j - g))))
        have hT_card : T.card ≤ 4 := by
          refine Finset.card_image_le.trans ?_
          by_cases hp2 : p = 2
          · subst hp2; exact card_sq_eq_two_pow_le_four (by omega) a_sq
          · exact (card_sq_eq_odd_prime_pow_le_two hp hp2 (by omega) a_sq).trans (by norm_num)
        have hmaps : ∀ u ∈ S, proj u ∈ T := fun u hu => by
          have hu_u : IsUnit u := (Finset.mem_filter.mp hu).2.1
          have hpu_u : IsUnit (proj u) := hu_u.map (ZMod.castHom hdvd_proj (ZMod (p ^ (j - g))))
          have hpu_val : proj u = (u.val : ZMod (p ^ (j - g))) := by
            dsimp only [proj]; conv_lhs => rw [← ZMod.natCast_zmod_val u, map_natCast]
          have hsq : (proj u) ^ 2 = a_sq := by
            rw [hpu_val]
            have h1 := congrArg (((hn'_unit.unit⁻¹ : (ZMod (p ^ (j - g)))ˣ) : ZMod (p ^ (j - g))) * ·)
              (hcong_jg u hu)
            simpa [a_sq, ← mul_assoc, hn'_unit.val_inv_mul] using h1
          exact Finset.mem_image.mpr ⟨hpu_u.unit, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [IsUnit.unit_spec] using hsq⟩,
            IsUnit.unit_spec hpu_u⟩
        have hfib_le : ∀ r : ZMod (p ^ (j - g)),
            (S.filter (fun u => proj u = r)).card ≤ p ^ (j₁ - (j - g)) := fun r => by
          have : NeZero (p ^ (j₁ - (j - g))) := ⟨pow_ne_zero _ hp_ne⟩
          let liftR : ZMod (p ^ (j₁ - (j - g))) → ZMod (p ^ j₁) := fun k =>
            ((r.val + k.val * p ^ (j - g) : ℕ) : ZMod (p ^ j₁))
          have hsub : S.filter (fun u => proj u = r) ⊆ Finset.univ.image liftR := by
            intro u hu
            have hpu : proj u = r := (Finset.mem_filter.mp hu).2
            have hrem : u.val % p ^ (j - g) = r.val := by
              have h1 := congrArg ZMod.val hpu
              rw [show proj u = (u.val : ZMod (p ^ (j - g))) by
                dsimp only [proj]; conv_lhs => rw [← ZMod.natCast_zmod_val u, map_natCast],
                ZMod.val_natCast] at h1
              exact h1
            have hdiv_lt : u.val / p ^ (j - g) < p ^ (j₁ - (j - g)) := by
              rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos _), ← pow_add,
                show j₁ - (j - g) + (j - g) = j₁ by omega]
              exact u.val_lt
            refine Finset.mem_image.mpr ⟨((u.val / p ^ (j - g) : ℕ) : ZMod (p ^ (j₁ - (j - g)))), Finset.mem_univ _, ?_⟩
            simp only [liftR, ZMod.val_natCast_of_lt hdiv_lt, ← hrem, Nat.mod_add_div', ZMod.natCast_zmod_val]
          exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [ZMod.card]))
        calc S.card = ∑ r ∈ T, (S.filter (fun u => proj u = r)).card :=
              Finset.card_eq_sum_card_fiberwise hmaps
          _ ≤ ∑ _r ∈ T, p ^ (j₁ - (j - g)) := Finset.sum_le_sum fun r _ => hfib_le r
          _ = T.card * p ^ (j₁ - (j - g)) := by simp
          _ ≤ 4 * p ^ (j₁ - (j - g)) := Nat.mul_le_mul_right _ hT_card
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    have htotal : ‖generalizedKloosterman (p ^ a) (p ^ e) w m n‖ ≤
        (S.card : ℝ) * ((p ^ (a + j) : ℕ) : ℝ) := by
      rw [hsum_eq]
      calc ‖∑ u : ZMod (p ^ j₁), _‖
          ≤ ∑ u : ZMod (p ^ j₁), ‖∑ t : ZMod (p ^ (a + j)), _‖ := norm_sum_le _ _
        _ ≤ ∑ u : ZMod (p ^ j₁), if IsUnit u ∧ (n : ZMod (p ^ (a + j))) * (u.val : ZMod (p ^ (a + j))) ^ 2 =
              ((p ^ a : ℕ) : ZMod (p ^ (a + j))) * (m : ZMod (p ^ (a + j))) then
                ((p ^ (a + j) : ℕ) : ℝ) else 0 := Finset.sum_le_sum fun u _ => hinner_norm u
        _ = ∑ _u ∈ S, ((p ^ (a + j) : ℕ) : ℝ) := by rw [← Finset.sum_filter]
        _ = (S.card : ℝ) * ((p ^ (a + j) : ℕ) : ℝ) := by simp
    have hpow_comb : ((p ^ (j₁ - (j - g)) : ℕ) : ℝ) * ((p ^ (a + j) : ℕ) : ℝ) ≤
        ((p ^ (2 * a + 2 * g + 1) : ℕ) : ℝ) * Real.sqrt ((p ^ e : ℕ) : ℝ) := by
      have hexp_eq : (j₁ - (j - g)) + (a + j) = a + g + j₁ := by omega
      have hsq : (((p ^ (j₁ - (j - g)) : ℕ) : ℝ) * ((p ^ (a + j) : ℕ) : ℝ)) ^ 2 ≤
          (((p ^ (2 * a + 2 * g + 1) : ℕ) : ℝ) * Real.sqrt ((p ^ e : ℕ) : ℝ)) ^ 2 := by
        rw [← Nat.cast_mul, ← pow_add, hexp_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
          ← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul, ← pow_mul, ← pow_mul, ← pow_add]
        exact_mod_cast Nat.pow_le_pow_right hp.pos (by omega : (a + g + j₁) * 2 ≤ (2 * a + 2 * g + 1) * 2 + e)
      exact le_of_sq_le_sq hsq (by positivity)
    calc ‖generalizedKloosterman (p ^ a) (p ^ e) w m n‖
        ≤ (S.card : ℝ) * ((p ^ (a + j) : ℕ) : ℝ) := htotal
      _ ≤ ((4 * p ^ (j₁ - (j - g)) : ℕ) : ℝ) * ((p ^ (a + j) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_S) (by positivity)
      _ = (4 : ℝ) * (((p ^ (j₁ - (j - g)) : ℕ) : ℝ) * ((p ^ (a + j) : ℕ) : ℝ)) := by push_cast; ring
      _ ≤ ((e + 1 : ℕ) : ℝ) * (((p ^ (2 * a + 2 * g + 1) : ℕ) : ℝ) * Real.sqrt ((p ^ e : ℕ) : ℝ)) :=
          mul_le_mul (by exact_mod_cast h4_le_e1) hpow_comb (by positivity) (by positivity)
      _ = ((e + 1 : ℕ) : ℝ) * ((p ^ (2 * a + 2 * g + 1) : ℕ) : ℝ) * Real.sqrt ((p ^ e : ℕ) : ℝ) := by ring

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: local prime-power Hensel-Salié bound at `p = 5`, `a = 1`, `e = 6`
(in the stationary-phase regime `e ≥ 2a + 3g + 3`). -/
example (w : ZMod (5 ^ 1) → ℂ) (hw : ∀ x, ‖w x‖ ≤ 1) :
    ‖generalizedKloosterman (5 ^ 1) (5 ^ 6) w 1 3‖ ≤
      ((6 + 1 : ℕ) : ℝ) * ((5 ^ (2 * 1 + 2 * (1 : ℤ).natAbs.factorization 5 + 1) : ℕ) : ℝ) *
        Real.sqrt ((5 ^ 6 : ℕ) : ℝ) :=
  generalizedKloosterman_prime_pow_bound (by decide) le_rfl w hw (by decide) 3

end Foundations.LibGL2.Weight2Petersson
