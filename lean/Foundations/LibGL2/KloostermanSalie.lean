/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-GL2` :
Elementary prime-power Kloosterman primitives: gcd reduction (`kloostermanSum_prime_pow_dvd`),
quadratic Gauss sum norm (`norm_quadGaussSum_sq`), square-root counts mod `p^j` (all primes
including `p = 2`), and stationary-phase Hensel collapse (`kloostermanSum_prime_pow_hensel`).
-/
import Foundations.LibGL2.Kloosterman
import Mathlib.FieldTheory.Finite.Basic

set_option autoImplicit false

namespace Foundations.LibGL2

open Complex Finset
open scoped Real ComplexConjugate BigOperators

/-! ## 1. Prime-Power GCD Reduction & Quadratic Gauss Sum Norm -/

private def projUnitsPrimePow (p e : ℕ) (he : 2 ≤ e) :
    (ZMod (p ^ e))ˣ →* (ZMod (p ^ (e - 1)))ˣ :=
  Units.map (ZMod.castHom (Nat.pow_dvd_pow p (by omega : e - 1 ≤ e)) (ZMod (p ^ (e - 1)))).toMonoidHom

private lemma card_fiber_units_prime_pow {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e)
    [NeZero (p ^ e)] [NeZero (p ^ (e - 1))]
    (u : (ZMod (p ^ (e - 1)))ˣ) :
    (Finset.univ.filter fun d : (ZMod (p ^ e))ˣ => projUnitsPrimePow p e he d = u).card = p := by
  have hdvd : p ^ (e - 1) ∣ p ^ e := Nat.pow_dvd_pow p (by omega)
  let proj := projUnitsPrimePow p e he
  have hproj_surj : Function.Surjective proj := by
    intro v
    have hcop_v : Nat.Coprime v.val.val p :=
      ((ZMod.isUnit_iff_coprime _ _).mp (by rw [ZMod.natCast_zmod_val]; exact v.isUnit)).coprime_dvd_right
        (dvd_pow_self p (by omega))
    have hunit_pe : IsUnit (v.val.val : ZMod (p ^ e)) :=
      (ZMod.isUnit_iff_coprime _ _).mpr (hcop_v.pow_right e)
    refine ⟨hunit_pe.unit, Units.ext ?_⟩
    change ZMod.castHom hdvd (ZMod (p ^ (e - 1))) (v.val.val : ZMod (p ^ e)) = (v : ZMod (p ^ (e - 1)))
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hconst : ∀ v : (ZMod (p ^ (e - 1)))ˣ,
      (Finset.univ.filter fun d : (ZMod (p ^ e))ˣ => proj d = v).card =
      (Finset.univ.filter fun d : (ZMod (p ^ e))ˣ => proj d = 1).card := by
    intro v
    obtain ⟨d₀, rfl⟩ := hproj_surj v
    refine Finset.card_bij (fun d _ => d * d₀⁻¹) ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      rw [map_mul, map_inv, hd, mul_inv_cancel]
    · intro _ _ _ _ h; exact mul_right_cancel h
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact ⟨y * d₀, by simp [map_mul, hy], by simp⟩
  change (Finset.univ.filter fun d : (ZMod (p ^ e))ˣ => proj d = u).card = p
  rw [hconst u]
  have htot : Fintype.card (ZMod (p ^ e))ˣ =
      ∑ v : (ZMod (p ^ (e - 1)))ˣ, (Finset.univ.filter fun d : (ZMod (p ^ e))ˣ => proj d = v).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := proj) (fun _ _ => Finset.mem_univ _)]
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ZMod.card_units_eq_totient] at htot
  rw [Nat.totient_prime_pow hp (by omega : 0 < e),
    Nat.totient_prime_pow hp (by omega : 0 < e - 1)] at htot
  have hpow_eq : p ^ (e - 1) * (p - 1) = (p ^ (e - 1 - 1) * (p - 1)) * p := by
    have : e - 1 = (e - 1 - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  have hpos : 0 < p ^ (e - 1 - 1) * (p - 1) :=
    mul_pos (pow_pos hp.pos _) (Nat.sub_pos_of_lt hp.one_lt)
  rw [hpow_eq] at htot
  exact (Nat.mul_left_cancel hpos htot).symm

private lemma kloostermanSum_prime_pow_dvd_term {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e)
    [NeZero (p ^ e)] [NeZero (p ^ (e - 1))] (m' n' : ℤ) (d : (ZMod (p ^ e))ˣ) :
    addCharMod (p ^ e) ((((p : ℤ) * m' : ℤ) : ZMod (p ^ e)) * ((d⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) +
      (((p : ℤ) * n' : ℤ) : ZMod (p ^ e)) * (d : ZMod (p ^ e))) =
    addCharMod (p ^ (e - 1)) ((m' : ZMod (p ^ (e - 1))) *
        (((projUnitsPrimePow p e he d)⁻¹ : (ZMod (p ^ (e - 1)))ˣ) : ZMod (p ^ (e - 1))) +
      (n' : ZMod (p ^ (e - 1))) * ((projUnitsPrimePow p e he d : (ZMod (p ^ (e - 1)))ˣ) : ZMod (p ^ (e - 1)))) := by
  have hp_ne : p ≠ 0 := hp.ne_zero
  have hdvd : p ^ (e - 1) ∣ p ^ e := Nat.pow_dvd_pow p (by omega)
  have hpe_eq : p ^ e = p * p ^ (e - 1) := by
    conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ, mul_comm]
  let aZ : ℤ := ((d⁻¹ : (ZMod (p ^ e))ˣ).val.val : ℤ)
  let dZ : ℤ := (d.val.val : ℤ)
  have hL_eq : ((((p : ℤ) * m' : ℤ) : ZMod (p ^ e)) * ((d⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) +
      (((p : ℤ) * n' : ℤ) : ZMod (p ^ e)) * (d : ZMod (p ^ e))) =
      (((p : ℤ) * (m' * aZ + n' * dZ) : ℤ) : ZMod (p ^ e)) := by
    simp only [aZ, dZ, Int.cast_mul, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]; ring
  have hR_eq : (m' : ZMod (p ^ (e - 1))) *
        (((projUnitsPrimePow p e he d)⁻¹ : (ZMod (p ^ (e - 1)))ˣ) : ZMod (p ^ (e - 1))) +
      (n' : ZMod (p ^ (e - 1))) * ((projUnitsPrimePow p e he d : (ZMod (p ^ (e - 1)))ˣ) : ZMod (p ^ (e - 1))) =
      ((m' * aZ + n' * dZ : ℤ) : ZMod (p ^ (e - 1))) := by
    have ha_proj : (((projUnitsPrimePow p e he d)⁻¹ : (ZMod (p ^ (e - 1)))ˣ) : ZMod (p ^ (e - 1))) =
        (aZ : ZMod (p ^ (e - 1))) := by
      change ZMod.castHom hdvd (ZMod (p ^ (e - 1))) ((d⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) = _
      have hnat := ZMod.natCast_zmod_val ((d⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e))
      conv_lhs => rw [← hnat, map_natCast]
      simp [aZ]
    have hd_proj : ((projUnitsPrimePow p e he d : (ZMod (p ^ (e - 1)))ˣ) : ZMod (p ^ (e - 1))) =
        (dZ : ZMod (p ^ (e - 1))) := by
      change ZMod.castHom hdvd (ZMod (p ^ (e - 1))) (d : ZMod (p ^ e)) = _
      have hnat := ZMod.natCast_zmod_val (d : ZMod (p ^ e))
      conv_lhs => rw [← hnat, map_natCast]
      simp [dZ]
    rw [ha_proj, hd_proj]; push_cast; ring
  rw [hL_eq, hR_eq, addCharMod_intCast (pow_ne_zero e hp_ne),
    addCharMod_intCast (pow_ne_zero (e - 1) hp_ne)]
  congr 1
  rw [hpe_eq]
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_ne
  push_cast; field_simp [hpC]

private lemma sum_fiberwise_const {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (g : β → ℂ) (k : ℕ)
    (hk : ∀ b : β, (Finset.univ.filter fun a : α => f a = b).card = k) :
    ∑ a : α, g (f a) = (k : ℂ) * ∑ b : β, g b := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hcongr : ∑ a ∈ Finset.univ.filter (fun a => f a = b), g (f a) =
      ∑ _a ∈ Finset.univ.filter (fun a => f a = b), g b :=
    Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
  rw [hcongr, Finset.sum_const, hk b, nsmul_eq_mul]

/-- Exact gcd-reduction for prime-power Kloosterman sums: if `p ∣ m`, `p ∣ n`, and `2 ≤ e`, then
`S(m, n; p^e) = p · S(m/p, n/p; p^(e-1))`. -/
lemma kloostermanSum_prime_pow_dvd {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) {m n : ℤ}
    (hm : (p : ℤ) ∣ m) (hn : (p : ℤ) ∣ n) :
    kloostermanSum m n (p ^ e) = (p : ℂ) * kloostermanSum (m / p) (n / p) (p ^ (e - 1)) := by
  obtain ⟨m', rfl⟩ := hm
  obtain ⟨n', rfl⟩ := hn
  have hp_ne : p ≠ 0 := hp.ne_zero
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp_ne⟩
  have : NeZero (p ^ (e - 1)) := ⟨pow_ne_zero (e - 1) hp_ne⟩
  rw [kloostermanSum_eq_sum, kloostermanSum_eq_sum,
    Int.mul_ediv_cancel_left _ (by exact_mod_cast hp_ne),
    Int.mul_ediv_cancel_left _ (by exact_mod_cast hp_ne)]
  refine (Finset.sum_congr rfl fun d _ =>
    kloostermanSum_prime_pow_dvd_term hp he m' n' d).trans ?_
  exact sum_fiberwise_const (projUnitsPrimePow p e he)
    (fun u => addCharMod (p ^ (e - 1)) ((m' : ZMod (p ^ (e - 1))) *
      ((u⁻¹ : (ZMod (p ^ (e - 1)))ˣ) : ZMod (p ^ (e - 1))) +
      (n' : ZMod (p ^ (e - 1))) * (u : ZMod (p ^ (e - 1)))))
    p (card_fiber_units_prime_pow hp he)

/-- Squared norm of a nondegenerate quadratic Gauss sum mod an odd prime `p`:
`‖∑_{t ∈ ZMod p} e((a t² + b t) / p)‖² = p` for `a ≠ 0` and odd prime `p`. -/
lemma norm_quadGaussSum_sq {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2) {a b : ZMod p} (ha : a ≠ 0) :
    ‖∑ t : ZMod p, addCharMod p (a * t ^ 2 + b * t)‖ ^ 2 = (p : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2'
    · exact hp.ne_one h1
    · exact hp2 h2'
  have hsq : ((‖∑ t : ZMod p, addCharMod p (a * t ^ 2 + b * t)‖ ^ 2 : ℝ) : ℂ) = (p : ℂ) := by
    rw [Complex.ofReal_pow, ← Complex.conj_mul', map_sum, Finset.sum_mul_sum]
    have hreidx : (∑ s : ZMod p, ∑ t : ZMod p,
        conj (addCharMod p (a * s ^ 2 + b * s)) * addCharMod p (a * t ^ 2 + b * t)) =
        ∑ h : ZMod p, addCharMod p (a * h ^ 2 + b * h) *
          ∑ s : ZMod p, addCharMod p ((2 * a * h) * s) := by
      calc ∑ s : ZMod p, ∑ t : ZMod p,
            conj (addCharMod p (a * s ^ 2 + b * s)) * addCharMod p (a * t ^ 2 + b * t)
          = ∑ s : ZMod p, ∑ h : ZMod p,
              addCharMod p (a * h ^ 2 + b * h) * addCharMod p ((2 * a * h) * s) := by
              refine Finset.sum_congr rfl fun s _ => ?_
              refine Fintype.sum_equiv (Equiv.addLeft (-s)) _ _ fun t => ?_
              rw [conj_addCharMod, ← addCharMod_add, ← addCharMod_add]
              congr 1
              change -(a * s ^ 2 + b * s) + (a * t ^ 2 + b * t) =
                a * (-s + t) ^ 2 + b * (-s + t) + 2 * a * (-s + t) * s
              ring
        _ = ∑ h : ZMod p, ∑ s : ZMod p,
              addCharMod p (a * h ^ 2 + b * h) * addCharMod p ((2 * a * h) * s) :=
              Finset.sum_comm
        _ = ∑ h : ZMod p, addCharMod p (a * h ^ 2 + b * h) *
              ∑ s : ZMod p, addCharMod p ((2 * a * h) * s) :=
              Finset.sum_congr rfl fun h _ => (Finset.mul_sum _ _ _).symm
    rw [hreidx]
    have hinner : ∀ h : ZMod p,
        addCharMod p (a * h ^ 2 + b * h) * ∑ s : ZMod p, addCharMod p ((2 * a * h) * s) =
          if h = 0 then (p : ℂ) else 0 := by
      intro h
      rw [sum_addCharMod_mul]
      by_cases hh : h = 0
      · subst hh; simp
      · have h2ah : 2 * a * h ≠ 0 := mul_ne_zero (mul_ne_zero h2ne ha) hh
        simp [hh, h2ah]
    simp_rw [hinner]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact_mod_cast hsq

/-! ## 2. Square-Root Counting & Stationary-Phase Hensel Collapse -/

/-- Number of square roots of `a` in `(ZMod (p^j))ˣ` is at most `2` for odd prime `p` (`j ≥ 1`). -/
lemma card_sq_eq_odd_prime_pow_le_two {p j : ℕ} [NeZero (p ^ j)] (hp : p.Prime) (hp2 : p ≠ 2)
    (hj : 1 ≤ j) (a : ZMod (p ^ j)) :
    (Finset.univ.filter fun u : (ZMod (p ^ j))ˣ => (u : ZMod (p ^ j)) ^ 2 = a).card ≤ 2 := by
  set S := Finset.univ.filter fun u : (ZMod (p ^ j))ˣ => (u : ZMod (p ^ j)) ^ 2 = a
  by_cases hne : S.Nonempty
  · obtain ⟨u₀, hu₀⟩ := hne
    have hu₀_sq : (u₀ : ZMod (p ^ j)) ^ 2 = a := (Finset.mem_filter.mp hu₀).2
    have hsub : S ⊆ ({u₀, -u₀} : Finset (ZMod (p ^ j))ˣ) := by
      intro u hu
      have hu_sq : (u : ZMod (p ^ j)) ^ 2 = (u₀ : ZMod (p ^ j)) ^ 2 :=
        (Finset.mem_filter.mp hu).2.trans hu₀_sq.symm
      have hdiff : ((u : ZMod (p ^ j)) - (u₀ : ZMod (p ^ j))) *
          ((u : ZMod (p ^ j)) + (u₀ : ZMod (p ^ j))) = 0 := by linear_combination hu_sq
      have hdvd : ((p ^ j : ℕ) : ℤ) ∣ (((u.val.val : ℤ) - (u₀.val.val : ℤ)) *
          ((u.val.val : ℤ) + (u₀.val.val : ℤ))) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa [ZMod.natCast_zmod_val] using hdiff
      have hnotboth : ¬ ((p : ℤ) ∣ ((u.val.val : ℤ) - (u₀.val.val : ℤ)) ∧
          (p : ℤ) ∣ ((u.val.val : ℤ) + (u₀.val.val : ℤ))) := by
        rintro ⟨h1, h2⟩
        have h2u : (p : ℤ) ∣ (2 * (u₀.val.val : ℤ)) := by
          have : 2 * (u₀.val.val : ℤ) = ((u.val.val : ℤ) + (u₀.val.val : ℤ)) -
              ((u.val.val : ℤ) - (u₀.val.val : ℤ)) := by ring
          rw [this]; exact dvd_sub h2 h1
        have h2u' : p ∣ 2 * u₀.val.val := Int.ofNat_dvd.mp (by exact_mod_cast h2u)
        rcases hp.dvd_mul.mp h2u' with hp_dvd_2 | hp_dvd_u0
        · rcases (Nat.dvd_prime Nat.prime_two).mp hp_dvd_2 with h1' | h2'
          · exact hp.ne_one h1'
          · exact hp2 h2'
        · have hcop : Nat.Coprime u₀.val.val (p ^ j) := by
            rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact u₀.isUnit
          have hcop_p : Nat.Coprime u₀.val.val p := hcop.coprime_dvd_right (dvd_pow_self p (by omega))
          exact hp.ne_one (Nat.eq_one_of_dvd_one (hcop_p.symm.dvd_of_dvd_mul_left (dvd_mul_of_dvd_left hp_dvd_u0 1)))
      have hdvd_nat : p ^ j ∣ Int.natAbs ((u.val.val : ℤ) - (u₀.val.val : ℤ)) *
          Int.natAbs ((u.val.val : ℤ) + (u₀.val.val : ℤ)) := by
        rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp hdvd
      by_cases h1 : (p : ℤ) ∣ ((u.val.val : ℤ) - (u₀.val.val : ℤ))
      · have h2 : ¬ (p : ℤ) ∣ ((u.val.val : ℤ) + (u₀.val.val : ℤ)) := fun h2 => hnotboth ⟨h1, h2⟩
        have hcop2 : Nat.Coprime (p ^ j) (Int.natAbs ((u.val.val : ℤ) + (u₀.val.val : ℤ))) :=
          (hp.coprime_iff_not_dvd.mpr fun h => h2 (Int.ofNat_dvd_left.mpr h)).pow_left j
        have hd1 : ((p ^ j : ℕ) : ℤ) ∣ ((u.val.val : ℤ) - (u₀.val.val : ℤ)) :=
          Int.ofNat_dvd_left.mpr (hcop2.dvd_of_dvd_mul_right hdvd_nat)
        have heq : (u : ZMod (p ^ j)) = (u₀ : ZMod (p ^ j)) := by
          have hz : ((((u.val.val : ℤ) - (u₀.val.val : ℤ)) : ℤ) : ZMod (p ^ j)) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd1
          simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val] at hz
          exact sub_eq_zero.mp hz
        exact Finset.mem_insert.mpr (Or.inl (Units.ext heq))
      · have hcop1 : Nat.Coprime (p ^ j) (Int.natAbs ((u.val.val : ℤ) - (u₀.val.val : ℤ))) :=
          (hp.coprime_iff_not_dvd.mpr fun h => h1 (Int.ofNat_dvd_left.mpr h)).pow_left j
        have hd2 : ((p ^ j : ℕ) : ℤ) ∣ ((u.val.val : ℤ) + (u₀.val.val : ℤ)) :=
          Int.ofNat_dvd_left.mpr (hcop1.dvd_of_dvd_mul_left hdvd_nat)
        have heq : (u : ZMod (p ^ j)) = -(u₀ : ZMod (p ^ j)) := by
          have hz : ((((u.val.val : ℤ) + (u₀.val.val : ℤ)) : ℤ) : ZMod (p ^ j)) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd2
          simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] at hz
          exact eq_neg_of_add_eq_zero_left hz
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Units.ext (by simpa using heq))))
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

/-- Number of square roots of `a` in `(ZMod (2^j))ˣ` is at most `4` for every `j ≥ 1`. -/
lemma card_sq_eq_two_pow_le_four {j : ℕ} (hj : 1 ≤ j) (a : ZMod (2 ^ j)) :
    (Finset.univ.filter fun u : (ZMod (2 ^ j))ˣ => (u : ZMod (2 ^ j)) ^ 2 = a).card ≤ 4 := by
  set S := Finset.univ.filter fun u : (ZMod (2 ^ j))ˣ => (u : ZMod (2 ^ j)) ^ 2 = a
  by_cases hne : S.Nonempty
  · obtain ⟨u₀, hu₀⟩ := hne
    have hu₀_sq : (u₀ : ZMod (2 ^ j)) ^ 2 = a := (Finset.mem_filter.mp hu₀).2
    rcases eq_or_lt_of_le hj with rfl | hj2
    · calc S.card ≤ Fintype.card (ZMod (2 ^ 1))ˣ := Finset.card_le_univ _
        _ = 1 := by rw [ZMod.card_units_eq_totient]; decide
        _ ≤ 4 := by norm_num
    · let shift : ZMod (2 ^ j) := (2 ^ (j - 1) : ℕ)
      let T : Finset (ZMod (2 ^ j)) :=
        {(u₀ : ZMod (2 ^ j)), -(u₀ : ZMod (2 ^ j)),
         (u₀ : ZMod (2 ^ j)) + shift, -(u₀ : ZMod (2 ^ j)) + shift}
      have hsub : S.image (fun u : (ZMod (2 ^ j))ˣ => (u : ZMod (2 ^ j))) ⊆ T := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
        have hu_sq : (u : ZMod (2 ^ j)) ^ 2 = (u₀ : ZMod (2 ^ j)) ^ 2 :=
          (Finset.mem_filter.mp hu).2.trans hu₀_sq.symm
        have hdiff : ((u : ZMod (2 ^ j)) - (u₀ : ZMod (2 ^ j))) *
            ((u : ZMod (2 ^ j)) + (u₀ : ZMod (2 ^ j))) = 0 := by linear_combination hu_sq
        have hdvd : ((2 ^ j : ℕ) : ℤ) ∣ (((u.val.val : ℤ) - (u₀.val.val : ℤ)) *
            ((u.val.val : ℤ) + (u₀.val.val : ℤ))) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          simpa [ZMod.natCast_zmod_val] using hdiff
        have hnot4 : ¬ ((4 : ℤ) ∣ ((u.val.val : ℤ) - (u₀.val.val : ℤ)) ∧
            (4 : ℤ) ∣ ((u.val.val : ℤ) + (u₀.val.val : ℤ))) := by
          rintro ⟨h1, h2⟩
          have h2u : (4 : ℤ) ∣ (2 * (u₀.val.val : ℤ)) := by
            have : 2 * (u₀.val.val : ℤ) = ((u.val.val : ℤ) + (u₀.val.val : ℤ)) -
                ((u.val.val : ℤ) - (u₀.val.val : ℤ)) := by ring
            rw [this]; exact dvd_sub h2 h1
          have h2_dvd : (2 : ℤ) ∣ (u₀.val.val : ℤ) := by obtain ⟨t, ht⟩ := h2u; exact ⟨t, by linarith⟩
          have hcop : Nat.Coprime u₀.val.val (2 ^ j) := by
            rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact u₀.isUnit
          have hcop2 : Nat.Coprime u₀.val.val 2 := hcop.coprime_dvd_right (dvd_pow_self 2 (by omega))
          have h2_nat : 2 ∣ u₀.val.val := Int.ofNat_dvd.mp (by exact_mod_cast h2_dvd)
          exact absurd (hcop2.symm.dvd_of_dvd_mul_left (dvd_mul_of_dvd_left h2_nat 1)) (by decide)
        have hmod_cases : ∀ (z : ℤ), ((2 ^ (j - 1) : ℕ) : ℤ) ∣ z →
            (z : ZMod (2 ^ j)) = 0 ∨ (z : ZMod (2 ^ j)) = shift := by
          rintro z ⟨t, rfl⟩
          have h2pow : ((2 ^ j : ℕ) : ℤ) = ((2 ^ (j - 1) : ℕ) : ℤ) * 2 := by
            exact_mod_cast (show 2 ^ j = 2 ^ (j - 1) * 2 by
              rw [← pow_succ, Nat.sub_add_cancel (by omega)])
          rcases Int.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · left
            have hpow : ((2 ^ (j - 1) : ℕ) : ℤ) * (k + k) = ((2 ^ j : ℕ) : ℤ) * k := by
              rw [h2pow]; ring
            rw [hpow]
            exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨k, rfl⟩
          · right
            have hpow : ((2 ^ (j - 1) : ℕ) : ℤ) * (2 * k + 1) - ((2 ^ (j - 1) : ℕ) : ℤ) =
                ((2 ^ j : ℕ) : ℤ) * k := by
              rw [h2pow]; ring
            have hz0 : ((((2 ^ (j - 1) : ℕ) : ℤ) * (2 * k + 1) - ((2 ^ (j - 1) : ℕ) : ℤ) : ℤ) : ZMod (2 ^ j)) = 0 :=
              (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨k, hpow⟩
            rw [Int.cast_sub] at hz0
            have hshift : (((2 ^ (j - 1) : ℕ) : ℤ) : ZMod (2 ^ j)) = shift := by simp [shift]
            rw [hshift] at hz0
            exact sub_eq_zero.mp hz0
        have hhelper : ∀ (A B : ℕ), 2 ^ j ∣ A * B → ¬ 4 ∣ B → 2 ^ (j - 1) ∣ A := by
          intro A B hAB hB4
          have hB_gcd : Nat.gcd (2 ^ j) B ∣ 2 := by
            rcases (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_left (2 ^ j) B) with ⟨r, _, hreq⟩
            rw [hreq]
            by_cases hr1 : r ≤ 1
            · exact Nat.pow_dvd_pow 2 hr1
            · exfalso
              have h4_div : 4 ∣ 2 ^ r := by
                simpa using Nat.pow_dvd_pow 2 (show 2 ≤ r by omega)
              exact hB4 (h4_div.trans (hreq ▸ Nat.gcd_dvd_right _ _))
          have hmul : 2 ^ j ∣ A * Nat.gcd (2 ^ j) B := by
            rw [← Nat.gcd_mul_left]
            exact Nat.dvd_gcd (dvd_mul_left _ _) hAB
          have hmul2 : 2 ^ (j - 1) * 2 ∣ A * 2 := by
            have hpow : 2 ^ j = 2 ^ (j - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
            rw [← hpow]; exact hmul.trans (Nat.mul_dvd_mul_left A hB_gcd)
          exact (Nat.mul_dvd_mul_iff_right two_pos).mp hmul2
        have hdvd_nat : 2 ^ j ∣ Int.natAbs ((u.val.val : ℤ) - (u₀.val.val : ℤ)) *
            Int.natAbs ((u.val.val : ℤ) + (u₀.val.val : ℤ)) := by
          rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp hdvd
        have hor : ((2 ^ (j - 1) : ℕ) : ℤ) ∣ ((u.val.val : ℤ) - (u₀.val.val : ℤ)) ∨
            ((2 ^ (j - 1) : ℕ) : ℤ) ∣ ((u.val.val : ℤ) + (u₀.val.val : ℤ)) := by
          by_cases h4a : (4 : ℤ) ∣ ((u.val.val : ℤ) - (u₀.val.val : ℤ))
          · left
            exact Int.ofNat_dvd_left.mpr (hhelper _ _ hdvd_nat
              fun h => hnot4 ⟨h4a, Int.ofNat_dvd_left.mpr h⟩)
          · right
            exact Int.ofNat_dvd_left.mpr (hhelper _ _ (by rwa [mul_comm])
              fun h => h4a (Int.ofNat_dvd_left.mpr h))
        rcases hor with hd1 | hd2
        · rcases hmod_cases _ hd1 with h0 | hs
          · simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val] at h0
            simp [T, sub_eq_zero.mp h0]
          · simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val] at hs
            have : (u : ZMod (2 ^ j)) = (u₀ : ZMod (2 ^ j)) + shift := by linear_combination hs
            simp [T, this]
        · rcases hmod_cases _ hd2 with h0 | hs
          · simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] at h0
            simp [T, eq_neg_of_add_eq_zero_left h0]
          · simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] at hs
            have : (u : ZMod (2 ^ j)) = -(u₀ : ZMod (2 ^ j)) + shift := by linear_combination hs
            simp [T, this]
      have hcard_eq : (S.image (fun u : (ZMod (2 ^ j))ˣ => (u : ZMod (2 ^ j)))).card = S.card :=
        Finset.card_image_of_injective _ Units.val_injective
      rw [← hcard_eq]
      exact (Finset.card_le_card hsub).trans (by
        have h1 : T.card ≤ ({-(u₀ : ZMod (2 ^ j)), (u₀ : ZMod (2 ^ j)) + shift,
            -(u₀ : ZMod (2 ^ j)) + shift} : Finset (ZMod (2 ^ j))).card + 1 :=
          Finset.card_insert_le _ _
        have h2 : ({-(u₀ : ZMod (2 ^ j)), (u₀ : ZMod (2 ^ j)) + shift,
            -(u₀ : ZMod (2 ^ j)) + shift} : Finset (ZMod (2 ^ j))).card ≤
            ({(u₀ : ZMod (2 ^ j)) + shift, -(u₀ : ZMod (2 ^ j)) + shift} : Finset (ZMod (2 ^ j))).card + 1 :=
          Finset.card_insert_le _ _
        have h3 : ({(u₀ : ZMod (2 ^ j)) + shift, -(u₀ : ZMod (2 ^ j)) + shift} : Finset (ZMod (2 ^ j))).card ≤ 2 :=
          Finset.card_le_two
        omega)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

/-- Stationary-phase Hensel collapse for prime-power Kloosterman sums `S(m, n; p^(a+b))` with
`1 ≤ b ≤ a`: summing over `d = u (1 + w p^a)` produces `p^b` times the indicator `n u² ≡ m (mod p^b)`. -/
lemma kloostermanSum_prime_pow_hensel {p a b : ℕ} [NeZero (p ^ a)] (hp : p.Prime) (hb : 1 ≤ b)
    (hba : b ≤ a) (m n : ℤ) :
    kloostermanSum m n (p ^ (a + b)) =
      (p ^ b : ℂ) * ∑ u ∈ (Finset.univ.filter fun u : (ZMod (p ^ a))ˣ =>
          ((n : ZMod (p ^ b)) * ((ZMod.castHom (Nat.pow_dvd_pow p hba) (ZMod (p ^ b)) u) ^ 2) =
            (m : ZMod (p ^ b)))),
        addCharMod (p ^ (a + b))
          ((m : ZMod (p ^ (a + b))) *
              (((ZMod.unitOfCoprime u.val.val
                ((ZMod.isUnit_iff_coprime _ _).mp (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)
                  |>.coprime_dvd_right (dvd_pow_self p (by omega : a ≠ 0))
                  |>.pow_right (a + b)))⁻¹ : (ZMod (p ^ (a + b)))ˣ) : ZMod (p ^ (a + b))) +
            (n : ZMod (p ^ (a + b))) * (u.val.val : ZMod (p ^ (a + b)))) := by
  have : NeZero (p ^ b) := ⟨pow_ne_zero b hp.ne_zero⟩
  have : NeZero (p ^ (a + b)) := ⟨pow_ne_zero (a + b) hp.ne_zero⟩
  have hdvd_a : p ^ a ∣ p ^ (a + b) := Nat.pow_dvd_pow p (Nat.le_add_right a b)
  have hdvd_b : p ^ b ∣ p ^ a := Nat.pow_dvd_pow p hba
  let liftU : (ZMod (p ^ a))ˣ → (ZMod (p ^ (a + b)))ˣ := fun u =>
    ZMod.unitOfCoprime u.val.val
      (((ZMod.isUnit_iff_coprime _ _).mp (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)).coprime_dvd_right
        (dvd_pow_self p (by omega : a ≠ 0)) |>.pow_right (a + b))
  have hpa_sq : ((p ^ a : ℕ) : ZMod (p ^ (a + b))) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ← pow_mul, ZMod.natCast_eq_zero_iff]
    exact Nat.pow_dvd_pow p (by omega)
  let mulShift (w : ZMod (p ^ b)) : (ZMod (p ^ (a + b)))ˣ :=
    { val := 1 + (w.val : ZMod (p ^ (a + b))) * (p ^ a : ℕ)
      inv := 1 - (w.val : ZMod (p ^ (a + b))) * (p ^ a : ℕ)
      val_inv := by
        have : (1 + (w.val : ZMod (p ^ (a + b))) * (p ^ a : ℕ)) *
            (1 - (w.val : ZMod (p ^ (a + b))) * (p ^ a : ℕ)) =
            1 - (w.val : ZMod (p ^ (a + b))) ^ 2 * ((p ^ a : ℕ) : ZMod (p ^ (a + b))) ^ 2 := by ring
        rw [this, hpa_sq, mul_zero, sub_zero]
      inv_val := by
        have : (1 - (w.val : ZMod (p ^ (a + b))) * (p ^ a : ℕ)) *
            (1 + (w.val : ZMod (p ^ (a + b))) * (p ^ a : ℕ)) =
            1 - (w.val : ZMod (p ^ (a + b))) ^ 2 * ((p ^ a : ℕ) : ZMod (p ^ (a + b))) ^ 2 := by ring
        rw [this, hpa_sq, mul_zero, sub_zero] }
  let φ : (ZMod (p ^ a))ˣ × ZMod (p ^ b) → (ZMod (p ^ (a + b)))ˣ := fun p' => liftU p'.1 * mulShift p'.2
  have hφ_inj : Function.Injective φ := by
    rintro ⟨u₁, w₁⟩ ⟨u₂, w₂⟩ heq
    have hproj := congrArg (fun x : (ZMod (p ^ (a + b)))ˣ =>
      ZMod.castHom hdvd_a (ZMod (p ^ a)) (x : ZMod (p ^ (a + b)))) heq
    have hshift0 : ∀ w : ZMod (p ^ b),
        ZMod.castHom hdvd_a (ZMod (p ^ a)) (mulShift w : ZMod (p ^ (a + b))) = 1 := fun w => by
      change ZMod.castHom hdvd_a (ZMod (p ^ a))
        (1 + (w.val : ZMod (p ^ (a + b))) * ((p ^ a : ℕ) : ZMod (p ^ (a + b)))) = 1
      rw [map_add, map_one, map_mul,
        show (ZMod.castHom hdvd_a (ZMod (p ^ a))) ((p ^ a : ℕ) : ZMod (p ^ (a + b))) =
          ((p ^ a : ℕ) : ZMod (p ^ a)) from map_natCast _ _,
        ZMod.natCast_self, mul_zero, add_zero]
    have hlift_proj : ∀ u : (ZMod (p ^ a))ˣ,
        ZMod.castHom hdvd_a (ZMod (p ^ a)) (liftU u : ZMod (p ^ (a + b))) = (u : ZMod (p ^ a)) := fun u => by
      change ZMod.castHom hdvd_a (ZMod (p ^ a)) (u.val.val : ZMod (p ^ (a + b))) = (u : ZMod (p ^ a))
      rw [map_natCast, ZMod.natCast_zmod_val]
    simp only [φ, Units.val_mul, map_mul, hlift_proj, hshift0, mul_one] at hproj
    have hu : u₁ = u₂ := Units.ext hproj
    subst hu
    have hw_val : (1 : ZMod (p ^ (a + b))) + (w₁.val : ZMod (p ^ (a + b))) * ((p ^ a : ℕ) : ZMod (p ^ (a + b))) =
        1 + (w₂.val : ZMod (p ^ (a + b))) * ((p ^ a : ℕ) : ZMod (p ^ (a + b))) :=
      congrArg Units.val (mul_left_cancel heq)
    have hdiff0 : ((((w₁.val : ℤ) - (w₂.val : ℤ)) * ((p ^ a : ℕ) : ℤ) : ℤ) : ZMod (p ^ (a + b))) = 0 := by
      simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast]
      linear_combination hw_val
    have hdvd_diff : ((p ^ (a + b) : ℕ) : ℤ) ∣ (((w₁.val : ℤ) - (w₂.val : ℤ)) * ((p ^ a : ℕ) : ℤ)) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hdiff0
    have hpow_z : ((p ^ (a + b) : ℕ) : ℤ) = ((p ^ b : ℕ) : ℤ) * ((p ^ a : ℕ) : ℤ) := by
      exact_mod_cast (show p ^ (a + b) = p ^ b * p ^ a by rw [pow_add, mul_comm])
    rw [hpow_z] at hdvd_diff
    have hdvd_b' : ((p ^ b : ℕ) : ℤ) ∣ ((w₁.val : ℤ) - (w₂.val : ℤ)) :=
      (mul_dvd_mul_iff_right (by exact_mod_cast pow_ne_zero a hp.ne_zero)).mp hdvd_diff
    have hw_zmod : (((w₁.val : ℤ) - (w₂.val : ℤ) : ℤ) : ZMod (p ^ b)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_b'
    simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val] at hw_zmod
    exact Prod.ext rfl (sub_eq_zero.mp hw_zmod)
  have hcard : Fintype.card ((ZMod (p ^ a))ˣ × ZMod (p ^ b)) = Fintype.card (ZMod (p ^ (a + b)))ˣ := by
    rw [Fintype.card_prod, ZMod.card_units_eq_totient, ZMod.card_units_eq_totient, ZMod.card,
      Nat.totient_prime_pow hp (by omega : 0 < a),
      Nat.totient_prime_pow hp (by omega : 0 < a + b)]
    have hpow : p ^ (a - 1) * p ^ b = p ^ (a + b - 1) := by rw [← pow_add]; congr 1; omega
    calc p ^ (a - 1) * (p - 1) * p ^ b = p ^ (a - 1) * p ^ b * (p - 1) := by ring
      _ = p ^ (a + b - 1) * (p - 1) := by rw [hpow]
  let eφ := Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard⟩)
  rw [kloostermanSum_eq_sum]
  rw [← Fintype.sum_equiv eφ _ _ (fun _ => rfl), Fintype.sum_prod_type]
  have hinner : ∀ u : (ZMod (p ^ a))ˣ,
      (∑ w : ZMod (p ^ b),
        addCharMod (p ^ (a + b))
          ((m : ZMod (p ^ (a + b))) * (((eφ (u, w))⁻¹ : (ZMod (p ^ (a + b)))ˣ) : ZMod (p ^ (a + b))) +
            (n : ZMod (p ^ (a + b))) * ((eφ (u, w) : (ZMod (p ^ (a + b)))ˣ) : ZMod (p ^ (a + b))))) =
      if (n : ZMod (p ^ b)) * (ZMod.castHom hdvd_b (ZMod (p ^ b)) u) ^ 2 = (m : ZMod (p ^ b)) then
        (p ^ b : ℂ) * addCharMod (p ^ (a + b))
          ((m : ZMod (p ^ (a + b))) * (((liftU u)⁻¹ : (ZMod (p ^ (a + b)))ˣ) : ZMod (p ^ (a + b))) +
            (n : ZMod (p ^ (a + b))) * (u.val.val : ZMod (p ^ (a + b))))
      else 0 := by
    intro u
    let c₀ : ZMod (p ^ (a + b)) :=
      (m : ZMod (p ^ (a + b))) * (((liftU u)⁻¹ : (ZMod (p ^ (a + b)))ˣ) : ZMod (p ^ (a + b))) +
        (n : ZMod (p ^ (a + b))) * (u.val.val : ZMod (p ^ (a + b)))
    let coeffZ : ℤ :=
      n * (u.val.val : ℤ) - m * (((liftU u)⁻¹ : (ZMod (p ^ (a + b)))ˣ).val.val : ℤ)
    have hsplit : ∀ w : ZMod (p ^ b),
        addCharMod (p ^ (a + b))
          ((m : ZMod (p ^ (a + b))) * (((eφ (u, w))⁻¹ : (ZMod (p ^ (a + b)))ˣ) : ZMod (p ^ (a + b))) +
            (n : ZMod (p ^ (a + b))) * ((eφ (u, w) : (ZMod (p ^ (a + b)))ˣ) : ZMod (p ^ (a + b)))) =
        addCharMod (p ^ (a + b)) c₀ * addCharMod (p ^ b) ((coeffZ : ZMod (p ^ b)) * w) := by
      intro w
      have harg : (m : ZMod (p ^ (a + b))) *
            (((eφ (u, w))⁻¹ : (ZMod (p ^ (a + b)))ˣ) : ZMod (p ^ (a + b))) +
            (n : ZMod (p ^ (a + b))) * ((eφ (u, w) : (ZMod (p ^ (a + b)))ˣ) : ZMod (p ^ (a + b))) =
          c₀ + ((((p ^ a : ℕ) : ℤ) * (coeffZ * (w.val : ℤ)) : ℤ) : ZMod (p ^ (a + b))) := by
        have hlift_val : (liftU u : ZMod (p ^ (a + b))) = (u.val.val : ZMod (p ^ (a + b))) :=
          ZMod.coe_unitOfCoprime _ _
        have heφ_val : ((eφ (u, w) : (ZMod (p ^ (a + b)))ˣ) : ZMod (p ^ (a + b))) =
            (u.val.val : ZMod (p ^ (a + b))) * (1 + (w.val : ZMod (p ^ (a + b))) * (p ^ a : ℕ)) := by
          change ((liftU u * mulShift w : (ZMod (p ^ (a + b)))ˣ) : ZMod (p ^ (a + b))) = _
          rw [Units.val_mul, hlift_val]
        have heφ_inv : (((eφ (u, w))⁻¹ : (ZMod (p ^ (a + b)))ˣ) : ZMod (p ^ (a + b))) =
            (((liftU u)⁻¹ : (ZMod (p ^ (a + b)))ˣ) : ZMod (p ^ (a + b))) *
              (1 - (w.val : ZMod (p ^ (a + b))) * (p ^ a : ℕ)) := by
          change (((liftU u * mulShift w)⁻¹ : (ZMod (p ^ (a + b)))ˣ) : ZMod (p ^ (a + b))) = _
          rw [mul_inv_rev, Units.val_mul, mul_comm]
          rfl
        rw [heφ_val, heφ_inv]
        simp only [c₀, coeffZ, Int.cast_mul, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
        ring
      rw [harg, addCharMod_add]
      congr 1
      rw [pow_add]
      have hcancel := addCharMod_mul_left_cancel (pow_ne_zero a hp.ne_zero)
        (pow_ne_zero b hp.ne_zero) (coeffZ * (w.val : ℤ))
      simpa [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] using hcancel
    simp_rw [hsplit, ← Finset.mul_sum, sum_addCharMod_mul]
    have hu_b : IsUnit (ZMod.castHom hdvd_b (ZMod (p ^ b)) (u : ZMod (p ^ a))) :=
      u.isUnit.map (ZMod.castHom hdvd_b (ZMod (p ^ b)))
    have hcoeff_iff : (coeffZ : ZMod (p ^ b)) = 0 ↔
        (n : ZMod (p ^ b)) * (ZMod.castHom hdvd_b (ZMod (p ^ b)) u) ^ 2 = (m : ZMod (p ^ b)) := by
      have hproj_u : (u.val.val : ZMod (p ^ b)) = ZMod.castHom hdvd_b (ZMod (p ^ b)) u := by
        rw [← map_natCast (ZMod.castHom hdvd_b (ZMod (p ^ b))), ZMod.natCast_zmod_val]
      have hproj_inv : ((((liftU u)⁻¹ : (ZMod (p ^ (a + b)))ˣ).val.val : ℕ) : ZMod (p ^ b)) *
          (ZMod.castHom hdvd_b (ZMod (p ^ b)) u) = 1 := by
        have hdvd_ab : p ^ b ∣ p ^ (a + b) := Nat.pow_dvd_pow p (by omega)
        have h1 : ((((liftU u)⁻¹ : (ZMod (p ^ (a + b)))ˣ) : ZMod (p ^ (a + b))) *
            (liftU u : ZMod (p ^ (a + b)))) = 1 := by simp
        have h2 := congrArg (ZMod.castHom hdvd_ab (ZMod (p ^ b))) h1
        rw [map_mul, map_one] at h2
        have hl : ZMod.castHom hdvd_ab (ZMod (p ^ b)) (liftU u : ZMod (p ^ (a + b))) =
            ZMod.castHom hdvd_b (ZMod (p ^ b)) u := by
          rw [show (liftU u : ZMod (p ^ (a + b))) = (u.val.val : ZMod (p ^ (a + b))) from
            ZMod.coe_unitOfCoprime _ _, map_natCast, hproj_u]
        have hr : ZMod.castHom hdvd_ab (ZMod (p ^ b))
            (((liftU u)⁻¹ : (ZMod (p ^ (a + b)))ˣ) : ZMod (p ^ (a + b))) =
            ((((liftU u)⁻¹ : (ZMod (p ^ (a + b)))ˣ).val.val : ℕ) : ZMod (p ^ b)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val
            (((liftU u)⁻¹ : (ZMod (p ^ (a + b)))ˣ) : ZMod (p ^ (a + b))), map_natCast]
        rwa [hl, hr] at h2
      have hcoeff_mul : (coeffZ : ZMod (p ^ b)) * (ZMod.castHom hdvd_b (ZMod (p ^ b)) u) =
          (n : ZMod (p ^ b)) * (ZMod.castHom hdvd_b (ZMod (p ^ b)) u) ^ 2 - (m : ZMod (p ^ b)) := by
        simp only [coeffZ, Int.cast_sub, Int.cast_mul, Int.cast_natCast, hproj_u]
        calc ((n : ZMod (p ^ b)) * ZMod.castHom hdvd_b (ZMod (p ^ b)) u -
              (m : ZMod (p ^ b)) * ((((liftU u)⁻¹ : (ZMod (p ^ (a + b)))ˣ).val.val : ℕ) : ZMod (p ^ b))) *
              ZMod.castHom hdvd_b (ZMod (p ^ b)) u
            = (n : ZMod (p ^ b)) * (ZMod.castHom hdvd_b (ZMod (p ^ b)) u) ^ 2 -
              (m : ZMod (p ^ b)) * (((((liftU u)⁻¹ : (ZMod (p ^ (a + b)))ˣ).val.val : ℕ) : ZMod (p ^ b)) *
                ZMod.castHom hdvd_b (ZMod (p ^ b)) u) := by ring
          _ = _ := by rw [hproj_inv, mul_one]
      constructor
      · intro h0; rw [h0, zero_mul] at hcoeff_mul; exact sub_eq_zero.mp hcoeff_mul.symm
      · intro heq; rw [heq, sub_self] at hcoeff_mul; exact hu_b.mul_left_eq_zero.mp hcoeff_mul
    by_cases hcond : (n : ZMod (p ^ b)) * (ZMod.castHom hdvd_b (ZMod (p ^ b)) u) ^ 2 = (m : ZMod (p ^ b))
    · have hc0 : (coeffZ : ZMod (p ^ b)) = 0 := hcoeff_iff.mpr hcond
      simp only [hc0, ↓reduceIte, hcond, Nat.cast_pow]; ring
    · have hcne : (coeffZ : ZMod (p ^ b)) ≠ 0 := fun h => hcond (hcoeff_iff.mp h)
      simp only [hcne, ↓reduceIte, hcond, mul_zero]
  simp_rw [hinner, ← Finset.sum_filter, Finset.mul_sum]
  rfl

/-- Concrete non-vacuity witness: quadratic Gauss sum mod 3 has squared norm `3` and
prime-power gcd reduction holds at `p = 3, e = 2`. -/
example :
    ‖∑ t : ZMod 3, addCharMod 3 ((1 : ZMod 3) * t ^ 2 + 0 * t)‖ ^ 2 = 3 ∧
      kloostermanSum 3 6 (3 ^ 2) = 3 * kloostermanSum (3 / 3) (6 / 3) (3 ^ (2 - 1)) :=
  ⟨norm_quadGaussSum_sq Nat.prime_three (by decide) (by decide),
    kloostermanSum_prime_pow_dvd Nat.prime_three le_rfl (by decide : (3 : ℤ) ∣ 3) (by decide : (3 : ℤ) ∣ 6)⟩

end Foundations.LibGL2
