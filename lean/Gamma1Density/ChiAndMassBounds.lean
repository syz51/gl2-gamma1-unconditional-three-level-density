/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Gamma1Density.MassBounds
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# `Gamma1Density` — Elementary `χ(p)` Nebentypus Prime-Square Family Average Bound (ALL `k ≥ 2`)

100% pure-Mathlib (`Bucket B = 0`, zero Deligne, zero external-hypothesis hypotheses) elementary `χ(p)`
character-average bounds for **ALL `k ≥ 2`** :
- `norm_sum_primParityChars_le_gcd`: exact Möbius + character-orthogonality bound
  `‖∑_{χ ∈ primParityChars q k} χ(p)‖ ≤ gcd(q, p - 1) + gcd(q, p + 1)` for all `q ≥ 1, p ≥ 2`.
- `sum_gcd_dyadic_le_mul_divisors`: `∑_{Q ≤ q < 2Q} gcd(q, m) ≤ 2 Q τ(m)`.
- `gamma1_chi_prime_sq_family_bound`: full unconditional bound on
  `‖gamma1FamilySum B W 1 (fun q _ χ _ => ∑ d < D₂, ∑ p ∈ S₂ d, α₂ p * χ (p : ZMod q))‖`
  decaying to `0` for all `σ < 8` (and in particular all `σ < 3`) and ALL `k ≥ 2`.
-/

set_option autoImplicit false

namespace Gamma1Density

open Complex Real Finset Filter Topology CongruenceSubgroup
open FormalMath.ModularForms Foundations.LibGL2
open Foundations.LibGL2Gamma1
open Foundations.LibGL2.Weight2Petersson
open scoped Real BigOperators Classical ComplexConjugate ArithmeticFunction

/-! ## 3. Elementary `χ(p)` Prime-Square Family Average Bound (ALL `k ≥ 2`) -/

private lemma norm_sum_parityChars_le {d : ℕ} [NeZero d] (k : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    ‖∑ χ ∈ parityChars d k, χ (p : ZMod d)‖ ≤
      (if d ∣ p - 1 then (d.totient : ℝ) else 0) + (if d ∣ p + 1 then (d.totient : ℝ) else 0) := by
  by_cases hd1 : d = 1
  · subst hd1
    have hcard : (parityChars 1 k).card ≤ 1 := by
      have := (Finset.card_le_univ (parityChars 1 k)).trans_eq (card_dirichletCharacter_eq_totient 1); simpa using this
    calc ‖∑ χ ∈ parityChars 1 k, χ (p : ZMod 1)‖ ≤ ∑ _χ ∈ parityChars 1 k, (1 : ℝ) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => χ.norm_le_one _)
      _ = ((parityChars 1 k).card : ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast hcard
      _ ≤ _ := by simp
  · have hd2 : 2 ≤ d := by have := NeZero.pos d; omega
    have hsum_eq : ∑ χ ∈ parityChars d k, χ (p : ZMod d) =
        (1 / 2 : ℂ) * ((∑ χ : DirichletCharacter ℂ d, χ (p : ZMod d)) +
          (-1 : ℂ) ^ k * (∑ χ : DirichletCharacter ℂ d, χ (-(p : ZMod d)))) := by
      rw [Finset.mul_sum (a := (-1 : ℂ) ^ k), ← Finset.sum_add_distrib, Finset.mul_sum, parityChars, Finset.sum_filter]
      refine Finset.sum_congr rfl fun χ _ => ?_
      have hneg : χ (-(p : ZMod d)) = χ (-1 : ZMod d) * χ (p : ZMod d) := by rw [← map_mul, neg_one_mul]
      rw [hneg]
      rcases char_neg_one_eq_one_or_neg_one χ with h | h <;> rcases Nat.even_or_odd k with he | ho
      · simp [h, he.neg_one_pow]; ring
      · rw [h, ho.neg_one_pow]
        split_ifs with hc
        · norm_num at hc
        · ring
      · rw [h, he.neg_one_pow]
        split_ifs with hc
        · norm_num at hc
        · ring
      · simp [h, ho.neg_one_pow]; ring
    rw [hsum_eq, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have h1 := DirichletCharacter.sum_characters_eq ℂ (p : ZMod d)
    have h2 := DirichletCharacter.sum_characters_eq ℂ (-(p : ZMod d))
    have hdiv1 : (p : ZMod d) = 1 ↔ d ∣ p - 1 := by
      rw [← sub_eq_zero, ← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ p), ZMod.natCast_eq_zero_iff]
    have hdiv2 : -(p : ZMod d) = 1 ↔ d ∣ p + 1 := by
      have : -(p : ZMod d) = 1 ↔ ((p + 1 : ℕ) : ZMod d) = 0 := by
        push_cast; constructor <;> intro h <;> linear_combination -h
      rw [this, ZMod.natCast_eq_zero_iff]
    have hn1 : ‖∑ χ : DirichletCharacter ℂ d, χ (p : ZMod d)‖ ≤ if d ∣ p - 1 then (d.totient : ℝ) else 0 := by
      rw [h1]; split_ifs with h ha hb
      · simp
      · exact absurd (hdiv1.mp h) ha
      · exact absurd (hdiv1.mpr hb) h
      · simp
    have hn2 : ‖(-1 : ℂ) ^ k * ∑ χ : DirichletCharacter ℂ d, χ (-(p : ZMod d))‖ ≤
        if d ∣ p + 1 then (d.totient : ℝ) else 0 := by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, h2]; split_ifs with h ha hb
      · simp
      · exact absurd (hdiv2.mp h) ha
      · exact absurd (hdiv2.mpr hb) h
      · simp
    calc (1 / 2 : ℝ) * ‖(∑ χ : DirichletCharacter ℂ d, χ (p : ZMod d)) +
          (-1 : ℂ) ^ k * ∑ χ : DirichletCharacter ℂ d, χ (-(p : ZMod d))‖
        ≤ (1 / 2 : ℝ) * ((if d ∣ p - 1 then (d.totient : ℝ) else 0) +
            (if d ∣ p + 1 then (d.totient : ℝ) else 0)) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hn1 hn2)) (by norm_num)
      _ ≤ _ := by linarith [show (0 : ℝ) ≤ (if d ∣ p - 1 then (d.totient : ℝ) else 0) +
          (if d ∣ p + 1 then (d.totient : ℝ) else 0) by split_ifs <;> positivity]

/-- **Exact Elementary Bound on Primitive Parity Character Sums:**
For EVERY `q ≥ 1`, EVERY `k : ℕ`, and EVERY `p ≥ 2` (with ZERO coprimality hypothesis!):
`‖∑_{χ ∈ primParityChars q k} χ(p)‖ ≤ gcd(q, p - 1) + gcd(q, p + 1)`. -/
theorem norm_sum_primParityChars_le_gcd {q : ℕ} (hq : 1 ≤ q) (k : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    ‖∑ χ ∈ primParityChars q k, χ (p : ZMod q)‖ ≤
      (Nat.gcd q (p - 1) : ℝ) + (Nat.gcd q (p + 1) : ℝ) := by
  have : NeZero q := ⟨by omega⟩
  by_cases hcop : Nat.Coprime p q
  · let f : ArithmeticFunction ℂ :=
      ⟨fun d => if hd : d = 0 then 0 else letI : NeZero d := ⟨hd⟩; ∑ χ ∈ primParityChars d k, χ (p : ZMod d),
        by simp⟩
    let g : ArithmeticFunction ℂ :=
      ⟨fun d => if hd : d = 0 then 0 else letI : NeZero d := ⟨hd⟩; ∑ χ ∈ parityChars d k, χ (p : ZMod d),
        by simp⟩
    have hfg : ∀ d, d ∣ q → ∑ e ∈ d.divisors, f e = g d := fun d hd => by
      have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero (by omega) hd
      let _ : NeZero d := ⟨hd0⟩
      have hcop_d : Nat.Coprime p d := hcop.coprime_dvd_right hd
      have hsum := sum_divisors_primParityChars_apply (q := d) k p hcop_d
      change ∑ e ∈ d.divisors, (if he : e = 0 then (0 : ℂ) else letI : NeZero e := ⟨he⟩; ∑ χ ∈ primParityChars e k, χ (p : ZMod e)) =
        if hd' : d = 0 then (0 : ℂ) else letI : NeZero d := ⟨hd'⟩; ∑ χ ∈ parityChars d k, χ (p : ZMod d)
      rw [dite_eq_right hd0, ← hsum]
      exact Finset.sum_congr rfl fun e he => by
        rw [dite_eq_right (ne_zero_of_dvd_ne_zero hd0 (Nat.dvd_of_mem_divisors he))]
    have hmob : f q = ∑ d ∈ q.divisors, (ArithmeticFunction.moebius (q / d) : ℂ) * g d := by
      calc f q = ∑ e ∈ q.divisors, f e * (if q / e = 1 then (1 : ℂ) else 0) := by
            rw [Finset.sum_eq_single q]
            · simp [Nat.div_self (by omega : 0 < q)]
            · intro e he hne
              have hlt : e < q := lt_of_le_of_ne (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors he)) hne
              have h2 : 2 ≤ q / e := by
                have hd := Nat.dvd_of_mem_divisors he
                have he0 : 0 < e := Nat.pos_of_dvd_of_pos hd (by omega)
                have hmul := Nat.mul_div_cancel' hd
                nlinarith
              simp [show q / e ≠ 1 by omega]
            · intro hnot; exact absurd (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩) hnot
        _ = ∑ e ∈ q.divisors, f e * ∑ a ∈ (q / e).divisors, (ArithmeticFunction.moebius a : ℂ) := by
            refine Finset.sum_congr rfl fun e he => congrArg (f e * ·) ?_
            have h := ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ)
            have hqe0 : q / e ≠ 0 := by
              have hd := Nat.dvd_of_mem_divisors he
              exact Nat.div_ne_zero_iff.mpr ⟨(Nat.pos_of_dvd_of_pos hd (by omega)).ne', Nat.le_of_dvd (by omega) hd⟩
            have hval := congrArg (fun F : ArithmeticFunction ℂ => F (q / e)) h
            simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
              ArithmeticFunction.intCoe_apply, ArithmeticFunction.zeta_apply, ArithmeticFunction.one_apply,
              Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_ite, mul_one, mul_zero] at hval
            rw [← hval, Nat.sum_divisorsAntidiagonal (f := fun a b => if b = 0 then (0 : ℂ) else (ArithmeticFunction.moebius a : ℂ))]
            refine Finset.sum_congr rfl fun a ha => ?_
            have ha_dvd := Nat.dvd_of_mem_divisors ha
            have ha0 : 0 < a := Nat.pos_of_dvd_of_pos ha_dvd (Nat.pos_of_ne_zero hqe0)
            have hne0 : q / e / a ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨ha0.ne', Nat.le_of_dvd (Nat.pos_of_ne_zero hqe0) ha_dvd⟩
            simp [hne0]
        _ = ∑ d ∈ q.divisors, (ArithmeticFunction.moebius (q / d) : ℂ) * ∑ e ∈ d.divisors, f e := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_sigma', Finset.sum_sigma']
            refine Finset.sum_bij (fun x _ => ⟨q / x.2, x.1⟩) (fun x hx => ?_) (fun x hx y hy h => ?_)
              (fun y hy => ?_) (fun x hx => ?_)
            · simp only [Finset.mem_sigma, Nat.mem_divisors] at hx ⊢
              obtain ⟨⟨heq, hq0⟩, ⟨ha, hqe0⟩⟩ := hx
              have haq : x.2 ∣ q := dvd_trans ha (Nat.div_dvd_of_dvd heq)
              have ha_pos : 0 < x.2 := Nat.pos_of_dvd_of_pos haq (by omega)
              have hq_div_dvd : q / x.2 ∣ q := Nat.div_dvd_of_dvd haq
              have he_dvd : x.1 ∣ q / x.2 := by
                obtain ⟨t, ht⟩ := ha
                refine ⟨t, ?_⟩
                have h1 : x.1 * (x.2 * t) = q := by rw [← ht, Nat.mul_div_cancel' heq]
                exact Nat.eq_of_mul_eq_mul_left ha_pos (by rw [Nat.mul_div_cancel' haq]; linarith)
              exact ⟨⟨hq_div_dvd, hq0⟩, ⟨he_dvd, Nat.div_ne_zero_iff.mpr ⟨ha_pos.ne', Nat.le_of_dvd (by omega) haq⟩⟩⟩
            · simp only [Finset.mem_sigma, Nat.mem_divisors] at hx hy
              have h2 : q / x.2 = q / y.2 := (Sigma.mk.inj h).1
              have h1 : x.1 = y.1 := eq_of_heq (Sigma.mk.inj h).2
              have hx2 : x.2 ∣ q := dvd_trans hx.2.1 (Nat.div_dvd_of_dvd hx.1.1)
              have hy2 : y.2 ∣ q := dvd_trans hy.2.1 (Nat.div_dvd_of_dvd hy.1.1)
              have h2' : x.2 = y.2 := by
                have hqx : q / (q / x.2) = x.2 := Nat.div_div_self hx2 (by omega)
                have hqy : q / (q / y.2) = y.2 := Nat.div_div_self hy2 (by omega)
                rw [← hqx, h2, hqy]
              exact Sigma.ext h1 (heq_of_eq h2')
            · simp only [Finset.mem_sigma, Nat.mem_divisors] at hy
              obtain ⟨⟨hdq, hq0⟩, ⟨hed, hd0⟩⟩ := hy
              have heq : y.2 ∣ q := dvd_trans hed hdq
              have hqd_dvd : q / y.1 ∣ q / y.2 := by
                obtain ⟨t, ht⟩ := hed
                refine ⟨t, ?_⟩
                have hd_pos : 0 < y.1 := Nat.pos_of_ne_zero hd0
                have he_pos : 0 < y.2 := Nat.pos_of_dvd_of_pos heq (by omega)
                exact Nat.eq_of_mul_eq_mul_left he_pos (by
                  rw [Nat.mul_div_cancel' heq, ← mul_assoc, mul_comm y.2 (q / y.1), mul_assoc, ← ht,
                    mul_comm (q / y.1) y.1, Nat.mul_div_cancel' hdq])
              refine ⟨⟨y.2, q / y.1⟩, Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨heq, hq0⟩,
                Nat.mem_divisors.mpr ⟨hqd_dvd, Nat.div_ne_zero_iff.mpr ⟨(Nat.pos_of_dvd_of_pos heq (by omega)).ne',
                  Nat.le_of_dvd (by omega) heq⟩⟩⟩, ?_⟩
              exact Sigma.ext (Nat.div_div_self hdq hq0) (heq_of_eq rfl)
            · simp only [Finset.mem_sigma, Nat.mem_divisors] at hx
              have haq : x.2 ∣ q := dvd_trans hx.2.1 (Nat.div_dvd_of_dvd hx.1.1)
              rw [Nat.div_div_self haq (by omega), mul_comm]
        _ = ∑ d ∈ q.divisors, (ArithmeticFunction.moebius (q / d) : ℂ) * g d :=
            Finset.sum_congr rfl fun d hd => congrArg _ (hfg d (Nat.dvd_of_mem_divisors hd))
    have hq0 : q ≠ 0 := by omega
    have hf_eq : f q = ∑ χ ∈ primParityChars q k, χ (p : ZMod q) := by simp [f, hq0]
    rw [← hf_eq, hmob]
    have hmu_le : ∀ n : ℕ, ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := fun n => by
      by_cases hs : Squarefree n
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hs]; simp
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]; simp
    calc ‖∑ d ∈ q.divisors, (ArithmeticFunction.moebius (q / d) : ℂ) * g d‖
        ≤ ∑ d ∈ q.divisors, ‖(ArithmeticFunction.moebius (q / d) : ℂ)‖ * ‖g d‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_mul _ _).le)
      _ ≤ ∑ d ∈ q.divisors, ((if d ∣ p - 1 then (d.totient : ℝ) else 0) + (if d ∣ p + 1 then (d.totient : ℝ) else 0)) :=
          Finset.sum_le_sum fun d hd => by
            have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero (by omega) (Nat.dvd_of_mem_divisors hd)
            let _ : NeZero d := ⟨hd0⟩
            have hgd : ‖g d‖ ≤ (if d ∣ p - 1 then (d.totient : ℝ) else 0) + (if d ∣ p + 1 then (d.totient : ℝ) else 0) := by
              simpa [g, hd0] using norm_sum_parityChars_le (d := d) k hp
            exact (mul_le_mul (hmu_le _) hgd (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = (∑ d ∈ q.divisors.filter (· ∣ p - 1), (d.totient : ℝ)) +
            (∑ d ∈ q.divisors.filter (· ∣ p + 1), (d.totient : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_filter]
      _ = (Nat.gcd q (p - 1) : ℝ) + (Nat.gcd q (p + 1) : ℝ) := by
          have hg1 : q.divisors.filter (· ∣ p - 1) = (Nat.gcd q (p - 1)).divisors := by
            ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
            have hne : Nat.gcd q (p - 1) ≠ 0 := Nat.gcd_ne_zero_left hq0
            tauto
          have hg2 : q.divisors.filter (· ∣ p + 1) = (Nat.gcd q (p + 1)).divisors := by
            ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
            have hne : Nat.gcd q (p + 1) ≠ 0 := Nat.gcd_ne_zero_left hq0
            tauto
          rw [hg1, hg2]; norm_cast; rw [Nat.sum_totient, Nat.sum_totient]
  · have hzero : ∑ χ ∈ primParityChars q k, χ (p : ZMod q) = 0 := Finset.sum_eq_zero fun χ _ => by
      have hnu : ¬ IsUnit (p : ZMod q) := by rwa [ZMod.isUnit_iff_coprime]
      exact χ.map_nonunit hnu
    rw [hzero, norm_zero]; positivity

/-- Elementary dyadic gcd average bound: `∑_{q ∈ Ico Q (2Q)} gcd(q, m) ≤ 2 Q τ(m)` for `m ≥ 1`. -/
lemma sum_gcd_dyadic_le_mul_divisors (Q : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ∑ q ∈ Finset.Ico Q (2 * Q), (Nat.gcd q m : ℝ) ≤ 2 * (Q : ℝ) * ((Nat.divisors m).card : ℝ) := by
  have hpt : ∀ q ∈ Finset.Ico Q (2 * Q), (Nat.gcd q m : ℝ) ≤
      ∑ d ∈ m.divisors, if d ∣ q then (d : ℝ) else 0 := fun q _ => by
    have hg_mem : Nat.gcd q m ∈ m.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right q m, by omega⟩
    have hsingle : (Nat.gcd q m : ℝ) = if Nat.gcd q m ∣ q then (Nat.gcd q m : ℝ) else 0 := by
      simp [Nat.gcd_dvd_left]
    rw [hsingle]
    exact Finset.single_le_sum (f := fun d => if d ∣ q then (d : ℝ) else 0)
      (fun d _ => by split_ifs <;> positivity) hg_mem
  calc ∑ q ∈ Finset.Ico Q (2 * Q), (Nat.gcd q m : ℝ)
      ≤ ∑ q ∈ Finset.Ico Q (2 * Q), ∑ d ∈ m.divisors, if d ∣ q then (d : ℝ) else 0 := Finset.sum_le_sum hpt
    _ = ∑ d ∈ m.divisors, ∑ q ∈ Finset.Ico Q (2 * Q), if d ∣ q then (d : ℝ) else 0 := Finset.sum_comm
    _ ≤ ∑ d ∈ m.divisors, (2 * (Q : ℝ)) := Finset.sum_le_sum fun d hd => by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (by omega)
        have hsub : (Finset.Ico Q (2 * Q)).filter (fun q => d ∣ q) ⊆ (Finset.Ico 1 (2 * Q)).filter (fun q => d ∣ q) := by
          by_cases hQ0 : Q = 0
          · subst hQ0; simp
          · intro q hq; have ⟨hqI, hqd⟩ := Finset.mem_filter.mp hq
            exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hqI).1; omega,
              (Finset.mem_Ico.mp hqI).2⟩, hqd⟩
        have hc := (show (((Finset.Ico Q (2 * Q)).filter (fun q => d ∣ q)).card : ℝ) ≤
            (((Finset.Ico 1 (2 * Q)).filter (fun q => d ∣ q)).card : ℝ) by
              exact_mod_cast Finset.card_le_card hsub).trans (card_multiples_Ico_one_le (N := 2 * Q) hd1)
        have hdR_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
        calc _ ≤ (((2 * Q : ℕ) : ℝ) / (d : ℝ)) * (d : ℝ) := mul_le_mul_of_nonneg_right hc hdR_pos.le
          _ = 2 * (Q : ℝ) := by rw [div_mul_cancel₀ _ hdR_pos.ne']; push_cast; ring
    _ = 2 * (Q : ℝ) * ((Nat.divisors m).card : ℝ) := by simp [mul_comm]

/-- **Unconditional Elementary `χ(p)` Nebentypus Prime-Square Family Average Bound (`ALL k ≥ 2`):**
Combines `gamma1_diag_mass_error_bound` (diagonal `m = n = 1` Petersson) + `norm_sum_primParityChars_le_gcd`
+ `sum_gcd_dyadic_le_mul_divisors` + `card_divisors_le_rpow_quarter` (`τ(m) ≤ 729 m^{1/4}`) to bound
the exact nebentypus prime-square character sum `∑_{d < D₂} ∑_{p ∈ S₂ d} α₂(p) χ(p)` for ALL `k ≥ 2`! -/
theorem gamma1_chi_prime_sq_family_bound {k Q : ℕ} (hk : 2 ≤ k) (hQ : 1 ≤ Q)
    {Qset : Finset ℕ} (hQsub : Qset ⊆ Finset.Ico Q (2 * Q))
    {C_W C_α₂ : ℝ} (hCW : 0 ≤ C_W) (hCα₂ : 0 ≤ C_α₂) (W α₂ : ℕ → ℂ)
    (hW_bd : ∀ q ∈ Qset, ‖W q‖ ≤ C_W / (Q : ℝ) ^ 2)
    (B : Gamma1CuspBasis k Qset)
    (D₂ : ℕ) (S₂ : ℕ → Finset ℕ)
    (hS₂ : ∀ d < D₂, S₂ d ⊆ Finset.Ico (2 ^ d) (2 * 2 ^ d))
    (hS₂_ge2 : ∀ d < D₂, ∀ p ∈ S₂ d, 2 ≤ p)
    (hα₂_bd : ∀ d < D₂, ∀ p ∈ S₂ d, ‖α₂ p‖ ≤ C_α₂ / ((2 ^ d : ℕ) : ℝ)) :
    ‖gamma1FamilySum B W 1 (fun q _ χ _ =>
      ∑ d ∈ Finset.range D₂, ∑ p ∈ S₂ d, α₂ p * χ (p : ZMod q))‖ ≤
      (6000 * C_W * C_α₂ * (D₂ : ℝ) * (((2 ^ D₂ : ℕ) : ℝ) ^ (1 / 4 : ℝ)) / (Q : ℝ)) +
      (gamma1MassErrConst k * C_W * C_α₂ * (D₂ : ℝ) *
        (((4 * Nat.clog 2 ((2 * Q) ^ 4 + 1) + 81 : ℕ) : ℝ)) * (Q : ℝ) ^ (-(3 / 2 : ℝ))) := by
  have hQset : ∀ q ∈ Qset, 1 ≤ q := fun q hq => by have := (Finset.mem_Ico.mp (hQsub hq)).1; omega
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrew : gamma1FamilySum B W 1 (fun q _ χ _ => ∑ d ∈ Finset.range D₂, ∑ p ∈ S₂ d, α₂ p * χ (p : ZMod q)) =
      ∑ d ∈ Finset.range D₂, ∑ p ∈ S₂ d, α₂ p * gamma1FamilySum B W p (fun _ _ _ _ => 1) := by
    rw [gamma1FamilySum_finset_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [gamma1FamilySum_finset_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold gamma1FamilySum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs with hq0
    · simp
    · let _ : NeZero q := ⟨hq0⟩
      rw [mul_left_comm (α₂ p)]
      refine congrArg (W q * ·) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ => ?_
      simp only [Nat.cast_one, map_one, one_mul, mul_one]
      have hpull : ∑ i : B.ι q χ, (harmonicWeightNebentypus q k χ (B.b q χ i) : ℂ) * (α₂ p * χ (p : ZMod q)) =
          (∑ i : B.ι q χ, (harmonicWeightNebentypus q k χ (B.b q χ i) : ℂ)) * (α₂ p * χ (p : ZMod q)) :=
        (Finset.sum_mul ..).symm
      rw [hpull]; ring
  rw [hrew]
  have hp_bd : ∀ d ∈ Finset.range D₂, ∀ p ∈ S₂ d,
      ‖gamma1FamilySum B W p (fun _ _ _ _ => 1)‖ ≤
        (6000 * C_W * (((2 ^ D₂ : ℕ) : ℝ) ^ (1 / 4 : ℝ)) / (Q : ℝ)) +
        (gamma1MassErrConst k * C_W * (((4 * Nat.clog 2 ((2 * Q) ^ 4 + 1) + 81 : ℕ) : ℝ)) *
          (Q : ℝ) ^ (-(3 / 2 : ℝ))) := fun d hd p hp => by
    have hd' : d < D₂ := Finset.mem_range.mp hd
    have hp2 : 2 ≤ p := hS₂_ge2 d hd' p hp
    have hp_hi : p < 2 * 2 ^ d := (Finset.mem_Ico.mp (hS₂ d hd' hp)).2
    have hp_le_pow : p + 1 ≤ 2 * 2 ^ D₂ := by
      have h2d : 2 ^ d ≤ 2 ^ (D₂ - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2d2 : 2 * 2 ^ (D₂ - 1) = 2 ^ D₂ := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      omega
    have herr := gamma1_diag_mass_error_bound hk hQ hQsub hCW p W hW_bd B
    have hmain : ‖∑ q ∈ Qset, W q * ∑ χ ∈ primParityChars q k, χ (p : ZMod q)‖ ≤
        6000 * C_W * (((2 ^ D₂ : ℕ) : ℝ) ^ (1 / 4 : ℝ)) / (Q : ℝ) := by
      have htau1 := card_divisors_le_rpow_quarter (c := p - 1) (by omega)
      have htau2 := card_divisors_le_rpow_quarter (c := p + 1) (by omega)
      have hle1 : ((p - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * (((2 ^ D₂ : ℕ) : ℝ) ^ (1 / 4 : ℝ)) := by
        rw [← Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (by omega : p - 1 ≤ 2 * 2 ^ D₂)) (by norm_num)
      have hle2 : ((p + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * (((2 ^ D₂ : ℕ) : ℝ) ^ (1 / 4 : ℝ)) := by
        rw [← Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hp_le_pow) (by norm_num)
      have h2r : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      calc ‖∑ q ∈ Qset, W q * ∑ χ ∈ primParityChars q k, χ (p : ZMod q)‖
          ≤ ∑ q ∈ Qset, ‖W q‖ * ‖∑ χ ∈ primParityChars q k, χ (p : ZMod q)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_mul _ _).le)
        _ ≤ ∑ q ∈ Qset, (C_W / (Q : ℝ) ^ 2) * ((Nat.gcd q (p - 1) : ℝ) + (Nat.gcd q (p + 1) : ℝ)) :=
            Finset.sum_le_sum fun q hq => mul_le_mul (hW_bd q hq)
              (norm_sum_primParityChars_le_gcd (hQset q hq) k hp2) (norm_nonneg _) (by positivity)
        _ = (C_W / (Q : ℝ) ^ 2) * ((∑ q ∈ Qset, (Nat.gcd q (p - 1) : ℝ)) + (∑ q ∈ Qset, (Nat.gcd q (p + 1) : ℝ))) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ (C_W / (Q : ℝ) ^ 2) *
              ((∑ q ∈ Finset.Ico Q (2 * Q), (Nat.gcd q (p - 1) : ℝ)) +
               (∑ q ∈ Finset.Ico Q (2 * Q), (Nat.gcd q (p + 1) : ℝ))) := by
            gcongr
        _ ≤ (C_W / (Q : ℝ) ^ 2) *
              (2 * (Q : ℝ) * (((Nat.divisors (p - 1)).card : ℝ) + ((Nat.divisors (p + 1)).card : ℝ))) := by
            have ha := sum_gcd_dyadic_le_mul_divisors Q (m := p - 1) (by omega)
            have hb := sum_gcd_dyadic_le_mul_divisors Q (m := p + 1) (by omega)
            have hadd : (∑ q ∈ Finset.Ico Q (2 * Q), (Nat.gcd q (p - 1) : ℝ)) +
                (∑ q ∈ Finset.Ico Q (2 * Q), (Nat.gcd q (p + 1) : ℝ)) ≤
                2 * (Q : ℝ) * (((Nat.divisors (p - 1)).card : ℝ) + ((Nat.divisors (p + 1)).card : ℝ)) := by linarith
            exact mul_le_mul_of_nonneg_left hadd (by positivity)
        _ ≤ (C_W / (Q : ℝ) ^ 2) *
              (2 * (Q : ℝ) * (729 * (2 * (((2 ^ D₂ : ℕ) : ℝ) ^ (1 / 4 : ℝ))) +
                729 * (2 * (((2 ^ D₂ : ℕ) : ℝ) ^ (1 / 4 : ℝ))))) := by
            have ht1 : ((Nat.divisors (p - 1)).card : ℝ) ≤ 729 * (2 * (((2 ^ D₂ : ℕ) : ℝ) ^ (1 / 4 : ℝ))) :=
              htau1.trans (mul_le_mul_of_nonneg_left (hle1.trans (mul_le_mul_of_nonneg_right h2r (by positivity))) (by norm_num))
            have ht2 : ((Nat.divisors (p + 1)).card : ℝ) ≤ 729 * (2 * (((2 ^ D₂ : ℕ) : ℝ) ^ (1 / 4 : ℝ))) :=
              htau2.trans (mul_le_mul_of_nonneg_left (hle2.trans (mul_le_mul_of_nonneg_right h2r (by positivity))) (by norm_num))
            gcongr
        _ = 5832 * C_W * (((2 ^ D₂ : ℕ) : ℝ) ^ (1 / 4 : ℝ)) / (Q : ℝ) := by field_simp [hQ_pos.ne']; ring
        _ ≤ 6000 * C_W * (((2 ^ D₂ : ℕ) : ℝ) ^ (1 / 4 : ℝ)) / (Q : ℝ) := by
            have : 0 ≤ C_W * (((2 ^ D₂ : ℕ) : ℝ) ^ (1 / 4 : ℝ)) / (Q : ℝ) := by positivity
            linarith [show 5832 * C_W * (((2 ^ D₂ : ℕ) : ℝ) ^ (1 / 4 : ℝ)) / (Q : ℝ) =
              5832 * (C_W * (((2 ^ D₂ : ℕ) : ℝ) ^ (1 / 4 : ℝ)) / (Q : ℝ)) by ring,
              show 6000 * C_W * (((2 ^ D₂ : ℕ) : ℝ) ^ (1 / 4 : ℝ)) / (Q : ℝ) =
              6000 * (C_W * (((2 ^ D₂ : ℕ) : ℝ) ^ (1 / 4 : ℝ)) / (Q : ℝ)) by ring]
    have htri : ‖gamma1FamilySum B W p (fun _ _ _ _ => 1)‖ ≤
        ‖∑ q ∈ Qset, W q * ∑ χ ∈ primParityChars q k, χ (p : ZMod q)‖ +
        ‖gamma1FamilySum B W p (fun _ _ _ _ => 1) - ∑ q ∈ Qset, W q * ∑ χ ∈ primParityChars q k, χ (p : ZMod q)‖ := by
      simpa using norm_add_le (∑ q ∈ Qset, W q * ∑ χ ∈ primParityChars q k, χ (p : ZMod q))
        (gamma1FamilySum B W p (fun _ _ _ _ => 1) - ∑ q ∈ Qset, W q * ∑ χ ∈ primParityChars q k, χ (p : ZMod q))
    exact htri.trans (add_le_add hmain herr)
  let Bnd : ℝ := (6000 * C_W * (((2 ^ D₂ : ℕ) : ℝ) ^ (1 / 4 : ℝ)) / (Q : ℝ)) +
      (gamma1MassErrConst k * C_W * (((4 * Nat.clog 2 ((2 * Q) ^ 4 + 1) + 81 : ℕ) : ℝ)) *
        (Q : ℝ) ^ (-(3 / 2 : ℝ)))
  have hBnd_nn : 0 ≤ Bnd := by have := gamma1MassErrConst_pos k; positivity
  have hsum_α₂ : ∀ d ∈ Finset.range D₂, ∑ p ∈ S₂ d, ‖α₂ p‖ ≤ C_α₂ := fun d hd => by
    have hd' : d < D₂ := Finset.mem_range.mp hd
    have h2d_pos : (0 : ℝ) < ((2 ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
    have hcard : ((S₂ d).card : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by
      have hc := (Finset.card_le_card (hS₂ d hd')).trans_eq (Nat.card_Ico (2 ^ d) (2 * 2 ^ d))
      exact_mod_cast (by omega : (S₂ d).card ≤ 2 ^ d)
    calc ∑ p ∈ S₂ d, ‖α₂ p‖ ≤ ∑ _p ∈ S₂ d, C_α₂ / ((2 ^ d : ℕ) : ℝ) := Finset.sum_le_sum fun p hp => hα₂_bd d hd' p hp
      _ = ((S₂ d).card : ℝ) * (C_α₂ / ((2 ^ d : ℕ) : ℝ)) := by simp
      _ ≤ ((2 ^ d : ℕ) : ℝ) * (C_α₂ / ((2 ^ d : ℕ) : ℝ)) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = C_α₂ := mul_div_cancel₀ _ h2d_pos.ne'
  calc ‖∑ d ∈ Finset.range D₂, ∑ p ∈ S₂ d, α₂ p * gamma1FamilySum B W p (fun _ _ _ _ => 1)‖
      ≤ ∑ d ∈ Finset.range D₂, ∑ p ∈ S₂ d, ‖α₂ p‖ * ‖gamma1FamilySum B W p (fun _ _ _ _ => 1)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_mul _ _).le))
    _ ≤ ∑ d ∈ Finset.range D₂, ∑ p ∈ S₂ d, ‖α₂ p‖ * Bnd :=
        Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun p hp =>
          mul_le_mul_of_nonneg_left (hp_bd d hd p hp) (norm_nonneg _)
    _ = ∑ d ∈ Finset.range D₂, (∑ p ∈ S₂ d, ‖α₂ p‖) * Bnd :=
        Finset.sum_congr rfl fun _ _ => (Finset.sum_mul ..).symm
    _ ≤ ∑ _d ∈ Finset.range D₂, (C_α₂ * Bnd) :=
        Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_right (hsum_α₂ d hd) hBnd_nn
    _ = (D₂ : ℝ) * (C_α₂ * Bnd) := by simp
    _ = _ := by dsimp only [Bnd]; ring

/-! ## 4. Concrete Non-Vacuity Witness (`q = 5, 7`, `k = 2, 3, 4`) -/

/-- Non-vacuity witness: prime primitive-character nonemptiness at `p = 5, 7` (both parities),
exact character-sum gcd bound at `q = 5, p = 7`, and uniform `M_fam` bound on `Qset = {5}` for `k = 2`. -/
example (B5 : Gamma1CuspBasis 2 {5}) :
    (primParityChars 5 2).Nonempty ∧
    (primParityChars 5 3).Nonempty ∧
    (primParityChars 7 4).Nonempty ∧
    ‖∑ χ ∈ primParityChars 5 3, χ (7 : ZMod 5)‖ ≤ (Nat.gcd 5 6 : ℝ) + (Nat.gcd 5 8 : ℝ) ∧
    gamma1FamilyAbsMass B5 (fun _ => (1 : ℂ)) ≤
      2 * 25 + gamma1MassErrConst 2 * 25 * (((4 * Nat.clog 2 ((2 * 5) ^ 4 + 1) + 81 : ℕ) : ℝ)) *
        (5 : ℝ) ^ (-(3 / 2 : ℝ)) :=
  ⟨primParityChars_prime_nonempty (by decide) (by decide) 2,
   primParityChars_prime_nonempty (by decide) (by decide) 3,
   primParityChars_prime_nonempty (by decide) (by decide) 4,
   norm_sum_primParityChars_le_gcd (q := 5) (by omega) 3 (p := 7) (by omega),
   gamma1FamilyAbsMass_le_unconditional (k := 2) (Q := 5) le_rfl (by omega)
     (Qset := {5}) (by decide) (C_W := 25) (by norm_num) (fun _ => 1)
     (fun _ _ => by simp; norm_num) B5⟩

end Gamma1Density
