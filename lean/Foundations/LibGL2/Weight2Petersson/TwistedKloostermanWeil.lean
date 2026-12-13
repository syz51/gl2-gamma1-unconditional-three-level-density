/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Foundations.LibGL2.BesselJ
import Foundations.LibGL2.KloostermanWeil
import Foundations.LibGL2.PoincareFourier
import Foundations.LibGL2.StepanovWeil.DischargeCore
import Foundations.LibGL2.Weight2Petersson.TwistedKloostermanLocal

/-!
# Unconditional Twisted Weil Kloosterman Bounds

Combines `StepanovWeil.DischargeCore` (at primes `p ∤ q`), `TwistedKloostermanLocal` (at prime
powers `p^e` with `p ∣ q`), and `DivisorAndKloostermanCRT` to establish unconditional Weil-type
bounds for generalized and character-twisted Kloosterman sums (the cusped extension
`cuspedKloostermanSum`, `cuspedKloostermanSum_weil_bound`, and `k = 2` Dirichlet/Bessel
summability theorems follow in `CuspedKloostermanWeil.lean`).

* `generalizedKloosterman_weil_bound`: full composite Weil bound for arbitrary bounded
  multiplicatively-factorizable weights mod `q`.
* `weil_kloostermanChi_bound_unconditional`: `‖S_χ(m, n; c)‖ ≤ q² m² τ(c) √c` for `q ∣ c`.
-/

set_option autoImplicit false

namespace Foundations.LibGL2.Weight2Petersson

open Complex Real Finset Matrix.SpecialLinearGroup
open Foundations.LibGL2
open scoped Real BigOperators ComplexConjugate MatrixGroups

/-! ## 1. Split Weights, Smooth Part & Master Composite Weil Bound -/

/-- Multiplicative splitting structure for a weight `w : ZMod q → ℂ`: assigns to each prime
power `p^a ‖ q` a bounded local weight `w_p : ZMod (p^a) → ℂ` so `w(x) = ∏_{p ∣ q} w_p(x mod p^a)`. -/
structure SplitModWeight (q : ℕ) (w : ZMod q → ℂ) where
  localW : (p : ℕ) → ZMod (p ^ q.factorization p) → ℂ
  norm_le : ∀ p x, ‖localW p x‖ ≤ 1
  eq_prod : ∀ x : ZMod q,
    w x = ∏ p ∈ q.primeFactors,
      localW p (ZMod.castHom (Nat.ordProj_dvd q p) (ZMod (p ^ q.factorization p)) x)

/-- Product of `localW p` over a divisor `d ∣ q` coprime to `q / d`. -/
noncomputable def restrictedWeight {q : ℕ} {w : ZMod q → ℂ} (sw : SplitModWeight q w)
    (d : ℕ) (hd : ∀ p ∈ d.primeFactors, d.factorization p = q.factorization p) : ZMod d → ℂ :=
  fun x => ∏ p ∈ d.primeFactors,
    if hp : p ∈ d.primeFactors then
      sw.localW p (ZMod.castHom (by rw [← hd p hp]; exact Nat.ordProj_dvd d p)
        (ZMod (p ^ q.factorization p)) x)
    else 1

/-- The `N`-smooth part of `m.natAbs`: `∏_{p ∈ N.primeFactors} p^{v_p(|m|)}`. -/
def smoothPart (m : ℤ) (N : ℕ) : ℕ :=
  ∏ p ∈ N.primeFactors, p ^ m.natAbs.factorization p

/-- Prime-power factorization identity `q = ∏_{p ∈ q.primeFactors} p^{v_p(q)}` for `q ≠ 0`. -/
lemma nat_eq_prod_primeFactors {q : ℕ} (hq : q ≠ 0) :
    q = ∏ p ∈ q.primeFactors, p ^ q.factorization p := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => exact absurd rfl hq
  | one => simp
  | prime_pow p e hp he =>
    rw [Nat.primeFactors_prime_pow (by omega) hp, Finset.prod_singleton, hp.factorization_pow,
      Finsupp.single_eq_same]
  | coprime a b ha hb hcop iha ihb =>
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    have hdisj : Disjoint a.primeFactors b.primeFactors := by
      refine Finset.disjoint_left.mpr fun p hpa hpb =>
        (Nat.prime_of_mem_primeFactors hpa).ne_one (Nat.eq_one_of_dvd_one
          (hcop ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb)))
    rw [Nat.Coprime.primeFactors_mul hcop, Finset.prod_union hdisj]
    have hL : ∏ p ∈ a.primeFactors, p ^ (a * b).factorization p = ∏ p ∈ a.primeFactors, p ^ a.factorization p :=
      Finset.prod_congr rfl fun p hp => by
        rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd (fun hd => (Nat.prime_of_mem_primeFactors hp).ne_one
            (Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hd))), add_zero]
    have hR : ∏ p ∈ b.primeFactors, p ^ (a * b).factorization p = ∏ p ∈ b.primeFactors, p ^ b.factorization p :=
      Finset.prod_congr rfl fun p hp => by
        rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd (fun hd => (Nat.prime_of_mem_primeFactors hp).ne_one
            (Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors hp)))), zero_add]
    rw [hL, hR, ← iha ha0, ← ihb hb0]

lemma smoothPart_dvd {m : ℤ} (hm : m ≠ 0) (N : ℕ) : smoothPart m N ∣ m.natAbs := by
  unfold smoothPart
  have h1 : ∏ p ∈ N.primeFactors, p ^ m.natAbs.factorization p =
      ∏ p ∈ N.primeFactors ∩ m.natAbs.primeFactors, p ^ m.natAbs.factorization p := by
    symm
    refine Finset.prod_subset Finset.inter_subset_left fun p hp hnot => ?_
    have hnotm : p ∉ m.natAbs.primeFactors := fun h => hnot (Finset.mem_inter.mpr ⟨hp, h⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd (fun hd => hnotm (Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hp, hd, Int.natAbs_ne_zero.mpr hm⟩)), pow_zero]
  rw [h1]
  conv_rhs => rw [nat_eq_prod_primeFactors (Int.natAbs_ne_zero.mpr hm)]
  exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.inter_subset_right

lemma smoothPart_mul_coprime (m : ℤ) {A B : ℕ} (hcop : Nat.Coprime A B) :
    smoothPart m (A * B) = smoothPart m A * smoothPart m B := by
  unfold smoothPart
  rw [Nat.Coprime.primeFactors_mul hcop, Finset.prod_union]
  refine Finset.disjoint_left.mpr fun p hpa hpb => ?_
  exact (Nat.prime_of_mem_primeFactors hpa).ne_one (Nat.eq_one_of_dvd_one
    (hcop ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb)))

lemma smoothPart_mul_unit {m u : ℤ} (hm : m ≠ 0) (hu : u ≠ 0) {A : ℕ}
    (hcop : Nat.Coprime u.natAbs A) : smoothPart (m * u) A = smoothPart m A := by
  unfold smoothPart
  refine Finset.prod_congr rfl fun p hp => ?_
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hp_not : ¬ p ∣ u.natAbs := fun hd =>
    hprime.ne_one (Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors hp)))
  rw [Int.natAbs_mul, Nat.factorization_mul (Int.natAbs_ne_zero.mpr hm) (Int.natAbs_ne_zero.mpr hu),
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hp_not, add_zero]

/-- **Master Composite Generalized Weil Kloosterman Bound (Unconditional, Pure Mathlib):**
For every `q ≥ 1`, `c ≥ 1`, `m ≠ 0`, `n : ℤ`, and any multiplicatively split bounded weight `w mod q`:
`‖generalizedKloosterman q c w m n‖ ≤ q³ · |m|² · τ(c) · √c`. -/
theorem generalizedKloosterman_weil_bound {q c : ℕ} (hq : q ≠ 0) (hc : c ≠ 0)
    {w : ZMod q → ℂ} (sw : SplitModWeight q w) {m : ℤ} (hm : m ≠ 0) (n : ℤ) :
    ‖generalizedKloosterman q c w m n‖ ≤
      (q : ℝ) ^ 3 * (m.natAbs : ℝ) ^ 2 * ((Nat.divisors c).card : ℝ) * Real.sqrt (c : ℝ) := by
  have hmain : ∀ (N : ℕ), N ≠ 0 → ∀ (q' c' : ℕ), q' * c' = N →
      ∀ (w' : ZMod q' → ℂ) (sw' : SplitModWeight q' w') (m' n' : ℤ), m' ≠ 0 →
      ‖generalizedKloosterman q' c' w' m' n'‖ ≤
        (q' : ℝ) ^ 3 * (smoothPart m' N : ℝ) ^ 2 * ((Nat.divisors c').card : ℝ) * Real.sqrt (c' : ℝ) := by
    intro N hN
    induction N using Nat.recOnPosPrimePosCoprime with
    | zero => exact absurd rfl hN
    | one =>
      intro q' c' hqc w' sw' m' n' _
      have hq1 : q' = 1 := Nat.eq_one_of_mul_eq_one_right hqc
      have hc1 : c' = 1 := Nat.eq_one_of_mul_eq_one_left hqc
      subst hq1; subst hc1
      rw [generalizedKloosterman_one_left one_ne_zero, kloostermanSum_one, mul_one, sw'.eq_prod]
      simp [smoothPart]
    | prime_pow p k hp hk =>
      intro q' c' hqc w' sw' m' n' hm'
      have hc'0 : c' ≠ 0 := fun h => by rw [h, mul_zero] at hqc; exact pow_ne_zero k hp.ne_zero hqc.symm
      obtain ⟨a, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp ⟨c', hqc.symm⟩
      obtain ⟨e, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp ⟨p ^ a, by rw [mul_comm]; exact hqc.symm⟩
      have hsp : smoothPart m' (p ^ k) = p ^ m'.natAbs.factorization p := by
        unfold smoothPart; rw [Nat.primeFactors_prime_pow (by omega) hp, Finset.prod_singleton]
      rw [hsp]
      by_cases ha0 : a = 0
      · subst ha0
        rw [generalizedKloosterman_congr (pow_zero p) rfl w' m' n',
          generalizedKloosterman_one_left hc'0, norm_mul, sw'.eq_prod]
        simp only [pow_zero, Nat.primeFactors_one, Finset.prod_empty, norm_one, one_mul,
          Nat.cast_one, one_pow]
        have hW := weil_kloosterman_bound_unconditional m' n' hc'0
        have hgcd_le : Nat.gcd m'.natAbs (Nat.gcd n'.natAbs (p ^ e)) ≤ p ^ m'.natAbs.factorization p := by
          have hd1 : Nat.gcd m'.natAbs (Nat.gcd n'.natAbs (p ^ e)) ∣ p ^ e :=
            dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
          have hd2 : Nat.gcd m'.natAbs (Nat.gcd n'.natAbs (p ^ e)) ∣ m'.natAbs := Nat.gcd_dvd_left _ _
          obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow hp).mp hd1
          rw [hr] at hd2 ⊢
          exact Nat.pow_le_pow_right hp.pos ((hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hm')).mp hd2)
        have hgcd : Real.sqrt (Nat.gcd m'.natAbs (Nat.gcd n'.natAbs (p ^ e)) : ℝ) ≤
            ((p ^ m'.natAbs.factorization p : ℕ) : ℝ) ^ 2 := by
          have h1 : (1 : ℝ) ≤ ((p ^ m'.natAbs.factorization p : ℕ) : ℝ) := by
            exact_mod_cast pow_pos hp.pos _
          calc Real.sqrt (Nat.gcd m'.natAbs (Nat.gcd n'.natAbs (p ^ e)) : ℝ)
              ≤ Real.sqrt ((p ^ m'.natAbs.factorization p : ℕ) : ℝ) :=
                Real.sqrt_le_sqrt (by exact_mod_cast hgcd_le)
            _ ≤ ((p ^ m'.natAbs.factorization p : ℕ) : ℝ) := by
                rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩
            _ ≤ ((p ^ m'.natAbs.factorization p : ℕ) : ℝ) ^ 2 := by nlinarith
        calc ‖kloostermanSum m' n' (p ^ e)‖
            ≤ ((Nat.divisors (p ^ e)).card : ℝ) *
                Real.sqrt (Nat.gcd m'.natAbs (Nat.gcd n'.natAbs (p ^ e)) : ℝ) *
                Real.sqrt ((p ^ e : ℕ) : ℝ) := hW
          _ ≤ ((Nat.divisors (p ^ e)).card : ℝ) * ((p ^ m'.natAbs.factorization p : ℕ) : ℝ) ^ 2 *
                Real.sqrt ((p ^ e : ℕ) : ℝ) := by gcongr
          _ = _ := by ring
      · have ha1 : 1 ≤ a := by omega
        have hw_le : ∀ x : ZMod (p ^ a), ‖w' x‖ ≤ 1 := fun x => by
          rw [sw'.eq_prod, Complex.norm_prod]
          induction (p ^ a).primeFactors using Finset.induction_on with
          | empty => simp
          | @insert r s hrs ih =>
            rw [Finset.prod_insert hrs]
            exact (mul_le_mul (sw'.norm_le r _) ih (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one).trans
              (le_of_eq (mul_one 1))
        have hb := generalizedKloosterman_prime_pow_bound (e := e) hp ha1 w' hw_le hm' n'
        have hdiv : (Nat.divisors (p ^ e)).card = e + 1 := by
          rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
        have hp_pow : p ^ (2 * a + 2 * m'.natAbs.factorization p + 1) ≤
            (p ^ a) ^ 3 * (p ^ m'.natAbs.factorization p) ^ 2 := by
          rw [← pow_mul, ← pow_mul, ← pow_add]
          exact Nat.pow_le_pow_right hp.pos (by omega)
        rw [hdiv]
        have hp_powR : ((p ^ (2 * a + 2 * m'.natAbs.factorization p + 1) : ℕ) : ℝ) ≤
            ((p ^ a : ℕ) : ℝ) ^ 3 * ((p ^ m'.natAbs.factorization p : ℕ) : ℝ) ^ 2 := by exact_mod_cast hp_pow
        calc ‖generalizedKloosterman (p ^ a) (p ^ e) w' m' n'‖
            ≤ ((e + 1 : ℕ) : ℝ) * ((p ^ (2 * a + 2 * m'.natAbs.factorization p + 1) : ℕ) : ℝ) *
                Real.sqrt ((p ^ e : ℕ) : ℝ) := hb
          _ ≤ ((e + 1 : ℕ) : ℝ) * (((p ^ a : ℕ) : ℝ) ^ 3 * ((p ^ m'.natAbs.factorization p : ℕ) : ℝ) ^ 2) *
                Real.sqrt ((p ^ e : ℕ) : ℝ) := by gcongr
          _ = _ := by ring
    | coprime A B hA hB hcop ihA ihB =>
      intro q' c' hqc w' sw' m' n' hm'
      have hA0 : A ≠ 0 := by omega
      have hB0 : B ≠ 0 := by omega
      let q₁ := Nat.gcd q' A; let q₂ := Nat.gcd q' B
      let c₁ := Nat.gcd c' A; let c₂ := Nat.gcd c' B
      have hq_eq : q' = q₁ * q₂ := by
        rw [← hcop.gcd_mul q']; exact (Nat.gcd_eq_left (hqc ▸ dvd_mul_right q' c')).symm
      have hc_eq : c' = c₁ * c₂ := by
        rw [← hcop.gcd_mul c']; exact (Nat.gcd_eq_left (hqc ▸ dvd_mul_left c' q')).symm
      have hq1_c1 : q₁ * c₁ = A := by
        have hq1_dvd : q₁ ∣ A := Nat.gcd_dvd_right q' A
        have hc1_dvd : c₁ ∣ A := Nat.gcd_dvd_right c' A
        have hcop_q2A : Nat.Coprime q₂ A := (hcop.coprime_dvd_right (Nat.gcd_dvd_right q' B)).symm
        have hcop_c2A : Nat.Coprime c₂ A := (hcop.coprime_dvd_right (Nat.gcd_dvd_right c' B)).symm
        have hmul_dvd : A ∣ q₁ * c₁ := by
          have hAB : A ∣ (q₁ * c₁) * (q₂ * c₂) := by
            rw [show (q₁ * c₁) * (q₂ * c₂) = (q₁ * q₂) * (c₁ * c₂) by ring, ← hq_eq, ← hc_eq, hqc]
            exact dvd_mul_right A B
          exact (hcop_q2A.mul_left hcop_c2A).symm.dvd_of_dvd_mul_right hAB
        have hdvd_A : q₁ * c₁ ∣ A := by
          have hAB : q₁ * c₁ ∣ A * B := by rw [← hqc, hq_eq, hc_eq]; exact ⟨q₂ * c₂, by ring⟩
          exact ((hcop.coprime_dvd_left hq1_dvd).mul_left (hcop.coprime_dvd_left hc1_dvd)).dvd_of_dvd_mul_right hAB
        exact Nat.dvd_antisymm hdvd_A hmul_dvd
      have hq2_c2 : q₂ * c₂ = B := by
        have hmul : (q₁ * c₁) * (q₂ * c₂) = A * B := by
          rw [show (q₁ * c₁) * (q₂ * c₂) = (q₁ * q₂) * (c₁ * c₂) by ring, ← hq_eq, ← hc_eq, hqc]
        rw [hq1_c1] at hmul; exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < A) hmul
      have hq1_ne : q₁ ≠ 0 := fun h => hA0 (by rw [← hq1_c1, h, zero_mul])
      have hq2_ne : q₂ ≠ 0 := fun h => hB0 (by rw [← hq2_c2, h, zero_mul])
      have hc1_ne : c₁ ≠ 0 := fun h => hA0 (by rw [← hq1_c1, h, mul_zero])
      have hc2_ne : c₂ ≠ 0 := fun h => hB0 (by rw [← hq2_c2, h, mul_zero])
      have hcop_qc : Nat.Coprime (q₁ * c₁) (q₂ * c₂) := by rwa [hq1_c1, hq2_c2]
      have hcop_q : Nat.Coprime q₁ q₂ :=
        (hcop_qc.coprime_dvd_left (dvd_mul_right q₁ c₁)).coprime_dvd_right (dvd_mul_right q₂ c₂)
      have hcop_c : Nat.Coprime c₁ c₂ :=
        (hcop_qc.coprime_dvd_left (dvd_mul_left c₁ q₁)).coprime_dvd_right (dvd_mul_left c₂ q₂)
      have hfac_q1 : ∀ p ∈ q₁.primeFactors, q₁.factorization p = q'.factorization p := fun p hp => by
        rw [hq_eq, Nat.factorization_mul hq1_ne hq2_ne, Finsupp.add_apply]
        have hp2 : q₂.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd =>
          (Nat.prime_of_mem_primeFactors hp).ne_one (Nat.eq_one_of_dvd_one
            (hcop_q ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hd))
        omega
      have hfac_q2 : ∀ p ∈ q₂.primeFactors, q₂.factorization p = q'.factorization p := fun p hp => by
        rw [hq_eq, Nat.factorization_mul hq1_ne hq2_ne, Finsupp.add_apply]
        have hp1 : q₁.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd =>
          (Nat.prime_of_mem_primeFactors hp).ne_one (Nat.eq_one_of_dvd_one
            (hcop_q ▸ Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors hp)))
        omega
      let w₁ : ZMod q₁ → ℂ := restrictedWeight sw' q₁ hfac_q1
      let w₂ : ZMod q₂ → ℂ := restrictedWeight sw' q₂ hfac_q2
      have hsw1 : SplitModWeight q₁ w₁ :=
        { localW := fun p x => if hp : p ∈ q₁.primeFactors then
              sw'.localW p (ZMod.castHom (by rw [hfac_q1 p hp]) (ZMod (p ^ q'.factorization p)) x)
            else 1
          norm_le := fun p x => by split_ifs; exact sw'.norm_le p _; simp
          eq_prod := fun x => by
            unfold w₁ restrictedWeight
            refine Finset.prod_congr rfl fun p hp => ?_
            simp only [hp, ↓reduceDIte]
            congr 1; rw [← RingHom.comp_apply, ZMod.castHom_comp] }
      have hsw2 : SplitModWeight q₂ w₂ :=
        { localW := fun p x => if hp : p ∈ q₂.primeFactors then
              sw'.localW p (ZMod.castHom (by rw [hfac_q2 p hp]) (ZMod (p ^ q'.factorization p)) x)
            else 1
          norm_le := fun p x => by split_ifs; exact sw'.norm_le p _; simp
          eq_prod := fun x => by
            unfold w₂ restrictedWeight
            refine Finset.prod_congr rfl fun p hp => ?_
            simp only [hp, ↓reduceDIte]
            congr 1; rw [← RingHom.comp_apply, ZMod.castHom_comp] }
      have hpf_q : q'.primeFactors = q₁.primeFactors ∪ q₂.primeFactors := by
        rw [hq_eq, Nat.Coprime.primeFactors_mul hcop_q]
      have hw_split : ∀ x : ZMod (q₁ * q₂),
          w' (ZMod.ringEquivCongr hq_eq.symm x) =
            w₁ (ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) x) *
              w₂ (ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) x) := fun x => by
        rw [sw'.eq_prod, hpf_q, Finset.prod_union (by
          refine Finset.disjoint_left.mpr fun p h1 h2 => (Nat.prime_of_mem_primeFactors h1).ne_one
            (Nat.eq_one_of_dvd_one (hcop_q ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors h1) (Nat.dvd_of_mem_primeFactors h2))))]
        have : NeZero (q₁ * q₂) := ⟨mul_ne_zero hq1_ne hq2_ne⟩
        congr 1
        · unfold w₁ restrictedWeight
          refine Finset.prod_congr rfl fun p hp => ?_
          simp only [hp, ↓reduceDIte]; congr 1
          conv_lhs => rw [← x.natCast_zmod_val]
          conv_rhs => rw [← x.natCast_zmod_val]
          simp only [map_natCast]
        · unfold w₂ restrictedWeight
          refine Finset.prod_congr rfl fun p hp => ?_
          simp only [hp, ↓reduceDIte]; congr 1
          conv_lhs => rw [← x.natCast_zmod_val]
          conv_rhs => rw [← x.natCast_zmod_val]
          simp only [map_natCast]
      have : NeZero A := ⟨hA0⟩
      have : NeZero B := ⟨hB0⟩
      have : NeZero c₁ := ⟨hc1_ne⟩
      have : NeZero c₂ := ⟨hc2_ne⟩
      have : NeZero (q₁ * c₁) := ⟨mul_ne_zero hq1_ne hc1_ne⟩
      have : NeZero (q₂ * c₂) := ⟨mul_ne_zero hq2_ne hc2_ne⟩
      have hc2A : IsUnit (c₂ : ZMod A) :=
        (ZMod.isUnit_iff_coprime c₂ A).mpr (hcop.coprime_dvd_right (Nat.gcd_dvd_right c' B)).symm
      have hc1B : IsUnit (c₁ : ZMod B) :=
        (ZMod.isUnit_iff_coprime c₁ B).mpr (hcop.coprime_dvd_left (Nat.gcd_dvd_right c' A))
      have hqv1 : IsUnit ((q₂ * c₂ : ℕ) : ZMod (q₁ * c₁)) := (ZMod.isUnit_iff_coprime _ _).mpr hcop_qc.symm
      have hqv2 : IsUnit ((q₁ * c₁ : ℕ) : ZMod (q₂ * c₂)) := (ZMod.isUnit_iff_coprime _ _).mpr hcop_qc
      let u₁ : ℤ := (hc2A.unit⁻¹.val.val : ℤ); let u₂ : ℤ := (hc1B.unit⁻¹.val.val : ℤ)
      let v₁ : ℤ := (hqv1.unit⁻¹.val.val : ℤ); let v₂ : ℤ := (hqv2.unit⁻¹.val.val : ℤ)
      have hu1_pos : 0 < hc2A.unit⁻¹.val.val := by
        have hcop_u : Nat.Coprime hc2A.unit⁻¹.val.val A := by
          rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact hc2A.unit⁻¹.isUnit
        rcases Nat.eq_zero_or_pos hc2A.unit⁻¹.val.val with h0 | hpos
        · rw [h0, Nat.coprime_zero_left] at hcop_u; omega
        · exact hpos
      have hu2_pos : 0 < hc1B.unit⁻¹.val.val := by
        have hcop_u : Nat.Coprime hc1B.unit⁻¹.val.val B := by
          rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact hc1B.unit⁻¹.isUnit
        rcases Nat.eq_zero_or_pos hc1B.unit⁻¹.val.val with h0 | hpos
        · rw [h0, Nat.coprime_zero_left] at hcop_u; omega
        · exact hpos
      have hu1_ne : u₁ ≠ 0 := Int.natCast_ne_zero.mpr hu1_pos.ne'
      have hu2_ne : u₂ ≠ 0 := Int.natCast_ne_zero.mpr hu2_pos.ne'
      have hu1_cop : Nat.Coprime u₁.natAbs A := by
        change Nat.Coprime hc2A.unit⁻¹.val.val A
        rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact hc2A.unit⁻¹.isUnit
      have hu2_cop : Nat.Coprime u₂.natAbs B := by
        change Nat.Coprime hc1B.unit⁻¹.val.val B
        rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact hc1B.unit⁻¹.isUnit
      have hu₁ : ((c₂ : ℤ) * u₁ : ZMod c₁) = 1 := by
        have hA_eq : ((c₂ : ℤ) * u₁ : ZMod A) = 1 := by
          simp only [u₁, Int.cast_natCast, ZMod.natCast_zmod_val]; exact hc2A.mul_val_inv
        have hproj := congrArg (ZMod.castHom (hq1_c1 ▸ dvd_mul_left c₁ q₁) (ZMod c₁)) hA_eq
        simpa [map_mul, map_intCast, map_natCast, map_one] using hproj
      have hu₂ : ((c₁ : ℤ) * u₂ : ZMod c₂) = 1 := by
        have hB_eq : ((c₁ : ℤ) * u₂ : ZMod B) = 1 := by
          simp only [u₂, Int.cast_natCast, ZMod.natCast_zmod_val]; exact hc1B.mul_val_inv
        have hproj := congrArg (ZMod.castHom (hq2_c2 ▸ dvd_mul_left c₂ q₂) (ZMod c₂)) hB_eq
        simpa [map_mul, map_intCast, map_natCast, map_one] using hproj
      have hv₁ : (((q₂ * c₂ : ℕ) : ℤ) * v₁ : ZMod (q₁ * c₁)) = 1 := by
        simp only [v₁, Int.cast_natCast, ZMod.natCast_zmod_val]; exact hqv1.mul_val_inv
      have hv₂ : (((q₁ * c₁ : ℕ) : ℤ) * v₂ : ZMod (q₂ * c₂)) = 1 := by
        simp only [v₂, Int.cast_natCast, ZMod.natCast_zmod_val]; exact hqv2.mul_val_inv
      have hfactor : generalizedKloosterman q' c' w' m' n' =
          generalizedKloosterman q₁ c₁ w₁ (m' * u₁) (n' * v₁) *
            generalizedKloosterman q₂ c₂ w₂ (m' * u₂) (n' * v₂) := by
        rw [generalizedKloosterman_congr hq_eq hc_eq w' m' n']
        exact generalizedKloosterman_mul_coprime hq1_ne hq2_ne hc1_ne hc2_ne hcop_qc _ w₁ w₂ hw_split
          m' n' u₁ u₂ v₁ v₂ hu₁ hu₂ hv₁ hv₂
      rw [hfactor, norm_mul]
      have hA_bd := ihA hA0 q₁ c₁ hq1_c1 w₁ hsw1 (m' * u₁) (n' * v₁) (mul_ne_zero hm' hu1_ne)
      have hB_bd := ihB hB0 q₂ c₂ hq2_c2 w₂ hsw2 (m' * u₂) (n' * v₂) (mul_ne_zero hm' hu2_ne)
      rw [smoothPart_mul_unit hm' hu1_ne hu1_cop] at hA_bd
      rw [smoothPart_mul_unit hm' hu2_ne hu2_cop] at hB_bd
      calc ‖generalizedKloosterman q₁ c₁ w₁ (m' * u₁) (n' * v₁)‖ *
            ‖generalizedKloosterman q₂ c₂ w₂ (m' * u₂) (n' * v₂)‖
          ≤ ((q₁ : ℝ) ^ 3 * (smoothPart m' A : ℝ) ^ 2 * ((Nat.divisors c₁).card : ℝ) * Real.sqrt (c₁ : ℝ)) *
            ((q₂ : ℝ) ^ 3 * (smoothPart m' B : ℝ) ^ 2 * ((Nat.divisors c₂).card : ℝ) * Real.sqrt (c₂ : ℝ)) :=
            mul_le_mul hA_bd hB_bd (norm_nonneg _)
              (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) (sq_nonneg _))
                (Nat.cast_nonneg _)) (Real.sqrt_nonneg _))
        _ = (q' : ℝ) ^ 3 * (smoothPart m' (A * B) : ℝ) ^ 2 * ((Nat.divisors c').card : ℝ) * Real.sqrt (c' : ℝ) := by
            rw [hq_eq, hc_eq, smoothPart_mul_coprime m' hcop,
              card_divisors_mul_coprime hc1_ne hc2_ne hcop_c, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
              Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), mul_pow, mul_pow]
            ring
  have hbound := hmain (q * c) (mul_ne_zero hq hc) q c rfl w sw m n hm
  have hsp_le : (smoothPart m (q * c) : ℝ) ≤ (m.natAbs : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hm) (smoothPart_dvd hm (q * c))
  exact hbound.trans (by gcongr)

/-! ## 2. Twisted & Cusped Weil Kloosterman Bounds -/

private lemma coprime_ordProj_ordCompl {q p : ℕ} (hp : p ∈ q.primeFactors) (hq : q ≠ 0) :
    Nat.Coprime (p ^ q.factorization p) (q / p ^ q.factorization p) :=
  (Nat.coprime_ordCompl (Nat.prime_of_mem_primeFactors hp) hq).pow_left (q.factorization p)

/-- Split any Dirichlet character `χ : DirichletCharacter ℂ q` into a `SplitModWeight q` via CRT. -/
noncomputable def dirichletCharacterSplitWeight {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    SplitModWeight q (fun x => conj (χ x)) := by
  let localW : (p : ℕ) → ZMod (p ^ q.factorization p) → ℂ := fun p x =>
    if hp : p ∈ q.primeFactors then
      let a := q.factorization p
      have hcop : Nat.Coprime (p ^ a) (q / p ^ a) := coprime_ordProj_ordCompl hp (NeZero.ne q)
      have hmul : p ^ a * (q / p ^ a) = q := Nat.mul_div_cancel' (Nat.ordProj_dvd q p)
      conj (χ (ZMod.ringEquivCongr hmul ((ZMod.chineseRemainder hcop).symm (x, 1))))
    else 1
  refine ⟨localW, fun p x => ?_, fun x => ?_⟩
  · dsimp only [localW]; split_ifs
    · rw [Complex.norm_conj]; exact χ.norm_le_one _
    · simp
  · have hprod_eq : ∀ s : Finset ℕ, s ⊆ q.primeFactors →
        ∀ z : ZMod q, (∀ p ∈ q.primeFactors \ s,
          ZMod.castHom (Nat.ordProj_dvd q p) (ZMod (p ^ q.factorization p)) z = 1) →
        conj (χ z) = ∏ p ∈ s, localW p (ZMod.castHom (Nat.ordProj_dvd q p) (ZMod (p ^ q.factorization p)) z) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _ z hz
        have hz1 : z = 1 := by
          have hdvd_all : ∀ p ∈ q.primeFactors, ((p ^ q.factorization p : ℕ) : ℤ) ∣ (z.val : ℤ) - 1 := fun p hp => by
            have h1 := hz p (by simpa using hp)
            have h2 : (((z.val : ℤ) - 1 : ℤ) : ZMod (p ^ q.factorization p)) = 0 := by
              simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
              have hcast : (z.val : ZMod (p ^ q.factorization p)) =
                  ZMod.castHom (Nat.ordProj_dvd q p) (ZMod (p ^ q.factorization p)) z := by
                conv_rhs => rw [← z.natCast_zmod_val, map_natCast]
              rw [hcast, h1, sub_self]
            exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h2
          let valZ : ℤ := (z.val : ℤ) - 1
          have hq_dvd : (q : ℤ) ∣ valZ := by
            rw [nat_eq_prod_primeFactors (NeZero.ne q), Nat.cast_prod]
            refine Finset.prod_dvd_of_coprime ?_ fun p hp => hdvd_all p hp
            intro p₁ hp₁ p₂ hp₂ hne
            have h1 := Nat.prime_of_mem_primeFactors hp₁
            have h2 := Nat.prime_of_mem_primeFactors hp₂
            exact Nat.isCoprime_iff_coprime.mpr
              ((h1.coprime_iff_not_dvd.mpr fun h => hne ((Nat.prime_dvd_prime_iff_eq h1 h2).mp h)).pow
                (q.factorization p₁) (q.factorization p₂))
          have hz0 : (((z.val : ℤ) - 1 : ℤ) : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hq_dvd
          simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one, ZMod.natCast_zmod_val] at hz0
          exact sub_eq_zero.mp hz0
        rw [hz1, map_one, map_one, Finset.prod_empty]
      | @insert p s hps ih =>
        intro hsub z hz
        have hpq : p ∈ q.primeFactors := hsub (Finset.mem_insert_self p s)
        have hcop : Nat.Coprime (p ^ q.factorization p) (q / p ^ q.factorization p) :=
          coprime_ordProj_ordCompl hpq (NeZero.ne q)
        have hmul : p ^ q.factorization p * (q / p ^ q.factorization p) = q :=
          Nat.mul_div_cancel' (Nat.ordProj_dvd q p)
        let z₁ : ZMod q := ZMod.ringEquivCongr hmul ((ZMod.chineseRemainder hcop).symm
          (ZMod.castHom (Nat.ordProj_dvd q p) (ZMod (p ^ q.factorization p)) z, 1))
        let z₂ : ZMod q := ZMod.ringEquivCongr hmul ((ZMod.chineseRemainder hcop).symm
          (1, ZMod.castHom (Nat.div_dvd_of_dvd (Nat.ordProj_dvd q p)) (ZMod (q / p ^ q.factorization p)) z))
        have hz_fac : z = z₁ * z₂ := by
          apply (ZMod.ringEquivCongr hmul).symm.injective
          apply (ZMod.chineseRemainder hcop).injective
          simp only [z₁, z₂, map_mul, RingEquiv.symm_apply_apply, RingEquiv.apply_symm_apply,
            Prod.mk_mul_mk, mul_one, one_mul]
          conv_lhs => rw [← z.natCast_zmod_val]
          conv_rhs => rw [← z.natCast_zmod_val]
          ext <;> simp only [map_natCast, Prod.fst_natCast, Prod.snd_natCast]
        rw [Finset.prod_insert hps]
        conv_lhs => rw [hz_fac, map_mul, map_mul]
        have h1 : conj (χ z₁) = localW p (ZMod.castHom (Nat.ordProj_dvd q p) (ZMod (p ^ q.factorization p)) z) := by
          simp only [localW, hpq, ↓reduceDIte, z₁]
        rw [h1]
        congr 1
        have hcast_r : ∀ r ∈ q.primeFactors, r ≠ p →
            ZMod.castHom (Nat.ordProj_dvd q r) (ZMod (r ^ q.factorization r)) z₂ =
              ZMod.castHom (Nat.ordProj_dvd q r) (ZMod (r ^ q.factorization r)) z := fun r hrq hrp => by
          have hr_dvd : r ^ q.factorization r ∣ q / p ^ q.factorization p := by
            have hcop_rp : Nat.Coprime (r ^ q.factorization r) (p ^ q.factorization p) :=
              ((Nat.prime_of_mem_primeFactors hrq).coprime_iff_not_dvd.mpr fun h =>
                hrp ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hrq)
                  (Nat.prime_of_mem_primeFactors hpq)).mp h)).pow _ _
            exact hcop_rp.dvd_of_dvd_mul_left (hmul.symm ▸ Nat.ordProj_dvd q r)
          have h2' : ZMod.castHom (Nat.ordProj_dvd q r) (ZMod (r ^ q.factorization r)) z₂ =
              ZMod.castHom hr_dvd (ZMod (r ^ q.factorization r))
                (ZMod.chineseRemainder hcop ((ZMod.ringEquivCongr hmul).symm z₂)).2 := by
            conv_lhs => rw [← z₂.natCast_zmod_val]
            conv_rhs => rw [← z₂.natCast_zmod_val]
            simp only [map_natCast, Prod.snd_natCast]
          rw [h2']; simp only [z₂, RingEquiv.symm_apply_apply, RingEquiv.apply_symm_apply]
          rw [← RingHom.comp_apply, ZMod.castHom_comp]
        have hz2_rest : ∀ r ∈ q.primeFactors \ s,
            ZMod.castHom (Nat.ordProj_dvd q r) (ZMod (r ^ q.factorization r)) z₂ = 1 := by
          intro r hr
          have ⟨hrq, hrs⟩ := Finset.mem_sdiff.mp hr
          by_cases hrp : r = p
          · subst hrp
            have h1' : ZMod.castHom (Nat.ordProj_dvd q r) (ZMod (r ^ q.factorization r)) z₂ =
                (ZMod.chineseRemainder hcop ((ZMod.ringEquivCongr hmul).symm z₂)).1 := by
              conv_lhs => rw [← z₂.natCast_zmod_val]
              conv_rhs => rw [← z₂.natCast_zmod_val]
              simp only [map_natCast, Prod.fst_natCast]
            rw [h1']; simp [z₂]
          · rw [hcast_r r hrq hrp]
            exact hz r (Finset.mem_sdiff.mpr ⟨hrq, fun h => by
              rcases Finset.mem_insert.mp h with rfl | h'; exact hrp rfl; exact hrs h'⟩)
        rw [ih (Finset.Subset.trans (Finset.subset_insert p s) hsub) z₂ hz2_rest]
        exact Finset.prod_congr rfl fun r hr => congrArg (localW r)
          (hcast_r r (hsub (Finset.mem_insert_of_mem hr)) (fun h => hps (h ▸ hr)))
    exact hprod_eq q.primeFactors Finset.Subset.rfl x (fun _ h => by simp at h)

/-- **Unconditional Twisted Weil Kloosterman Bound (`S_χ(m, n; c)`):**
For every `q ≥ 1`, `χ : DirichletCharacter ℂ q`, `m ≥ 1`, `n : ℤ`, and `c ≥ 1` with `q ∣ c`:
`‖kloostermanSumChi q χ m n c‖ ≤ q² · m² · τ(c) · √c`. -/
theorem weil_kloostermanChi_bound_unconditional {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {m : ℕ} (hm : 1 ≤ m) (n : ℤ) {c : ℕ} (hc : c ≠ 0) (hq : q ∣ c) :
    ‖kloostermanSumChi q χ (m : ℤ) n c‖ ≤
      (q : ℝ) ^ 2 * (m : ℝ) ^ 2 * ((Nat.divisors c).card : ℝ) * Real.sqrt (c : ℝ) := by
  have hq0 : q ≠ 0 := NeZero.ne q
  have hqc0 : q * c ≠ 0 := mul_ne_zero hq0 hc
  have : NeZero c := ⟨hc⟩
  have : NeZero (q * c) := ⟨hqc0⟩
  have hrel : generalizedKloosterman q c (fun x => conj (χ x)) (m : ℤ) ((q : ℤ) * n) =
      (q : ℂ) * kloostermanSumChi q χ (m : ℤ) n c := by
    unfold generalizedKloosterman
    rw [dite_eq_right hqc0, kloostermanSumChi_eq_sum]
    let proj : ZMod (q * c) → ZMod c := ZMod.castHom (dvd_mul_left c q) (ZMod c)
    have hfib : ∀ u : (ZMod c)ˣ,
        (Finset.univ.filter fun d : ZMod (q * c) => proj d = (u : ZMod c)).card = q := fun u => by
      let f : ZMod q → ZMod (q * c) := fun t => ((u.val.val + t.val * c : ℕ) : ZMod (q * c))
      have hflt : ∀ t : ZMod q, u.val.val + t.val * c < q * c := fun t => by
        have hu := u.val.val_lt; have ht : t.val + 1 ≤ q := t.val_lt
        calc u.val.val + t.val * c < c + t.val * c := by omega
          _ = (t.val + 1) * c := by ring
          _ ≤ q * c := Nat.mul_le_mul_right c ht
      have hbij : (Finset.univ.filter fun d : ZMod (q * c) => proj d = (u : ZMod c)) = Finset.univ.image f := by
        ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hd
          have hrem : d.val % c = u.val.val := by
            have h1 := congrArg ZMod.val hd
            have hpd : proj d = (d.val : ZMod c) := by
              dsimp only [proj]; conv_lhs => rw [← d.natCast_zmod_val, map_natCast]
            rw [hpd, ZMod.val_natCast] at h1
            exact h1
          have hdiv_lt : d.val / c < q :=
            (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hc)).mpr d.val_lt
          refine ⟨((d.val / c : ℕ) : ZMod q), ?_⟩
          have hval_q : (((d.val / c : ℕ) : ZMod q)).val = d.val / c := ZMod.val_natCast_of_lt hdiv_lt
          change ((u.val.val + (((d.val / c : ℕ) : ZMod q)).val * c : ℕ) : ZMod (q * c)) = d
          rw [hval_q, ← hrem, Nat.mod_add_div', ZMod.natCast_zmod_val]
        · rintro ⟨t, rfl⟩
          change ZMod.castHom (dvd_mul_left c q) (ZMod c) ((u.val.val + t.val * c : ℕ) : ZMod (q * c)) = (u : ZMod c)
          rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero, add_zero]
      rw [hbij, Finset.card_image_of_injective _ (fun t₁ t₂ h => by
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt (hflt t₁), ZMod.val_natCast_of_lt (hflt t₂)] at hv
        have h1 : t₁.val * c = t₂.val * c := by omega
        exact ZMod.val_injective q (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hc) h1)),
        Finset.card_univ, ZMod.card]
    have hsplit : ∑ d : ZMod (q * c),
          (if hd : IsUnit (proj d) then
            conj (χ (ZMod.castHom (dvd_mul_right q c) (ZMod q) d)) *
              addCharMod c (((m : ℤ) : ZMod c) * ((hd.unit⁻¹ : (ZMod c)ˣ) : ZMod c)) *
              addCharMod (q * c) ((((q : ℤ) * n : ℤ) : ZMod (q * c)) * d)
          else 0) =
        ∑ u : (ZMod c)ˣ, ∑ _d ∈ Finset.univ.filter (fun d : ZMod (q * c) => proj d = (u : ZMod c)),
          conj (χ ((u.val.val : ℕ) : ZMod q)) *
            addCharMod c (((m : ℤ) : ZMod c) * ((u⁻¹ : (ZMod c)ˣ) : ZMod c) + (n : ZMod c) * (u : ZMod c)) := by
      have hterm : ∀ u : (ZMod c)ˣ, ∀ d ∈ Finset.univ.filter (fun d : ZMod (q * c) => proj d = (u : ZMod c)),
          (if hd : IsUnit (proj d) then
            conj (χ (ZMod.castHom (dvd_mul_right q c) (ZMod q) d)) *
              addCharMod c (((m : ℤ) : ZMod c) * ((hd.unit⁻¹ : (ZMod c)ˣ) : ZMod c)) *
              addCharMod (q * c) ((((q : ℤ) * n : ℤ) : ZMod (q * c)) * d)
          else 0) =
          conj (χ ((u.val.val : ℕ) : ZMod q)) *
            addCharMod c (((m : ℤ) : ZMod c) * ((u⁻¹ : (ZMod c)ˣ) : ZMod c) + (n : ZMod c) * (u : ZMod c)) := by
        intro u d hd_mem
        have hpd : proj d = (u : ZMod c) := (Finset.mem_filter.mp hd_mem).2
        have hdu : IsUnit (proj d) := hpd ▸ u.isUnit
        simp only [hdu, ↓reduceDIte]
        have hu_eq : hdu.unit = u := Units.ext ((IsUnit.unit_spec hdu).trans hpd)
        have hq_eq : ZMod.castHom (dvd_mul_right q c) (ZMod q) d = ((u.val.val : ℕ) : ZMod q) := by
          have hcomp : ZMod.castHom hq (ZMod q) (proj d) = ZMod.castHom (dvd_mul_right q c) (ZMod q) d := by
            rw [← RingHom.comp_apply, ZMod.castHom_comp]
          rw [← hcomp, hpd]
          conv_lhs => rw [← ZMod.natCast_zmod_val (u : ZMod c), map_natCast]
        have hadd_n : addCharMod (q * c) ((((q : ℤ) * n : ℤ) : ZMod (q * c)) * d) =
            addCharMod c ((n : ZMod c) * (u : ZMod c)) := by
          have h1 : (((q : ℤ) * n : ℤ) : ZMod (q * c)) * d = (((q : ℤ) * (n * (d.val : ℤ)) : ℤ) : ZMod (q * c)) := by
            simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]; ring
          rw [h1, addCharMod_mul_left_cancel hq0 hc]
          congr 1
          have hd_c : (d.val : ZMod c) = (u : ZMod c) := by
            rw [← hpd]; dsimp only [proj]; conv_rhs => rw [← d.natCast_zmod_val, map_natCast]
          rw [Int.cast_mul, Int.cast_natCast, hd_c]
        rw [hu_eq, hq_eq, hadd_n, addCharMod_add]; ring
      have hsub : ∑ d : ZMod (q * c),
            (if hd : IsUnit (proj d) then
              conj (χ (ZMod.castHom (dvd_mul_right q c) (ZMod q) d)) *
                addCharMod c (((m : ℤ) : ZMod c) * ((hd.unit⁻¹ : (ZMod c)ˣ) : ZMod c)) *
                addCharMod (q * c) ((((q : ℤ) * n : ℤ) : ZMod (q * c)) * d)
            else 0) =
          ∑ d ∈ Finset.univ.filter (fun d : ZMod (q * c) => IsUnit (proj d)),
            (if hd : IsUnit (proj d) then
              conj (χ (ZMod.castHom (dvd_mul_right q c) (ZMod q) d)) *
                addCharMod c (((m : ℤ) : ZMod c) * ((hd.unit⁻¹ : (ZMod c)ˣ) : ZMod c)) *
                addCharMod (q * c) ((((q : ℤ) * n : ℤ) : ZMod (q * c)) * d)
            else 0) := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun d _ hd => ?_
        have hnot : ¬ IsUnit (proj d) := by simpa using hd
        simp only [hnot, ↓reduceDIte]
      rw [hsub, ← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod c)ˣ))
        (g := fun d => if hd : IsUnit (proj d) then hd.unit else 1) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hfilt_eq : (Finset.univ.filter fun d : ZMod (q * c) => IsUnit (proj d)).filter
            (fun d => (if hd : IsUnit (proj d) then hd.unit else 1) = u) =
          Finset.univ.filter fun d : ZMod (q * c) => proj d = (u : ZMod c) := by
        ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hd, heq⟩; simp only [hd, ↓reduceDIte] at heq; rw [← heq, IsUnit.unit_spec]
        · intro hpd; have hd : IsUnit (proj d) := hpd ▸ u.isUnit
          exact ⟨hd, by simp only [hd, ↓reduceDIte]; exact Units.ext ((IsUnit.unit_spec hd).trans hpd)⟩
      rw [hfilt_eq]
      exact Finset.sum_congr rfl fun d hd => hterm u d hd
    rw [hsplit, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_const, hfib u, nsmul_eq_mul]
  have hbd := generalizedKloosterman_weil_bound hq0 hc (dirichletCharacterSplitWeight χ)
    (m := (m : ℤ)) (Int.natCast_ne_zero.mpr (by omega)) ((q : ℤ) * n)
  rw [hrel, norm_mul, Complex.norm_natCast] at hbd
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq0)
  have hm_abs : ((m : ℤ).natAbs : ℝ) = (m : ℝ) := by simp
  rw [hm_abs] at hbd
  nlinarith

/-! ## 3. Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: twisted Weil Kloosterman bound at `q = 5, c = 15` for all characters mod `5`. -/
example (χ : DirichletCharacter ℂ 5) :
    ‖kloostermanSumChi 5 χ 1 2 15‖ ≤
      (5 : ℝ) ^ 2 * (1 : ℝ) ^ 2 * ((Nat.divisors 15).card : ℝ) * Real.sqrt 15 :=
  weil_kloostermanChi_bound_unconditional χ le_rfl 2 (by decide) (by decide)

end Foundations.LibGL2.Weight2Petersson
