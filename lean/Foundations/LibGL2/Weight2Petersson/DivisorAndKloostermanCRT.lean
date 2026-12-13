/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Foundations.LibGL2.Kloosterman
import Mathlib.Analysis.PSeries

/-!
# Divisor-Function Bounds & CRT Multiplicativity for Generalized Kloosterman Sums

Establishes the divisor-function summability and explicit `c^{1/4}` bound needed for unconditional
weight `k = 2` Hecke `s`-analytic continuation (`Re(s) > -1/4`) and Region III tail bounds,
together with the congruence-weighted generalized Kloosterman sum `generalizedKloosterman` and
its CRT multiplicativity.

* `summable_divisors_rpow`: `∑_{c ≥ 1} τ(c) c^{-σ} < ∞` for every `σ > 1`.
* `card_divisors_le_rpow_quarter`: explicit bound `τ(c) ≤ 729 c^{1/4}` for all `c ≥ 1`.
* `generalizedKloosterman`: congruence-weighted Kloosterman sum modulo `(q, c)`.
* `generalizedKloosterman_one_left`: reduction to `kloostermanSum` at `q = 1`.
* `generalizedKloosterman_mul_coprime`: CRT factorization for coprime `(q₁ c₁, q₂ c₂)`.
-/

set_option autoImplicit false

namespace Foundations.LibGL2.Weight2Petersson

open Complex Real Finset
open Foundations.LibGL2
open scoped Real BigOperators

/-! ## 1. Divisor-Function Summability (`Re(s) > -1/4`) & Explicit `c^{1/4}` Bound -/

/-- Exact Dirichlet-convolution summability `∑_{c ≥ 1} τ(c) c^{-σ} < ∞` for all `σ > 1`. -/
theorem summable_divisors_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable fun c : ℕ+ => ((Nat.divisors c.1).card : ℝ) * (c.1 : ℝ) ^ (-σ) := by
  have h1 : Summable fun a : ℕ+ => (a.1 : ℝ) ^ (-σ) :=
    ((Real.summable_nat_rpow_inv.mpr hσ).comp_injective PNat.coe_injective).congr fun a => by
      change ((a.1 : ℝ) ^ σ)⁻¹ = (a.1 : ℝ) ^ (-σ)
      exact (Real.rpow_neg (Nat.cast_nonneg _) σ).symm
  have hmul : Summable fun p : ℕ+ × ℕ+ => ((p.1.1 * p.2.1 : ℕ) : ℝ) ^ (-σ) := by
    refine (h1.mul_of_nonneg h1 (fun _ => by positivity) (fun _ => by positivity)).congr fun p => ?_
    rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  let divPair (c : ℕ+) (d : {x // x ∈ Nat.divisors c.1}) : ℕ+ × ℕ+ :=
    (⟨d.1, Nat.pos_of_mem_divisors d.2⟩,
     ⟨c.1 / d.1, Nat.div_pos (Nat.le_of_dvd c.2 (Nat.dvd_of_mem_divisors d.2))
       (Nat.pos_of_mem_divisors d.2)⟩)
  have hpair_mul : ∀ (c : ℕ+) (d : {x // x ∈ Nat.divisors c.1}),
      (divPair c d).1.1 * (divPair c d).2.1 = c.1 := fun c d =>
    Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors d.2)
  refine summable_of_sum_le (c := ∑' p : ℕ+ × ℕ+, ((p.1.1 * p.2.1 : ℕ) : ℝ) ^ (-σ))
    (fun _ => by positivity) fun s => ?_
  let T : Finset (ℕ+ × ℕ+) := s.biUnion fun c => (Nat.divisors c.1).attach.image (divPair c)
  have hdisj : (s : Set ℕ+).PairwiseDisjoint fun c : ℕ+ =>
      (Nat.divisors c.1).attach.image (divPair c) := by
    intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => hne ?_
    obtain ⟨d₁, _, rfl⟩ := Finset.mem_image.mp hp₁
    obtain ⟨d₂, _, hEq⟩ := Finset.mem_image.mp hp₂
    have h1 := hpair_mul c₁ d₁
    have h2 := hpair_mul c₂ d₂
    rw [hEq] at h2
    exact Subtype.ext (h1.symm.trans h2)
  have hsum_T : ∑ c ∈ s, ((Nat.divisors c.1).card : ℝ) * (c.1 : ℝ) ^ (-σ) =
      ∑ p ∈ T, ((p.1.1 * p.2.1 : ℕ) : ℝ) ^ (-σ) := by
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hinj : Set.InjOn (divPair c) ↑(Nat.divisors c.1).attach := fun a _ b _ hEq =>
      Subtype.ext (congrArg (fun x : ℕ+ × ℕ+ => x.1.1) hEq)
    rw [Finset.sum_image hinj]
    have hcongr : ∑ d ∈ (Nat.divisors c.1).attach,
        (((divPair c d).1.1 * (divPair c d).2.1 : ℕ) : ℝ) ^ (-σ) =
        ∑ _d ∈ (Nat.divisors c.1).attach, (c.1 : ℝ) ^ (-σ) :=
      Finset.sum_congr rfl fun d _ => by rw [hpair_mul c d]
    rw [hcongr, Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
  rw [hsum_T]
  exact hmul.sum_le_tsum T (fun _ _ => by positivity)

/-- Multiplicativity of the divisor count `τ(a * b) = τ(a) * τ(b)` for coprime `a, b ≠ 0`. -/
lemma card_divisors_mul_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    (Nat.divisors (a * b)).card = (Nat.divisors a).card * (Nat.divisors b).card := by
  have hbij : (Nat.divisors a ×ˢ Nat.divisors b).card = (Nat.divisors (a * b)).card := by
    refine Finset.card_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_
    · rintro ⟨x, y⟩ hxy
      simp only [Finset.mem_product, Nat.mem_divisors] at hxy ⊢
      exact ⟨Nat.mul_dvd_mul hxy.1.1 hxy.2.1, mul_ne_zero hxy.1.2 hxy.2.2⟩
    · rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
      simp only [Finset.mem_product, Nat.mem_divisors] at h₁ h₂
      have hx : x₁ = x₂ := Nat.dvd_antisymm
        ((hcop.coprime_dvd_left h₁.1.1 |>.coprime_dvd_right h₂.2.1).dvd_of_dvd_mul_right
          (heq ▸ dvd_mul_right x₁ y₁))
        ((hcop.coprime_dvd_left h₂.1.1 |>.coprime_dvd_right h₁.2.1).dvd_of_dvd_mul_right
          (heq.symm ▸ dvd_mul_right x₂ y₂))
      subst hx
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left
        (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero ha h₁.1.1)) heq)
    · intro d hd
      rw [Nat.mem_divisors] at hd
      refine ⟨(Nat.gcd d a, Nat.gcd d b), ?_, ?_⟩
      · simp only [Finset.mem_product, Nat.mem_divisors]
        exact ⟨⟨Nat.gcd_dvd_right d a, ha⟩, ⟨Nat.gcd_dvd_right d b, hb⟩⟩
      · rw [← hcop.gcd_mul d]; exact Nat.gcd_eq_left hd.1
  rw [← hbij, Finset.card_product]

private lemma nat_succ_le_two_pow (e : ℕ) : e + 1 ≤ 2 ^ e := by
  induction e with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega

private lemma prime_pow_divisors_le_rpow_quarter {p e : ℕ} (hp : p.Prime) :
    ((e + 1 : ℕ) : ℝ) ≤ (if p < 16 then (3 : ℝ) else 1) * ((p ^ e : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
  have hpow4 : (((p ^ e : ℕ) : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = ((p ^ e : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
  have h4 : ∀ (C : ℝ), 0 ≤ C → ((e + 1 : ℕ) : ℝ) ^ 4 ≤ C ^ 4 * ((p ^ e : ℕ) : ℝ) →
      ((e + 1 : ℕ) : ℝ) ≤ C * ((p ^ e : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
    intro C hC hle
    have hnn : 0 ≤ C * ((p ^ e : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by positivity
    have hpow : ((e + 1 : ℕ) : ℝ) ^ 4 ≤ (C * ((p ^ e : ℕ) : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by
      rw [mul_pow, hpow4]; exact hle
    exact le_of_pow_le_pow_left₀ (by norm_num) hnn hpow
  split_ifs with hlt
  · refine h4 3 (by norm_num) ?_
    have h2 : 2 ≤ p := hp.two_le
    have hnat : (e + 1) ^ 4 ≤ 3 ^ 4 * 2 ^ e := by
      have haux : ∀ n : ℕ, (n + 1) ^ 4 ≤ 81 * 2 ^ n := by
        intro n
        induction n with
        | zero => norm_num
        | succ k ih =>
          by_cases hk : k ≤ 12
          · interval_cases k <;> norm_num
          · have h2k : (k + 2) ^ 4 ≤ 2 * (k + 1) ^ 4 := by
              have hkZ : (13 : ℤ) ≤ (k : ℤ) := by omega
              have hZ : ((k : ℤ) + 2) ^ 4 ≤ 2 * ((k : ℤ) + 1) ^ 4 := by
                have hdiff : 2 * ((k : ℤ) + 1) ^ 4 - ((k : ℤ) + 2) ^ 4 =
                    (k : ℤ) ^ 2 * ((k : ℤ) ^ 2 - 12) - 24 * (k : ℤ) - 14 := by ring
                nlinarith [sq_nonneg ((k : ℤ) - 13)]
              exact_mod_cast hZ
            calc (k + 2) ^ 4 ≤ 2 * (k + 1) ^ 4 := h2k
              _ ≤ 2 * (81 * 2 ^ k) := Nat.mul_le_mul_left 2 ih
              _ = 81 * 2 ^ (k + 1) := by rw [pow_succ]; ring
      simpa using haux e
    have hmon : 3 ^ 4 * 2 ^ e ≤ 3 ^ 4 * p ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 e)
    exact_mod_cast hnat.trans hmon
  · refine h4 1 (by norm_num) ?_
    have hp16 : 16 ≤ p := by omega
    have hnat : (e + 1) ^ 4 ≤ p ^ e := by
      calc (e + 1) ^ 4 ≤ (2 ^ e) ^ 4 := Nat.pow_le_pow_left (nat_succ_le_two_pow e) 4
        _ = (2 ^ 4) ^ e := by rw [← pow_mul, mul_comm, pow_mul]
        _ = 16 ^ e := by norm_num
        _ ≤ p ^ e := Nat.pow_le_pow_left hp16 e
    simpa using (show ((e + 1 : ℕ) : ℝ) ^ 4 ≤ ((p ^ e : ℕ) : ℝ) by exact_mod_cast hnat)

/-- Explicit elementary divisor bound `τ(c) ≤ 729 c^{1/4}` for all `c ≥ 1`. -/
theorem card_divisors_le_rpow_quarter {c : ℕ} (hc : c ≠ 0) :
    ((Nat.divisors c).card : ℝ) ≤ 729 * (c : ℝ) ^ (1 / 4 : ℝ) := by
  have hprod : ∀ n : ℕ, n ≠ 0 →
      ((Nat.divisors n).card : ℝ) ≤
        ((n.primeFactors.filter (· < 16)).prod fun _ => (3 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ) := by
    intro n hn
    induction n using Nat.recOnPosPrimePosCoprime with
    | zero => exact absurd rfl hn
    | one => simp
    | prime_pow p e hp he =>
      have hdiv : (Nat.divisors (p ^ e)).card = e + 1 := by
        rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
      have hpf : (p ^ e).primeFactors = {p} := Nat.primeFactors_prime_pow (by omega) hp
      rw [hdiv, hpf]
      have hbd := prime_pow_divisors_le_rpow_quarter (e := e) hp
      by_cases hlt : p < 16
      · simp only [Finset.filter_singleton, hlt, ↓reduceIte, Finset.prod_singleton] at hbd ⊢
        exact hbd
      · simp only [Finset.filter_singleton, hlt, ↓reduceIte, Finset.prod_empty] at hbd ⊢
        exact hbd
    | coprime a b ha hb hcop iha ihb =>
      have ha0 : a ≠ 0 := by omega
      have hb0 : b ≠ 0 := by omega
      have hdiv_mul := card_divisors_mul_coprime ha0 hb0 hcop
      have hpf_mul : (a * b).primeFactors = a.primeFactors ∪ b.primeFactors :=
        Nat.Coprime.primeFactors_mul hcop
      have hpf_disj : Disjoint (a.primeFactors.filter (· < 16)) (b.primeFactors.filter (· < 16)) := by
        refine Finset.disjoint_left.mpr fun p hpa hpb => ?_
        have hpa' := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpa).1
        have hpb' := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpb).1
        have hp_prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpa).1
        exact hp_prime.ne_one (Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd hpa' hpb'))
      rw [hdiv_mul, Nat.cast_mul, hpf_mul, Finset.filter_union, Finset.prod_union hpf_disj,
        Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      calc ((Nat.divisors a).card : ℝ) * ((Nat.divisors b).card : ℝ)
          ≤ (((a.primeFactors.filter (· < 16)).prod fun _ => (3 : ℝ)) * (a : ℝ) ^ (1 / 4 : ℝ)) *
            (((b.primeFactors.filter (· < 16)).prod fun _ => (3 : ℝ)) * (b : ℝ) ^ (1 / 4 : ℝ)) :=
            mul_le_mul (iha ha0) (ihb hb0) (Nat.cast_nonneg _) (by positivity)
        _ = _ := by ring
  have hsub : c.primeFactors.filter (· < 16) ⊆ ({2, 3, 5, 7, 11, 13} : Finset ℕ) := by
    intro p hp
    have ⟨hpf, hlt⟩ := Finset.mem_filter.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hpf
    interval_cases p <;> first | exact absurd hprime (by decide) | simp
  have hcard : (c.primeFactors.filter (· < 16)).card ≤ 6 :=
    (Finset.card_le_card hsub).trans (by decide)
  have hprod_le : ((c.primeFactors.filter (· < 16)).prod fun _ => (3 : ℝ)) ≤ 729 := by
    rw [Finset.prod_const]
    calc (3 : ℝ) ^ (c.primeFactors.filter (· < 16)).card ≤ (3 : ℝ) ^ 6 :=
          pow_le_pow_right₀ (by norm_num) hcard
      _ = 729 := by norm_num
  exact (hprod c hc).trans (mul_le_mul_of_nonneg_right hprod_le (by positivity))

/-! ## 2. Generalized Congruence-Weighted Kloosterman Sum & CRT Factorization -/

/-- Generalized congruence-weighted Kloosterman sum modulo `(q, c)`:
`∑_{d ∈ ZMod (q * c), IsUnit (d mod c)} w(d mod q) · e(m d⁻¹ / c) · e(n d / (q c))`. -/
noncomputable def generalizedKloosterman (q c : ℕ) (w : ZMod q → ℂ) (m n : ℤ) : ℂ :=
  if h : q * c = 0 then 0 else
    letI : NeZero c := ⟨fun hc => h (by simp [hc])⟩
    letI : NeZero (q * c) := ⟨h⟩
    ∑ d : ZMod (q * c),
      if hd : IsUnit (ZMod.castHom (dvd_mul_left c q) (ZMod c) d) then
        w (ZMod.castHom (dvd_mul_right q c) (ZMod q) d) *
          addCharMod c ((m : ZMod c) * ((hd.unit⁻¹ : (ZMod c)ˣ) : ZMod c)) *
          addCharMod (q * c) ((n : ZMod (q * c)) * d)
      else 0

private lemma zmod_ringEquivCongr_rfl {a : ℕ} (x : ZMod a) :
    ZMod.ringEquivCongr rfl x = x := by
  cases a <;> rfl

lemma zmod_val_ringEquivCongr {a b : ℕ} (h : a = b) (x : ZMod a) :
    (ZMod.ringEquivCongr h x).val = x.val := by
  subst h; rw [zmod_ringEquivCongr_rfl]

/-- Congruence transport of `generalizedKloosterman` along modulus equalities `q = q'` and `c = c'`. -/
lemma generalizedKloosterman_congr {q q' c c' : ℕ} (hq : q = q') (hc : c = c')
    (w : ZMod q → ℂ) (m n : ℤ) :
    generalizedKloosterman q c w m n =
      generalizedKloosterman q' c' (fun x => w (ZMod.ringEquivCongr hq.symm x)) m n := by
  subst hq; subst hc
  have hid : (fun x : ZMod q => w (ZMod.ringEquivCongr rfl x)) = w :=
    funext fun x => congrArg w (zmod_ringEquivCongr_rfl x)
  rw [hid]

/-- For `q = 1` and `c ≥ 1`, `generalizedKloosterman 1 c w m n = w 0 * kloostermanSum m n c`. -/
lemma generalizedKloosterman_one_left {c : ℕ} (hc : c ≠ 0) (w : ZMod 1 → ℂ) (m n : ℤ) :
    generalizedKloosterman 1 c w m n = w 0 * kloostermanSum m n c := by
  have h1c : 1 * c ≠ 0 := by simpa using hc
  have : NeZero c := ⟨hc⟩
  have : NeZero (1 * c) := ⟨h1c⟩
  unfold generalizedKloosterman
  rw [dite_eq_right h1c, kloostermanSum_eq_sum, Finset.mul_sum]
  let e : ZMod (1 * c) ≃+* ZMod c := ZMod.ringEquivCongr (one_mul c)
  have hcast : ∀ d : ZMod (1 * c), ZMod.castHom (dvd_mul_left c 1) (ZMod c) d = e d := fun d => by
    conv_lhs => rw [← ZMod.natCast_zmod_val d]
    conv_rhs => rw [← ZMod.natCast_zmod_val d]
    simp only [map_natCast]
  have hsub : ∑ d : ZMod (1 * c),
        (if hd : IsUnit (ZMod.castHom (dvd_mul_left c 1) (ZMod c) d) then
          w (ZMod.castHom (dvd_mul_right 1 c) (ZMod 1) d) *
            addCharMod c ((m : ZMod c) * ((hd.unit⁻¹ : (ZMod c)ˣ) : ZMod c)) *
            addCharMod (1 * c) ((n : ZMod (1 * c)) * d)
        else 0) =
      ∑ d ∈ Finset.univ.filter (fun d : ZMod (1 * c) =>
        IsUnit (ZMod.castHom (dvd_mul_left c 1) (ZMod c) d)),
        (if hd : IsUnit (ZMod.castHom (dvd_mul_left c 1) (ZMod c) d) then
          w (ZMod.castHom (dvd_mul_right 1 c) (ZMod 1) d) *
            addCharMod c ((m : ZMod c) * ((hd.unit⁻¹ : (ZMod c)ˣ) : ZMod c)) *
            addCharMod (1 * c) ((n : ZMod (1 * c)) * d)
        else 0) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun d _ hd => ?_
    have hnot : ¬ IsUnit (ZMod.castHom (dvd_mul_left c 1) (ZMod c) d) := fun h =>
      hd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp only [hnot, ↓reduceDIte]
  rw [hsub]
  refine (Finset.sum_nbij' (fun u : (ZMod c)ˣ => e.symm (u : ZMod c))
    (fun d => if hd : IsUnit (ZMod.castHom (dvd_mul_left c 1) (ZMod c) d) then hd.unit else 1)
    (fun u _ => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcast, e.apply_symm_apply]
      exact u.isUnit)
    (fun _ _ => Finset.mem_univ _)
    (fun u _ => by
      have hu : IsUnit (ZMod.castHom (dvd_mul_left c 1) (ZMod c) (e.symm (u : ZMod c))) := by
        rw [hcast, e.apply_symm_apply]; exact u.isUnit
      simp only [hu, ↓reduceDIte]; apply Units.ext
      simp [hcast])
    (fun d hd => by
      have hu : IsUnit (ZMod.castHom (dvd_mul_left c 1) (ZMod c) d) := (Finset.mem_filter.mp hd).2
      simp only [hu, ↓reduceDIte]; apply e.injective
      rw [e.apply_symm_apply, ← hcast]; exact IsUnit.unit_spec hu)
    (fun u _ => ?_)).symm
  have hu : IsUnit (ZMod.castHom (dvd_mul_left c 1) (ZMod c) (e.symm (u : ZMod c))) := by
    rw [hcast, e.apply_symm_apply]; exact u.isUnit
  have hu_eq : hu.unit = u := Units.ext (by simp [hcast])
  have hw0 : ZMod.castHom (dvd_mul_right 1 c) (ZMod 1) (e.symm (u : ZMod c)) = 0 := Subsingleton.elim _ _
  have hadd_eq : addCharMod (1 * c) ((n : ZMod (1 * c)) * e.symm (u : ZMod c)) =
      addCharMod c ((n : ZMod c) * (u : ZMod c)) := by
    have hval : ((e.symm (u : ZMod c)).val : ℕ) = (u : ZMod c).val := by
      calc (e.symm (u : ZMod c)).val = (e (e.symm (u : ZMod c))).val :=
            (zmod_val_ringEquivCongr (one_mul c) _).symm
        _ = (u : ZMod c).val := by rw [e.apply_symm_apply]
    have h1 : (n : ZMod (1 * c)) * e.symm (u : ZMod c) =
        ((n * ((u : ZMod c).val : ℤ) : ℤ) : ZMod (1 * c)) := by
      rw [Int.cast_mul, Int.cast_natCast, ← hval, ZMod.natCast_zmod_val]
    have h2 : (n : ZMod c) * (u : ZMod c) = ((n * ((u : ZMod c).val : ℤ) : ℤ) : ZMod c) := by
      rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [h1, h2, addCharMod_intCast h1c, addCharMod_intCast hc]; simp
  simp only [hu, ↓reduceDIte, hw0, hu_eq, hadd_eq, addCharMod_add]; ring

private lemma addCharMod_crt_split' {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b)
    (u₁ u₂ : ℤ) (hu₁ : ((b : ℤ) * u₁ : ZMod a) = 1) (hu₂ : ((a : ℤ) * u₂ : ZMod b) = 1)
    (x : ZMod (a * b)) :
    addCharMod (a * b) x =
      addCharMod a ((u₁ : ZMod a) * (ZMod.chineseRemainder hcop x).1) *
        addCharMod b ((u₂ : ZMod b) * (ZMod.chineseRemainder hcop x).2) := by
  have : NeZero a := ⟨ha⟩
  have : NeZero b := ⟨hb⟩
  have : NeZero (a * b) := ⟨mul_ne_zero ha hb⟩
  have hBez : ((a * b : ℕ) : ℤ) ∣ ((b : ℤ) * u₁ + (a : ℤ) * u₂ - 1) := by
    have h1 : (a : ℤ) ∣ ((b : ℤ) * u₁ + (a : ℤ) * u₂ - 1) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one,
        ZMod.natCast_self, zero_mul, add_zero]
      have h1' : ((b : ℤ) : ZMod a) * (u₁ : ZMod a) = 1 := by simpa using hu₁
      rw [Int.cast_natCast] at h1'; rw [h1', sub_self]
    have h2 : (b : ℤ) ∣ ((b : ℤ) * u₁ + (a : ℤ) * u₂ - 1) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one,
        ZMod.natCast_self, zero_mul, zero_add]
      have h2' : ((a : ℤ) : ZMod b) * (u₂ : ZMod b) = 1 := by simpa using hu₂
      rw [Int.cast_natCast] at h2'; rw [h2', sub_self]
    rw [Int.ofNat_dvd_left] at h1 h2 ⊢
    exact hcop.mul_dvd_of_dvd_of_dvd h1 h2
  have hx1 : (ZMod.chineseRemainder hcop x).1 = (x.val : ZMod a) := by
    simpa [ZMod.natCast_zmod_val] using congrArg Prod.fst (map_natCast (ZMod.chineseRemainder hcop) x.val)
  have hx2 : (ZMod.chineseRemainder hcop x).2 = (x.val : ZMod b) := by
    simpa [ZMod.natCast_zmod_val] using congrArg Prod.snd (map_natCast (ZMod.chineseRemainder hcop) x.val)
  rw [hx1, hx2]
  have hL : addCharMod a ((u₁ : ZMod a) * (x.val : ZMod a)) =
      Complex.exp (2 * π * Complex.I * ((u₁ : ℂ) * (x.val : ℂ)) / (a : ℂ)) := by
    rw [show (u₁ : ZMod a) * (x.val : ZMod a) = ((u₁ * (x.val : ℤ) : ℤ) : ZMod a) by push_cast; rfl,
      addCharMod_intCast ha]; push_cast; rfl
  have hR : addCharMod b ((u₂ : ZMod b) * (x.val : ZMod b)) =
      Complex.exp (2 * π * Complex.I * ((u₂ : ℂ) * (x.val : ℂ)) / (b : ℂ)) := by
    rw [show (u₂ : ZMod b) * (x.val : ZMod b) = ((u₂ * (x.val : ℤ) : ℤ) : ZMod b) by push_cast; rfl,
      addCharMod_intCast hb]; push_cast; rfl
  rw [hL, hR, ← Complex.exp_add, addCharMod_eq_exp (mul_ne_zero ha hb)]
  obtain ⟨k, hk⟩ := hBez
  have hkC : (b : ℂ) * (u₁ : ℂ) + (a : ℂ) * (u₂ : ℂ) = 1 + (a : ℂ) * (b : ℂ) * (k : ℂ) := by
    have h : (b : ℂ) * (u₁ : ℂ) + (a : ℂ) * (u₂ : ℂ) - 1 = (a : ℂ) * (b : ℂ) * (k : ℂ) := by exact_mod_cast hk
    linear_combination h
  have haC : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha
  have hbC : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hexp : 2 * π * Complex.I * ((u₁ : ℂ) * (x.val : ℂ)) / (a : ℂ) +
      2 * π * Complex.I * ((u₂ : ℂ) * (x.val : ℂ)) / (b : ℂ) =
      2 * π * Complex.I * (x.val : ℂ) / ((a * b : ℕ) : ℂ) +
        ((k * (x.val : ℤ) : ℤ) : ℂ) * (2 * π * Complex.I) := by
    calc _ = 2 * π * Complex.I * (x.val : ℂ) * ((b : ℂ) * (u₁ : ℂ) + (a : ℂ) * (u₂ : ℂ)) /
            ((a : ℂ) * (b : ℂ)) := by field_simp [haC, hbC]
      _ = 2 * π * Complex.I * (x.val : ℂ) * (1 + (a : ℂ) * (b : ℂ) * (k : ℂ)) /
            ((a : ℂ) * (b : ℂ)) := by rw [hkC]
      _ = _ := by push_cast; field_simp [haC, hbC]
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **CRT Multiplicativity of `generalizedKloosterman`:**
If `gcd(q₁ c₁, q₂ c₂) = 1` and `w(x) = w₁(x mod q₁) * w₂(x mod q₂)`, then
`generalizedKloosterman (q₁ * q₂) (c₁ * c₂) w m n` factors into the product of the `(q₁, c₁)` and
`(q₂, c₂)` generalized Kloosterman sums with unit-twisted arguments. -/
theorem generalizedKloosterman_mul_coprime {q₁ q₂ c₁ c₂ : ℕ}
    (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hcop : Nat.Coprime (q₁ * c₁) (q₂ * c₂))
    (w : ZMod (q₁ * q₂) → ℂ) (w₁ : ZMod q₁ → ℂ) (w₂ : ZMod q₂ → ℂ)
    (hw : ∀ x : ZMod (q₁ * q₂),
      w x = w₁ (ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) x) *
            w₂ (ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) x))
    (m n u₁ u₂ v₁ v₂ : ℤ)
    (hu₁ : ((c₂ : ℤ) * u₁ : ZMod c₁) = 1) (hu₂ : ((c₁ : ℤ) * u₂ : ZMod c₂) = 1)
    (hv₁ : (((q₂ * c₂ : ℕ) : ℤ) * v₁ : ZMod (q₁ * c₁)) = 1)
    (hv₂ : (((q₁ * c₁ : ℕ) : ℤ) * v₂ : ZMod (q₂ * c₂)) = 1) :
    generalizedKloosterman (q₁ * q₂) (c₁ * c₂) w m n =
      generalizedKloosterman q₁ c₁ w₁ (m * u₁) (n * v₁) *
        generalizedKloosterman q₂ c₂ w₂ (m * u₂) (n * v₂) := by
  have h1 : q₁ * c₁ ≠ 0 := mul_ne_zero hq₁ hc₁
  have h2 : q₂ * c₂ ≠ 0 := mul_ne_zero hq₂ hc₂
  have h12 : (q₁ * q₂) * (c₁ * c₂) ≠ 0 := mul_ne_zero (mul_ne_zero hq₁ hq₂) (mul_ne_zero hc₁ hc₂)
  have hcop_c : Nat.Coprime c₁ c₂ :=
    (hcop.coprime_dvd_left (dvd_mul_left c₁ q₁)).coprime_dvd_right (dvd_mul_left c₂ q₂)
  have : NeZero c₁ := ⟨hc₁⟩
  have : NeZero c₂ := ⟨hc₂⟩
  have : NeZero (c₁ * c₂) := ⟨mul_ne_zero hc₁ hc₂⟩
  have : NeZero (q₁ * c₁) := ⟨h1⟩
  have : NeZero (q₂ * c₂) := ⟨h2⟩
  have : NeZero ((q₁ * q₂) * (c₁ * c₂)) := ⟨h12⟩
  have : NeZero ((q₁ * c₁) * (q₂ * c₂)) := ⟨mul_ne_zero h1 h2⟩
  unfold generalizedKloosterman
  rw [dite_eq_right h12, dite_eq_right h1, dite_eq_right h2, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  have hmul_eq : (q₁ * q₂) * (c₁ * c₂) = (q₁ * c₁) * (q₂ * c₂) := by ring
  let eCong : ZMod ((q₁ * q₂) * (c₁ * c₂)) ≃+* ZMod ((q₁ * c₁) * (q₂ * c₂)) := ZMod.ringEquivCongr hmul_eq
  let eQC : ZMod ((q₁ * q₂) * (c₁ * c₂)) ≃+* ZMod (q₁ * c₁) × ZMod (q₂ * c₂) :=
    eCong.trans (ZMod.chineseRemainder hcop)
  let eC : ZMod (c₁ * c₂) ≃+* ZMod c₁ × ZMod c₂ := ZMod.chineseRemainder hcop_c
  refine Fintype.sum_equiv eQC.toEquiv _ _ fun d => ?_
  simp only [RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv]
  have heQC1 : (eQC d).1 = (d.val : ZMod (q₁ * c₁)) := by
    conv_lhs => rw [← d.natCast_zmod_val]
    simp only [eQC, eCong, map_natCast, Prod.fst_natCast]
  have heQC2 : (eQC d).2 = (d.val : ZMod (q₂ * c₂)) := by
    conv_lhs => rw [← d.natCast_zmod_val]
    simp only [eQC, eCong, map_natCast, Prod.snd_natCast]
  have hcast_c1 : ZMod.castHom (dvd_mul_left c₁ q₁) (ZMod c₁) (eQC d).1 =
      (eC (ZMod.castHom (dvd_mul_left (c₁ * c₂) (q₁ * q₂)) (ZMod (c₁ * c₂)) d)).1 := by
    rw [heQC1, map_natCast]
    conv_rhs => rw [← d.natCast_zmod_val]
    simp only [eC, map_natCast, Prod.fst_natCast]
  have hcast_c2 : ZMod.castHom (dvd_mul_left c₂ q₂) (ZMod c₂) (eQC d).2 =
      (eC (ZMod.castHom (dvd_mul_left (c₁ * c₂) (q₁ * q₂)) (ZMod (c₁ * c₂)) d)).2 := by
    rw [heQC2, map_natCast]
    conv_rhs => rw [← d.natCast_zmod_val]
    simp only [eC, map_natCast, Prod.snd_natCast]
  have hunit_iff : IsUnit (ZMod.castHom (dvd_mul_left (c₁ * c₂) (q₁ * q₂)) (ZMod (c₁ * c₂)) d) ↔
      IsUnit (ZMod.castHom (dvd_mul_left c₁ q₁) (ZMod c₁) (eQC d).1) ∧
        IsUnit (ZMod.castHom (dvd_mul_left c₂ q₂) (ZMod c₂) (eQC d).2) := by
    rw [hcast_c1, hcast_c2, ← isUnit_map_iff eC, Prod.isUnit_iff]
  by_cases hd : IsUnit (ZMod.castHom (dvd_mul_left (c₁ * c₂) (q₁ * q₂)) (ZMod (c₁ * c₂)) d)
  · have ⟨hd1, hd2⟩ := hunit_iff.mp hd
    simp only [hd, hd1, hd2, ↓reduceDIte]
    have hw_d : w (ZMod.castHom (dvd_mul_right (q₁ * q₂) (c₁ * c₂)) (ZMod (q₁ * q₂)) d) =
        w₁ (ZMod.castHom (dvd_mul_right q₁ c₁) (ZMod q₁) (eQC d).1) *
          w₂ (ZMod.castHom (dvd_mul_right q₂ c₂) (ZMod q₂) (eQC d).2) := by
      rw [hw]
      have hq1_eq : ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁)
            (ZMod.castHom (dvd_mul_right (q₁ * q₂) (c₁ * c₂)) (ZMod (q₁ * q₂)) d) =
          ZMod.castHom (dvd_mul_right q₁ c₁) (ZMod q₁) (eQC d).1 := by
        rw [heQC1, map_natCast]
        conv_lhs => rw [← d.natCast_zmod_val]
        simp only [map_natCast]
      have hq2_eq : ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂)
            (ZMod.castHom (dvd_mul_right (q₁ * q₂) (c₁ * c₂)) (ZMod (q₁ * q₂)) d) =
          ZMod.castHom (dvd_mul_right q₂ c₂) (ZMod q₂) (eQC d).2 := by
        rw [heQC2, map_natCast]
        conv_lhs => rw [← d.natCast_zmod_val]
        simp only [map_natCast]
      rw [hq1_eq, hq2_eq]
    have hinv1 : (eC ((hd.unit⁻¹ : (ZMod (c₁ * c₂))ˣ) : ZMod (c₁ * c₂))).1 =
        ((hd1.unit⁻¹ : (ZMod c₁)ˣ) : ZMod c₁) := by
      apply hd1.mul_left_cancel
      rw [IsUnit.mul_val_inv, hcast_c1, ← Prod.fst_mul, ← map_mul, IsUnit.mul_val_inv, map_one]; rfl
    have hinv2 : (eC ((hd.unit⁻¹ : (ZMod (c₁ * c₂))ˣ) : ZMod (c₁ * c₂))).2 =
        ((hd2.unit⁻¹ : (ZMod c₂)ˣ) : ZMod c₂) := by
      apply hd2.mul_left_cancel
      rw [IsUnit.mul_val_inv, hcast_c2, ← Prod.snd_mul, ← map_mul, IsUnit.mul_val_inv, map_one]; rfl
    have hadd_c : addCharMod (c₁ * c₂) ((m : ZMod (c₁ * c₂)) * ((hd.unit⁻¹ : (ZMod (c₁ * c₂))ˣ) : ZMod (c₁ * c₂))) =
        addCharMod c₁ (((m * u₁ : ℤ) : ZMod c₁) * ((hd1.unit⁻¹ : (ZMod c₁)ˣ) : ZMod c₁)) *
          addCharMod c₂ (((m * u₂ : ℤ) : ZMod c₂) * ((hd2.unit⁻¹ : (ZMod c₂)ˣ) : ZMod c₂)) := by
      rw [addCharMod_crt_split' hc₁ hc₂ hcop_c u₁ u₂ hu₁ hu₂]
      have h1' : (ZMod.chineseRemainder hcop_c ((m : ZMod (c₁ * c₂)) * ((hd.unit⁻¹ : (ZMod (c₁ * c₂))ˣ) : ZMod (c₁ * c₂)))).1 =
          (m : ZMod c₁) * ((hd1.unit⁻¹ : (ZMod c₁)ˣ) : ZMod c₁) := by
        simp only [map_mul, map_intCast, Prod.fst_mul, Prod.fst_intCast]; exact congrArg _ hinv1
      have h2' : (ZMod.chineseRemainder hcop_c ((m : ZMod (c₁ * c₂)) * ((hd.unit⁻¹ : (ZMod (c₁ * c₂))ˣ) : ZMod (c₁ * c₂)))).2 =
          (m : ZMod c₂) * ((hd2.unit⁻¹ : (ZMod c₂)ˣ) : ZMod c₂) := by
        simp only [map_mul, map_intCast, Prod.snd_mul, Prod.snd_intCast]; exact congrArg _ hinv2
      rw [h1', h2']
      have ha1 : (u₁ : ZMod c₁) * ((m : ZMod c₁) * ((hd1.unit⁻¹ : (ZMod c₁)ˣ) : ZMod c₁)) =
          ((m * u₁ : ℤ) : ZMod c₁) * ((hd1.unit⁻¹ : (ZMod c₁)ˣ) : ZMod c₁) := by rw [Int.cast_mul]; ring
      have ha2 : (u₂ : ZMod c₂) * ((m : ZMod c₂) * ((hd2.unit⁻¹ : (ZMod c₂)ˣ) : ZMod c₂)) =
          ((m * u₂ : ℤ) : ZMod c₂) * ((hd2.unit⁻¹ : (ZMod c₂)ˣ) : ZMod c₂) := by rw [Int.cast_mul]; ring
      rw [ha1, ha2]
    have hadd_qc : addCharMod ((q₁ * q₂) * (c₁ * c₂)) ((n : ZMod ((q₁ * q₂) * (c₁ * c₂))) * d) =
        addCharMod (q₁ * c₁) (((n * v₁ : ℤ) : ZMod (q₁ * c₁)) * (eQC d).1) *
          addCharMod (q₂ * c₂) (((n * v₂ : ℤ) : ZMod (q₂ * c₂)) * (eQC d).2) := by
      have hcong : addCharMod ((q₁ * q₂) * (c₁ * c₂)) ((n : ZMod ((q₁ * q₂) * (c₁ * c₂))) * d) =
          addCharMod ((q₁ * c₁) * (q₂ * c₂)) (eCong ((n : ZMod ((q₁ * q₂) * (c₁ * c₂))) * d)) := by
        have hv : (eCong ((n : ZMod ((q₁ * q₂) * (c₁ * c₂))) * d)).val =
            ((n : ZMod ((q₁ * q₂) * (c₁ * c₂))) * d).val :=
          zmod_val_ringEquivCongr hmul_eq _
        rw [addCharMod_eq_exp h12, addCharMod_eq_exp (mul_ne_zero h1 h2), hv]
        congr 2; exact_mod_cast hmul_eq
      rw [hcong, addCharMod_crt_split' h1 h2 hcop v₁ v₂ hv₁ hv₂]
      have h1' : (ZMod.chineseRemainder hcop (eCong ((n : ZMod ((q₁ * q₂) * (c₁ * c₂))) * d))).1 =
          (n : ZMod (q₁ * c₁)) * (eQC d).1 := by
        change (eQC ((n : ZMod ((q₁ * q₂) * (c₁ * c₂))) * d)).1 = _
        simp only [map_mul, map_intCast, Prod.fst_mul, Prod.fst_intCast]
      have h2' : (ZMod.chineseRemainder hcop (eCong ((n : ZMod ((q₁ * q₂) * (c₁ * c₂))) * d))).2 =
          (n : ZMod (q₂ * c₂)) * (eQC d).2 := by
        change (eQC ((n : ZMod ((q₁ * q₂) * (c₁ * c₂))) * d)).2 = _
        simp only [map_mul, map_intCast, Prod.snd_mul, Prod.snd_intCast]
      rw [h1', h2']
      have ha1 : (v₁ : ZMod (q₁ * c₁)) * ((n : ZMod (q₁ * c₁)) * (eQC d).1) =
          ((n * v₁ : ℤ) : ZMod (q₁ * c₁)) * (eQC d).1 := by rw [Int.cast_mul]; ring
      have ha2 : (v₂ : ZMod (q₂ * c₂)) * ((n : ZMod (q₂ * c₂)) * (eQC d).2) =
          ((n * v₂ : ℤ) : ZMod (q₂ * c₂)) * (eQC d).2 := by rw [Int.cast_mul]; ring
      rw [ha1, ha2]
    rw [hw_d, hadd_c, hadd_qc]; ring
  · simp only [hd, ↓reduceDIte]
    have hnot : ¬ (IsUnit (ZMod.castHom (dvd_mul_left c₁ q₁) (ZMod c₁) (eQC d).1) ∧
        IsUnit (ZMod.castHom (dvd_mul_left c₂ q₂) (ZMod c₂) (eQC d).2)) := fun h => hd (hunit_iff.mpr h)
    by_cases hd1 : IsUnit (ZMod.castHom (dvd_mul_left c₁ q₁) (ZMod c₁) (eQC d).1)
    · have hd2 : ¬ IsUnit (ZMod.castHom (dvd_mul_left c₂ q₂) (ZMod c₂) (eQC d).2) := fun h => hnot ⟨hd1, h⟩
      simp only [hd2, ↓reduceDIte, mul_zero]
    · simp only [hd1, ↓reduceDIte, zero_mul]

/-! ## 3. Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: divisor summability at `σ = 3/2`, explicit `c^{1/4}` bound at `c = 12`,
and `q = 1` reduction of `generalizedKloosterman` at `c = 5`. -/
example :
    (Summable fun c : ℕ+ => ((Nat.divisors c.1).card : ℝ) * (c.1 : ℝ) ^ (-(3 / 2 : ℝ))) ∧
    ((Nat.divisors 12).card : ℝ) ≤ 729 * (12 : ℝ) ^ (1 / 4 : ℝ) ∧
    generalizedKloosterman 1 5 (fun _ => (1 : ℂ)) 1 2 = kloostermanSum 1 2 5 := by
  refine ⟨summable_divisors_rpow (by norm_num), card_divisors_le_rpow_quarter (by decide), ?_⟩
  rw [generalizedKloosterman_one_left (by decide), one_mul]

end Foundations.LibGL2.Weight2Petersson
