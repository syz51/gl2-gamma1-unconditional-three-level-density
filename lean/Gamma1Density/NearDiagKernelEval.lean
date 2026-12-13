/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Gamma1Density.Defs
import Mathlib.FieldTheory.Finite.Basic

/-!
# `Gamma1Density` — Theorem 1.3 Near-Diagonal Kernel `A_{M, N}(0; c)` Prime & Prime-Square Evaluations

100% pure-Mathlib (`Bucket B = 0`, zero Deligne, zero external-hypothesis shells) exact arithmetic kernel
evaluation for **Theorem 1.3**:
- `nearDiagKernelA0`: exact `h = 0` twisted Kloosterman kernel
  `A_{M, N}(0; c) = ∑_{m ∈ (ZMod c)ˣ} e(-m⁻¹(M+N)/c) S(M, N m⁻²; c)`.
- `nearDiagKernelA0_prime_eq`: `A_{M, N}(0; ℓ) = ℓ + 1` for every prime `ℓ ∤ M N (M - N)`.
- `nearDiagKernelA0_prime_sq_eq_zero`: `A_{M, N}(0; ℓ²) = 0` for every prime `ℓ ∤ M N (M - N)`.
-/

set_option autoImplicit false

namespace Gamma1Density

open Complex Real Finset
open Foundations.LibGL2
open scoped Real BigOperators Classical

noncomputable section


/-- Classical Ramanujan sum `c_c(a) = ∑_{w ∈ (ZMod c)ˣ} e(w a / c)`. -/
def ramanujanSumMod (c : ℕ) [NeZero c] (a : ZMod c) : ℂ :=
  ∑ w : (ZMod c)ˣ, addCharMod c ((w : ZMod c) * a)

private lemma sum_addCharMod_eq_zero_of_ne_zero {c : ℕ} [NeZero c] {a : ZMod c} (ha : a ≠ 0) :
    ∑ x : ZMod c, addCharMod c (x * a) = 0 := by
  have hne1 : addCharMod c a ≠ 1 := fun h1 =>
    ha ((addCharMod_eq_one_iff (NeZero.ne c) a).mp h1)
  have hshift : addCharMod c a * ∑ x : ZMod c, addCharMod c (x * a) =
      ∑ x : ZMod c, addCharMod c (x * a) := by
    rw [Finset.mul_sum]
    have h1 : ∑ x : ZMod c, addCharMod c a * addCharMod c (x * a) =
        ∑ x : ZMod c, addCharMod c ((x + 1) * a) :=
      Finset.sum_congr rfl fun x _ => by rw [← addCharMod_add]; congr 1; ring
    rw [h1]
    exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod c)) _ _ fun _ => rfl
  have h0 : (addCharMod c a - 1) * ∑ x : ZMod c, addCharMod c (x * a) = 0 := by
    linear_combination hshift
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne1)

/-- Exact Ramanujan-sum factorization of `nearDiagKernelA0`:
`A_{M, N}(0; c) = ∑_{u ∈ (ZMod c)ˣ} c_c((u - 1)(N - M u⁻¹))`. -/
lemma nearDiagKernelA0_eq_sum_ramanujan (M N c : ℕ) [NeZero c] :
    nearDiagKernelA0 M N c =
      ∑ u : (ZMod c)ˣ,
        ramanujanSumMod c (((u : ZMod c) - 1) * ((N : ZMod c) - (M : ZMod c) * (↑(u⁻¹ : (ZMod c)ˣ) : ZMod c))) := by
  unfold nearDiagKernelA0 ramanujanSumMod
  have hrew : ∀ m : (ZMod c)ˣ,
      addCharMod c (-(↑(m⁻¹ : (ZMod c)ˣ) : ZMod c) * ((M + N : ℤ) : ZMod c)) *
        ∑ x : (ZMod c)ˣ, addCharMod c (((M : ℤ) : ZMod c) * (x : ZMod c) +
          ((N : ℤ) : ZMod c) * (↑(m⁻¹ : (ZMod c)ˣ) : ZMod c) ^ 2 * (↑(x⁻¹ : (ZMod c)ˣ) : ZMod c)) =
      ∑ u : (ZMod c)ˣ,
        addCharMod c ((↑(m⁻¹ : (ZMod c)ˣ) : ZMod c) *
          (((u : ZMod c) - 1) * ((N : ZMod c) - (M : ZMod c) * (↑(u⁻¹ : (ZMod c)ˣ) : ZMod c)))) := fun m => by
    rw [Finset.mul_sum]
    let e : (ZMod c)ˣ ≃ (ZMod c)ˣ := (Equiv.inv (ZMod c)ˣ).trans (Equiv.mulLeft (m⁻¹))
    refine Fintype.sum_equiv e _ _ fun x => ?_
    rw [← addCharMod_add]
    congr 1
    have he1 : ((e x : (ZMod c)ˣ) : ZMod c) = (↑(m⁻¹ : (ZMod c)ˣ) : ZMod c) * (↑(x⁻¹ : (ZMod c)ˣ) : ZMod c) := by
      simp [e]
    have he2 : ((↑((e x)⁻¹ : (ZMod c)ˣ) : ZMod c)) = (x : ZMod c) * (m : ZMod c) := by
      simp [e, mul_inv_rev]
    have hmul : (↑(m⁻¹ : (ZMod c)ˣ) : ZMod c) * (m : ZMod c) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hinv_x : (x : ZMod c) * (↑(x⁻¹ : (ZMod c)ˣ) : ZMod c) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [he1, he2]; push_cast
    linear_combination (M : ZMod c) * (x : ZMod c) * (-hmul) +
      (M : ZMod c) * (↑(m⁻¹ : (ZMod c)ˣ) : ZMod c) *
        ((↑(m⁻¹ : (ZMod c)ˣ) : ZMod c) * (m : ZMod c) * hinv_x + hmul)
  calc ∑ m : (ZMod c)ˣ, _ = ∑ m : (ZMod c)ˣ, ∑ u : (ZMod c)ˣ,
          addCharMod c ((↑(m⁻¹ : (ZMod c)ˣ) : ZMod c) *
            (((u : ZMod c) - 1) * ((N : ZMod c) - (M : ZMod c) * (↑(u⁻¹ : (ZMod c)ˣ) : ZMod c)))) :=
        Finset.sum_congr rfl fun m _ => hrew m
    _ = ∑ u : (ZMod c)ˣ, ∑ m : (ZMod c)ˣ,
          addCharMod c ((↑(m⁻¹ : (ZMod c)ˣ) : ZMod c) *
            (((u : ZMod c) - 1) * ((N : ZMod c) - (M : ZMod c) * (↑(u⁻¹ : (ZMod c)ˣ) : ZMod c)))) :=
        Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun u _ =>
        Fintype.sum_equiv (Equiv.inv (ZMod c)ˣ) _ _ fun _ => rfl

private lemma ramanujanSumMod_prime {ℓ : ℕ} (hℓ : ℓ.Prime) (a : ZMod ℓ) :
    haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩
    ramanujanSumMod ℓ a = if a = 0 then (ℓ : ℂ) - 1 else -1 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  unfold ramanujanSumMod
  by_cases ha : a = 0
  · subst ha
    simp only [mul_zero, addCharMod_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ↓reduceIte, ZMod.card_units_eq_totient, Nat.totient_prime hℓ]
    rw [Nat.cast_sub hℓ.pos, Nat.cast_one]
  · simp only [ha, ↓reduceIte]
    have hfull := sum_addCharMod_eq_zero_of_ne_zero (c := ℓ) ha
    have hsplit : ∑ x : ZMod ℓ, addCharMod ℓ (x * a) =
        1 + ∑ w : (ZMod ℓ)ˣ, addCharMod ℓ ((w : ZMod ℓ) * a) := by
      have h0 : ∑ x : ZMod ℓ, addCharMod ℓ (x * a) =
          addCharMod ℓ (0 * a) + ∑ x ∈ (Finset.univ : Finset (ZMod ℓ)).erase 0, addCharMod ℓ (x * a) :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod ℓ))).symm
      rw [h0, zero_mul, addCharMod_zero]
      congr 1; symm
      refine Finset.sum_bij (fun w _ => (w : ZMod ℓ))
        (fun w _ => Finset.mem_erase.mpr ⟨w.ne_zero, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Units.ext h)
        (fun x hx => ⟨Units.mk0 x (Finset.mem_erase.mp hx).1, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    linear_combination hfull - hsplit

/-- **Exact Prime Evaluation (Theorem 1.3):**
For every prime `ℓ ∤ M N (M - N)`, `nearDiagKernelA0 M N ℓ = ℓ + 1`. -/
theorem nearDiagKernelA0_prime_eq {M N ℓ : ℕ} (hℓ : ℓ.Prime)
    (hM : ¬ ℓ ∣ M) (hN : ¬ ℓ ∣ N) (hMN : ¬ ℓ ∣ Int.natAbs ((M : ℤ) - (N : ℤ))) :
    haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩
    nearDiagKernelA0 M N ℓ = (ℓ : ℂ) + 1 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  rw [nearDiagKernelA0_eq_sum_ramanujan]
  have hM0 : (M : ZMod ℓ) ≠ 0 := mt (ZMod.natCast_eq_zero_iff M ℓ).mp hM
  have hN0 : (N : ZMod ℓ) ≠ 0 := mt (ZMod.natCast_eq_zero_iff N ℓ).mp hN
  have hMN0 : (M : ZMod ℓ) ≠ (N : ZMod ℓ) := fun heq => by
    apply hMN
    have hZ : (((M : ℤ) - (N : ℤ) : ℤ) : ZMod ℓ) = 0 := by
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_eq_zero]; exact heq
    exact Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hZ)
  let u₀ : (ZMod ℓ)ˣ := Units.mk0 (M : ZMod ℓ) hM0 * (Units.mk0 (N : ZMod ℓ) hN0)⁻¹
  have hu₀_ne1 : u₀ ≠ 1 := fun h1 => by
    have hval : (M : ZMod ℓ) * (N : ZMod ℓ)⁻¹ = 1 := by
      have := congrArg (fun x : (ZMod ℓ)ˣ => (x : ZMod ℓ)) h1
      simpa [u₀] using this
    exact hMN0 (by calc (M : ZMod ℓ) = (M : ZMod ℓ) * (N : ZMod ℓ)⁻¹ * (N : ZMod ℓ) := by rw [mul_assoc, inv_mul_cancel₀ hN0, mul_one]
      _ = (N : ZMod ℓ) := by rw [hval, one_mul])
  have hroot : ∀ u : (ZMod ℓ)ˣ,
      ((u : ZMod ℓ) - 1) * ((N : ZMod ℓ) - (M : ZMod ℓ) * (↑(u⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ)) = 0 ↔
      u = 1 ∨ u = u₀ := fun u => by
    rw [mul_eq_zero, sub_eq_zero, sub_eq_zero]
    constructor
    · rintro (h1 | h2)
      · exact Or.inl (Units.ext h1)
      · right; apply Units.ext
        have hu_ne : (u : ZMod ℓ) ≠ 0 := u.ne_zero
        have hmul : (N : ZMod ℓ) * (u : ZMod ℓ) = (M : ZMod ℓ) := by
          have := congrArg (· * (u : ZMod ℓ)) h2
          simp only [mul_assoc, Units.val_inv_eq_inv_val, inv_mul_cancel₀ hu_ne, mul_one] at this
          exact this
        calc (u : ZMod ℓ) = (N : ZMod ℓ)⁻¹ * ((N : ZMod ℓ) * (u : ZMod ℓ)) := by rw [← mul_assoc, inv_mul_cancel₀ hN0, one_mul]
          _ = (M : ZMod ℓ) * (N : ZMod ℓ)⁻¹ := by rw [hmul, mul_comm]
          _ = (u₀ : ZMod ℓ) := by simp [u₀]
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · right; dsimp only [u₀]; rw [mul_inv_rev, inv_inv, Units.val_mul]
        simp only [Units.val_mk0, Units.val_inv_eq_inv_val]
        rw [mul_comm (N : ZMod ℓ), ← mul_assoc, mul_inv_cancel₀ hM0, one_mul]
  have hrew : ∑ u : (ZMod ℓ)ˣ,
        ramanujanSumMod ℓ (((u : ZMod ℓ) - 1) * ((N : ZMod ℓ) - (M : ZMod ℓ) * (↑(u⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ))) =
      ∑ u : (ZMod ℓ)ˣ, (if u = 1 ∨ u = u₀ then (ℓ : ℂ) - 1 else -1) :=
    Finset.sum_congr rfl fun u _ => by rw [ramanujanSumMod_prime hℓ, if_congr (hroot u) rfl rfl]
  rw [hrew]
  have hset : (Finset.univ : Finset (ZMod ℓ)ˣ).filter (fun u => u = 1 ∨ u = u₀) = {1, u₀} := by
    ext u; simp
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : (ZMod ℓ)ˣ => u = 1 ∨ u = u₀)]
  have h1 : ∑ u ∈ (Finset.univ : Finset (ZMod ℓ)ˣ).filter (fun u => u = 1 ∨ u = u₀),
      (if u = 1 ∨ u = u₀ then (ℓ : ℂ) - 1 else -1) = 2 * ((ℓ : ℂ) - 1) := by
    rw [hset, Finset.sum_pair hu₀_ne1.symm]; simp; ring
  have h2 : ∑ u ∈ (Finset.univ : Finset (ZMod ℓ)ˣ).filter (fun u => ¬(u = 1 ∨ u = u₀)),
      (if u = 1 ∨ u = u₀ then (ℓ : ℂ) - 1 else -1) = -(((ℓ : ℂ) - 3)) := by
    have hcongr : ∑ u ∈ (Finset.univ : Finset (ZMod ℓ)ˣ).filter (fun u => ¬(u = 1 ∨ u = u₀)),
        (if u = 1 ∨ u = u₀ then (ℓ : ℂ) - 1 else -1) =
        ∑ _u ∈ (Finset.univ : Finset (ZMod ℓ)ˣ).filter (fun u => ¬(u = 1 ∨ u = u₀)), (-1 : ℂ) :=
      Finset.sum_congr rfl fun u hu => by simp [(Finset.mem_filter.mp hu).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    have hcard_tot : ((Finset.univ : Finset (ZMod ℓ)ˣ).filter (fun u => u = 1 ∨ u = u₀)).card +
        ((Finset.univ : Finset (ZMod ℓ)ˣ).filter (fun u => ¬(u = 1 ∨ u = u₀))).card = ℓ - 1 := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not _ _ _),
        Finset.filter_union_filter_not_eq, Finset.card_univ, ZMod.card_units_eq_totient,
        Nat.totient_prime hℓ]
    have hcard2 : ((Finset.univ : Finset (ZMod ℓ)ˣ).filter (fun u => u = 1 ∨ u = u₀)).card = 2 := by
      rw [hset, Finset.card_pair hu₀_ne1.symm]
    have hℓ3 : 3 ≤ ℓ := by
      have h2' := hℓ.two_le
      by_contra hlt
      have hℓ2 : ℓ = 2 := by omega
      subst hℓ2; omega
    have hcard_rest : (((Finset.univ : Finset (ZMod ℓ)ˣ).filter (fun u => ¬(u = 1 ∨ u = u₀))).card : ℂ) =
        (ℓ : ℂ) - 3 := by
      have hnat : ((Finset.univ : Finset (ZMod ℓ)ˣ).filter (fun u => ¬(u = 1 ∨ u = u₀))).card = ℓ - 3 := by omega
      rw [hnat, Nat.cast_sub hℓ3]; norm_num
    rw [hcard_rest]
  rw [h1, h2]; ring

private lemma ramanujanSumMod_prime_sq {ℓ : ℕ} (hℓ : ℓ.Prime) (a : ZMod (ℓ ^ 2)) :
    haveI : NeZero (ℓ ^ 2) := ⟨pow_ne_zero 2 hℓ.ne_zero⟩
    ramanujanSumMod (ℓ ^ 2) a =
      if a = 0 then (ℓ : ℂ) ^ 2 - (ℓ : ℂ)
      else if ℓ ∣ a.val then -(ℓ : ℂ) else 0 := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have : NeZero (ℓ ^ 2) := ⟨pow_ne_zero 2 hℓ.ne_zero⟩
  unfold ramanujanSumMod
  by_cases ha : a = 0
  · subst ha
    simp only [mul_zero, addCharMod_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ↓reduceIte, ZMod.card_units_eq_totient, Nat.totient_prime_pow hℓ (by omega : 0 < 2)]
    have h1 : ℓ ^ (2 - 1) * (ℓ - 1) = ℓ ^ 2 - ℓ := by
      simp only [Nat.reduceSub, pow_one, mul_tsub, mul_one, sq]
    rw [h1, Nat.cast_sub (by nlinarith [hℓ.two_le])]; push_cast; ring
  · simp only [ha, ↓reduceIte]
    have hfull := sum_addCharMod_eq_zero_of_ne_zero (c := ℓ ^ 2) ha
    have hsplit : ∑ x : ZMod (ℓ ^ 2), addCharMod (ℓ ^ 2) (x * a) =
        (∑ w : (ZMod (ℓ ^ 2))ˣ, addCharMod (ℓ ^ 2) ((w : ZMod (ℓ ^ 2)) * a)) +
        (∑ j : ZMod ℓ, addCharMod ℓ (j * (a.val : ZMod ℓ))) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : ZMod (ℓ ^ 2) => IsUnit x)]
      congr 1
      · symm
        refine Finset.sum_bij (fun w _ => (w : ZMod (ℓ ^ 2)))
          (fun w _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.isUnit⟩)
          (fun _ _ _ _ h => Units.ext h)
          (fun x hx => ⟨(Finset.mem_filter.mp hx).2.unit, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      · symm
        refine Finset.sum_bij (fun j _ => ((ℓ * j.val : ℕ) : ZMod (ℓ ^ 2)))
          (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hu => by
            have hcop : Nat.Coprime (ℓ * j.val) (ℓ ^ 2) := (ZMod.isUnit_iff_coprime _ _).mp hu
            have h1 : ℓ ∣ Nat.gcd (ℓ * j.val) (ℓ ^ 2) := Nat.dvd_gcd (dvd_mul_right ℓ _) (dvd_pow_self ℓ two_ne_zero)
            rw [hcop.gcd_eq_one] at h1
            have hle := Nat.le_of_dvd (by norm_num) h1; have := hℓ.two_le; omega⟩)
          (fun j₁ _ j₂ _ heq => by
            have hsub := congrArg ZMod.val heq
            have hlt1 : ℓ * j₁.val < ℓ ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left j₁.val_lt hℓ.pos
            have hlt2 : ℓ * j₂.val < ℓ ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left j₂.val_lt hℓ.pos
            rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hsub
            exact (ZMod.val_injective ℓ) (Nat.eq_of_mul_eq_mul_left hℓ.pos hsub))
          (fun x hx => by
            have hnu : ¬ IsUnit x := (Finset.mem_filter.mp hx).2
            have hncop : ¬ Nat.Coprime x.val (ℓ ^ 2) := fun hc => by
              apply hnu; rw [← ZMod.natCast_zmod_val x]; exact (ZMod.isUnit_iff_coprime _ _).mpr hc
            have hℓdvd : ℓ ∣ x.val := by
              by_contra hnd
              exact hncop ((hℓ.coprime_iff_not_dvd.mpr hnd).symm.pow_right 2)
            obtain ⟨t, ht⟩ := hℓdvd
            have ht_lt : t < ℓ := by
              have hlt : ℓ * t < ℓ * ℓ := by rw [← ht, ← sq]; exact x.val_lt
              exact Nat.lt_of_mul_lt_mul_left hlt
            refine ⟨(t : ZMod ℓ), Finset.mem_univ _, ?_⟩
            rw [ZMod.val_natCast_of_lt ht_lt, ← ht, ZMod.natCast_zmod_val])
          (fun j _ => by
            have hlhs : ((ℓ * j.val : ℕ) : ZMod (ℓ ^ 2)) * a = ((ℓ * (j.val * a.val) : ℕ) : ZMod (ℓ ^ 2)) := by
              conv_lhs => rw [← ZMod.natCast_zmod_val a]
              push_cast; ring
            have hrhs : j * (a.val : ZMod ℓ) = ((j.val * a.val : ℕ) : ZMod ℓ) := by
              conv_lhs => rw [← ZMod.natCast_zmod_val j]
              push_cast; rfl
            rw [hlhs, hrhs, addCharMod_natCast (NeZero.ne (ℓ ^ 2)), addCharMod_natCast (NeZero.ne ℓ)]
            congr 1; push_cast
            have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
            field_simp [hℓC])
    have hmul_sum : ∑ j : ZMod ℓ, addCharMod ℓ (j * (a.val : ZMod ℓ)) = if ℓ ∣ a.val then (ℓ : ℂ) else 0 := by
      by_cases hd : ℓ ∣ a.val
      · have h0 : (a.val : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff a.val ℓ).mpr hd
        simp [hd, h0, ZMod.card]
      · have hne : (a.val : ZMod ℓ) ≠ 0 := mt (ZMod.natCast_eq_zero_iff a.val ℓ).mp hd
        rw [ite_eq_right_iff.mpr fun h => absurd h hd]
        exact sum_addCharMod_eq_zero_of_ne_zero hne
    rw [hmul_sum] at hsplit
    by_cases hd : ℓ ∣ a.val
    · simp only [hd, ↓reduceIte] at hsplit ⊢; linear_combination hfull - hsplit
    · simp only [hd, ↓reduceIte] at hsplit ⊢; linear_combination hfull - hsplit

/-- **Exact Prime-Square Vanishing (Theorem 1.3):**
For every prime `ℓ ∤ M N (M - N)`, `nearDiagKernelA0 M N (ℓ ^ 2) = 0`. -/
theorem nearDiagKernelA0_prime_sq_eq_zero {M N ℓ : ℕ} (hℓ : ℓ.Prime)
    (hM : ¬ ℓ ∣ M) (hN : ¬ ℓ ∣ N) (hMN : ¬ ℓ ∣ Int.natAbs ((M : ℤ) - (N : ℤ))) :
    haveI : NeZero (ℓ ^ 2) := ⟨pow_ne_zero 2 hℓ.ne_zero⟩
    nearDiagKernelA0 M N (ℓ ^ 2) = 0 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have : NeZero (ℓ ^ 2) := ⟨pow_ne_zero 2 hℓ.ne_zero⟩
  rw [nearDiagKernelA0_eq_sum_ramanujan]
  let red : (ZMod (ℓ ^ 2))ˣ →* (ZMod ℓ)ˣ := Units.map (ZMod.castHom (dvd_pow_self ℓ two_ne_zero) (ZMod ℓ)).toMonoidHom
  have hcast_eq : ∀ x : ZMod (ℓ ^ 2), ZMod.castHom (dvd_pow_self ℓ two_ne_zero) (ZMod ℓ) x = (x.val : ZMod ℓ) := fun x => by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    exact map_natCast _ _
  have hred_val : ∀ u : (ZMod (ℓ ^ 2))ˣ, (red u : ZMod ℓ) = ZMod.castHom (dvd_pow_self ℓ two_ne_zero) (ZMod ℓ) (u : ZMod (ℓ ^ 2)) :=
    fun _ => rfl
  let aFn : (ZMod (ℓ ^ 2))ˣ → ZMod (ℓ ^ 2) := fun u =>
    ((u : ZMod (ℓ ^ 2)) - 1) * ((N : ZMod (ℓ ^ 2)) - (M : ZMod (ℓ ^ 2)) * (↑(u⁻¹ : (ZMod (ℓ ^ 2))ˣ) : ZMod (ℓ ^ 2)))
  have hM_u : IsUnit (M : ZMod (ℓ ^ 2)) :=
    (ZMod.isUnit_iff_coprime M (ℓ ^ 2)).mpr ((hℓ.coprime_iff_not_dvd.mpr hM).symm.pow_right 2)
  have hN_u : IsUnit (N : ZMod (ℓ ^ 2)) :=
    (ZMod.isUnit_iff_coprime N (ℓ ^ 2)).mpr ((hℓ.coprime_iff_not_dvd.mpr hN).symm.pow_right 2)
  have hMN_mod : (M : ZMod ℓ) ≠ (N : ZMod ℓ) := fun heq => by
    apply hMN
    have hZ : (((M : ℤ) - (N : ℤ) : ℤ) : ZMod ℓ) = 0 := by
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_eq_zero]; exact heq
    exact Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hZ)
  let u₀ : (ZMod (ℓ ^ 2))ˣ := hM_u.unit * hN_u.unit⁻¹
  rw [← Finset.sum_fiberwise_of_maps_to (g := red) (t := (Finset.univ : Finset (ZMod ℓ)ˣ))
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_eq_zero fun v _ => ?_
  have hfiber_zero : ∀ w : (ZMod (ℓ ^ 2))ˣ, red w = v →
      ∑ u ∈ (Finset.univ : Finset (ZMod (ℓ ^ 2))ˣ).filter (fun u => red u = v), ramanujanSumMod (ℓ ^ 2) (aFn u) = 0 := by
    intro w hw
    have hunit_t : ∀ t : Fin ℓ, IsUnit ((1 : ZMod (ℓ ^ 2)) + ((ℓ * t.1 : ℕ) : ZMod (ℓ ^ 2))) := fun t => by
      have hcop : Nat.Coprime (1 + ℓ * t.1) (ℓ ^ 2) := by
        refine (hℓ.coprime_iff_not_dvd.mpr fun hd => ?_).symm.pow_right 2
        have h1 : ℓ ∣ 1 := (Nat.dvd_add_left (dvd_mul_right ℓ t.1)).mp hd
        have hle := Nat.le_of_dvd (by norm_num) h1; have := hℓ.two_le; omega
      simpa using (ZMod.isUnit_iff_coprime (1 + ℓ * t.1) (ℓ ^ 2)).mpr hcop
    let φ : Fin ℓ → (ZMod (ℓ ^ 2))ˣ := fun t => w * (hunit_t t).unit
    have hφ_red : ∀ t : Fin ℓ, red (φ t) = v := fun t => by
      rw [map_mul, hw]
      have h1 : red (hunit_t t).unit = 1 := by
        apply Units.ext; rw [hred_val, Units.val_one]
        change ZMod.castHom (dvd_pow_self ℓ two_ne_zero) (ZMod ℓ) (1 + ((ℓ * t.1 : ℕ) : ZMod (ℓ ^ 2))) = 1
        rw [map_add, map_one, map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
      rw [h1, mul_one]
    have hφ_inj : Function.Injective φ := fun t₁ t₂ heq => by
      have h1 : (hunit_t t₁).unit = (hunit_t t₂).unit := mul_left_cancel heq
      have hv : (1 : ZMod (ℓ ^ 2)) + ((ℓ * t₁.1 : ℕ) : ZMod (ℓ ^ 2)) =
          (1 : ZMod (ℓ ^ 2)) + ((ℓ * t₂.1 : ℕ) : ZMod (ℓ ^ 2)) := by
        simpa only [IsUnit.unit_spec] using congrArg (fun x : (ZMod (ℓ ^ 2))ˣ => (x : ZMod (ℓ ^ 2))) h1
      have hval : ((ℓ * t₁.1 : ℕ) : ZMod (ℓ ^ 2)) = ((ℓ * t₂.1 : ℕ) : ZMod (ℓ ^ 2)) := add_left_cancel hv
      have hlt1 : ℓ * t₁.1 < ℓ ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left t₁.2 hℓ.pos
      have hlt2 : ℓ * t₂.1 < ℓ ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left t₂.2 hℓ.pos
      have hv2 := congrArg ZMod.val hval
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv2
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left hℓ.pos hv2)
    have hφ_surj : ∀ u ∈ (Finset.univ : Finset (ZMod (ℓ ^ 2))ˣ).filter (fun u => red u = v),
        ∃ t : Fin ℓ, φ t = u := fun u hu => by
      have hru : red u = red w := (Finset.mem_filter.mp hu).2.trans hw.symm
      let z : (ZMod (ℓ ^ 2))ˣ := w⁻¹ * u
      have hrz : red z = 1 := by rw [map_mul, map_inv, hru, inv_mul_cancel]
      have hcast0 : ZMod.castHom (dvd_pow_self ℓ two_ne_zero) (ZMod ℓ) ((z : ZMod (ℓ ^ 2)) - 1) = 0 := by
        rw [map_sub, map_one, ← hred_val, hrz, Units.val_one, sub_self]
      rw [hcast_eq] at hcast0
      have hdvd : ℓ ∣ ((z : ZMod (ℓ ^ 2)) - 1).val := (ZMod.natCast_eq_zero_iff _ ℓ).mp hcast0
      obtain ⟨t, ht⟩ := hdvd
      have ht_lt : t < ℓ := by
        have hlt : ℓ * t < ℓ * ℓ := by rw [← ht, ← sq]; exact ((z : ZMod (ℓ ^ 2)) - 1).val_lt
        exact Nat.lt_of_mul_lt_mul_left hlt
      refine ⟨⟨t, ht_lt⟩, ?_⟩
      apply Units.ext
      have hz_eq : (z : ZMod (ℓ ^ 2)) = 1 + ((ℓ * t : ℕ) : ZMod (ℓ ^ 2)) := by
        rw [← ht, ZMod.natCast_zmod_val]; ring
      change (w : ZMod (ℓ ^ 2)) * (1 + ((ℓ * t : ℕ) : ZMod (ℓ ^ 2))) = (u : ZMod (ℓ ^ 2))
      rw [← hz_eq, ← Units.val_mul]; simp [z]
    have hsum_eq : ∑ u ∈ (Finset.univ : Finset (ZMod (ℓ ^ 2))ˣ).filter (fun u => red u = v),
          ramanujanSumMod (ℓ ^ 2) (aFn u) = ∑ t : Fin ℓ, ramanujanSumMod (ℓ ^ 2) (aFn (φ t)) := by
      symm
      exact Finset.sum_bij (fun t _ => φ t)
        (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ_red t⟩)
        (fun _ _ _ _ h => hφ_inj h)
        (fun u hu => by obtain ⟨t, ht⟩ := hφ_surj u hu; exact ⟨t, Finset.mem_univ _, ht⟩)
        (fun _ _ => rfl)
    rw [hsum_eq]
    have hred_a : ∀ t : Fin ℓ, ZMod.castHom (dvd_pow_self ℓ two_ne_zero) (ZMod ℓ) (aFn (φ t)) =
        ((v : ZMod ℓ) - 1) * ((N : ZMod ℓ) - (M : ZMod ℓ) * (↑(v⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ)) := fun t => by
      dsimp only [aFn]
      rw [map_mul, map_sub, map_sub, map_one, map_mul, map_natCast, map_natCast,
        ← hred_val (φ t), hφ_red t]
      have hinv : ZMod.castHom (dvd_pow_self ℓ two_ne_zero) (ZMod ℓ) (↑((φ t)⁻¹ : (ZMod (ℓ ^ 2))ˣ) : ZMod (ℓ ^ 2)) =
          (↑(v⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) := by
        rw [← hred_val ((φ t)⁻¹), map_inv, hφ_red t]
      rw [hinv]
    have hru₀_eq : (red u₀ : ZMod ℓ) = (M : ZMod ℓ) * (N : ZMod ℓ)⁻¹ := by
      rw [hred_val]; dsimp only [u₀]; rw [Units.val_mul, map_mul]
      have hinvN : ZMod.castHom (dvd_pow_self ℓ two_ne_zero) (ZMod ℓ) (↑(hN_u.unit⁻¹) : ZMod (ℓ ^ 2)) = (N : ZMod ℓ)⁻¹ := by
        have hm := congrArg (ZMod.castHom (dvd_pow_self ℓ two_ne_zero) (ZMod ℓ)) hN_u.unit.mul_inv
        rw [map_mul, map_one, hN_u.unit_spec, map_natCast] at hm
        exact eq_inv_of_mul_eq_one_right hm
      rw [hM_u.unit_spec, map_natCast, hinvN]
    by_cases hv1 : v = 1
    · have ha_div : ∀ t : Fin ℓ, ℓ ∣ (aFn (φ t)).val := fun t => by
        rw [← ZMod.natCast_eq_zero_iff, ← hcast_eq, hred_a t, hv1, Units.val_one, sub_self, zero_mul]
      obtain ⟨t₀, ht₀⟩ := hφ_surj 1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [map_one, hv1]⟩)
      have hunique : ∀ t : Fin ℓ, aFn (φ t) = 0 ↔ t = t₀ := fun t => by
        constructor
        · intro ha0
          have hfac2_unit : IsUnit ((N : ZMod (ℓ ^ 2)) - (M : ZMod (ℓ ^ 2)) * (↑((φ t)⁻¹ : (ZMod (ℓ ^ 2))ˣ) : ZMod (ℓ ^ 2))) := by
            set y := (N : ZMod (ℓ ^ 2)) - (M : ZMod (ℓ ^ 2)) * (↑((φ t)⁻¹ : (ZMod (ℓ ^ 2))ˣ) : ZMod (ℓ ^ 2))
            have hy_mod : (y.val : ZMod ℓ) ≠ 0 := by
              rw [← hcast_eq]
              have : ZMod.castHom (dvd_pow_self ℓ two_ne_zero) (ZMod ℓ) y = (N : ZMod ℓ) - (M : ZMod ℓ) := by
                dsimp only [y]; rw [map_sub, map_mul, map_natCast, map_natCast, ← hred_val ((φ t)⁻¹),
                  map_inv, hφ_red t, hv1, inv_one, Units.val_one, mul_one]
              rw [this, sub_ne_zero]; exact hMN_mod.symm
            have hnd : ¬ ℓ ∣ y.val := fun hd => hy_mod ((ZMod.natCast_eq_zero_iff _ ℓ).mpr hd)
            rw [← ZMod.natCast_zmod_val y]
            exact (ZMod.isUnit_iff_coprime _ _).mpr ((hℓ.coprime_iff_not_dvd.mpr hnd).symm.pow_right 2)
          have hsub0 : (φ t : ZMod (ℓ ^ 2)) - 1 = 0 := hfac2_unit.mul_left_eq_zero.mp ha0
          exact hφ_inj (ht₀.symm ▸ Units.ext (sub_eq_zero.mp hsub0))
        · rintro rfl; rw [ht₀]; simp [aFn]
      calc ∑ t : Fin ℓ, ramanujanSumMod (ℓ ^ 2) (aFn (φ t))
          = ∑ t : Fin ℓ, (if t = t₀ then (ℓ : ℂ) ^ 2 - (ℓ : ℂ) else -(ℓ : ℂ)) :=
            Finset.sum_congr rfl fun t _ => by
              rw [ramanujanSumMod_prime_sq hℓ, if_congr (hunique t) rfl rfl]
              split_ifs with h1 h2
              · rfl
              · rfl
              · exact absurd (ha_div t) h2
        _ = ((ℓ : ℂ) ^ 2 - (ℓ : ℂ)) + ∑ _t ∈ (Finset.univ : Finset (Fin ℓ)).erase t₀, (-(ℓ : ℂ)) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t₀)]; simp only [↓reduceIte]
            congr 1; exact Finset.sum_congr rfl fun t ht => by simp [(Finset.mem_erase.mp ht).1]
        _ = ((ℓ : ℂ) ^ 2 - (ℓ : ℂ)) + ((ℓ - 1 : ℕ) : ℂ) * (-(ℓ : ℂ)) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ t₀), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = 0 := by rw [Nat.cast_sub hℓ.pos, Nat.cast_one]; ring
    · by_cases hv0 : v = red u₀
      · have ha_div : ∀ t : Fin ℓ, ℓ ∣ (aFn (φ t)).val := fun t => by
          rw [← ZMod.natCast_eq_zero_iff, ← hcast_eq, hred_a t, hv0]
          have hM0 : (M : ZMod ℓ) ≠ 0 := mt (ZMod.natCast_eq_zero_iff M ℓ).mp hM
          have hN0 : (N : ZMod ℓ) ≠ 0 := mt (ZMod.natCast_eq_zero_iff N ℓ).mp hN
          have hu₀_inv : (↑((red u₀)⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) = (N : ZMod ℓ) * (M : ZMod ℓ)⁻¹ := by
            have h1 : (red u₀ : ZMod ℓ) * (↑((red u₀)⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) = 1 := by
              rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
            rw [hru₀_eq] at h1
            have : ((M : ZMod ℓ) * (N : ZMod ℓ)⁻¹) * ((N : ZMod ℓ) * (M : ZMod ℓ)⁻¹) = 1 := by
              field_simp [hM0, hN0]
            exact mul_left_cancel₀ (mul_ne_zero hM0 (inv_ne_zero hN0)) (h1.trans this.symm)
          rw [hu₀_inv, ← mul_assoc, mul_comm (M : ZMod ℓ), mul_assoc, mul_inv_cancel₀ hM0, mul_one, sub_self, mul_zero]
        obtain ⟨t₀, ht₀⟩ := hφ_surj u₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0.symm⟩)
        have hunique : ∀ t : Fin ℓ, aFn (φ t) = 0 ↔ t = t₀ := fun t => by
          constructor
          · intro ha0
            have hfac1_unit : IsUnit ((φ t : ZMod (ℓ ^ 2)) - 1) := by
              set y := (φ t : ZMod (ℓ ^ 2)) - 1
              have hy_mod : (y.val : ZMod ℓ) ≠ 0 := by
                rw [← hcast_eq]; dsimp only [y]; rw [map_sub, map_one, ← hred_val (φ t), hφ_red t, sub_ne_zero]
                exact fun h => hv1 (Units.ext h)
              have hnd : ¬ ℓ ∣ y.val := fun hd => hy_mod ((ZMod.natCast_eq_zero_iff _ ℓ).mpr hd)
              rw [← ZMod.natCast_zmod_val y]
              exact (ZMod.isUnit_iff_coprime _ _).mpr ((hℓ.coprime_iff_not_dvd.mpr hnd).symm.pow_right 2)
            have hsub0 : (N : ZMod (ℓ ^ 2)) - (M : ZMod (ℓ ^ 2)) * (↑((φ t)⁻¹ : (ZMod (ℓ ^ 2))ˣ) : ZMod (ℓ ^ 2)) = 0 :=
              hfac1_unit.mul_right_eq_zero.mp ha0
            have hu_eq : φ t = u₀ := by
              apply Units.ext
              have heq1 : (M : ZMod (ℓ ^ 2)) * (↑((φ t)⁻¹ : (ZMod (ℓ ^ 2))ˣ) : ZMod (ℓ ^ 2)) = (N : ZMod (ℓ ^ 2)) :=
                (sub_eq_zero.mp hsub0).symm
              have hmul : (N : ZMod (ℓ ^ 2)) * (φ t : ZMod (ℓ ^ 2)) = (M : ZMod (ℓ ^ 2)) := by
                have := congrArg (· * (φ t : ZMod (ℓ ^ 2))) heq1.symm
                rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one] at this
                exact this
              have : hN_u.unit * φ t = hM_u.unit := Units.ext (by simpa [hN_u.unit_spec, hM_u.unit_spec] using hmul)
              have : φ t = hN_u.unit⁻¹ * hM_u.unit := eq_inv_mul_of_mul_eq this
              rw [this, mul_comm]
            exact hφ_inj (hu_eq.trans ht₀.symm)
          · rintro rfl; rw [ht₀]; dsimp only [aFn, u₀]
            have : (M : ZMod (ℓ ^ 2)) * (↑((hM_u.unit * hN_u.unit⁻¹)⁻¹ : (ZMod (ℓ ^ 2))ˣ) : ZMod (ℓ ^ 2)) = (N : ZMod (ℓ ^ 2)) := by
              rw [mul_inv_rev, inv_inv, Units.val_mul, mul_comm (hN_u.unit : ZMod (ℓ ^ 2)), ← mul_assoc]
              have hm : (M : ZMod (ℓ ^ 2)) * (↑(hM_u.unit⁻¹) : ZMod (ℓ ^ 2)) = 1 := by
                simpa only [hM_u.unit_spec] using hM_u.unit.mul_inv
              rw [hm, one_mul, hN_u.unit_spec]
            rw [this, sub_self, mul_zero]
        calc ∑ t : Fin ℓ, ramanujanSumMod (ℓ ^ 2) (aFn (φ t))
            = ∑ t : Fin ℓ, (if t = t₀ then (ℓ : ℂ) ^ 2 - (ℓ : ℂ) else -(ℓ : ℂ)) :=
              Finset.sum_congr rfl fun t _ => by
                rw [ramanujanSumMod_prime_sq hℓ, if_congr (hunique t) rfl rfl]
                split_ifs with h1 h2
                · rfl
                · rfl
                · exact absurd (ha_div t) h2
          _ = ((ℓ : ℂ) ^ 2 - (ℓ : ℂ)) + ∑ _t ∈ (Finset.univ : Finset (Fin ℓ)).erase t₀, (-(ℓ : ℂ)) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t₀)]; simp only [↓reduceIte]
              congr 1; exact Finset.sum_congr rfl fun t ht => by simp [(Finset.mem_erase.mp ht).1]
          _ = ((ℓ : ℂ) ^ 2 - (ℓ : ℂ)) + ((ℓ - 1 : ℕ) : ℂ) * (-(ℓ : ℂ)) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ t₀), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = 0 := by rw [Nat.cast_sub hℓ.pos, Nat.cast_one]; ring
      · refine Finset.sum_eq_zero fun t _ => ?_
        have hnd : ¬ ℓ ∣ (aFn (φ t)).val := fun hd => by
          have h0 : ZMod.castHom (dvd_pow_self ℓ two_ne_zero) (ZMod ℓ) (aFn (φ t)) = 0 := by
            rw [hcast_eq]; exact (ZMod.natCast_eq_zero_iff _ ℓ).mpr hd
          rw [hred_a t, mul_eq_zero, sub_eq_zero, sub_eq_zero] at h0
          rcases h0 with h1 | h2
          · exact hv1 (Units.ext h1)
          · apply hv0; apply Units.ext
            have hv_ne : (v : ZMod ℓ) ≠ 0 := v.ne_zero
            have hN0 : (N : ZMod ℓ) ≠ 0 := mt (ZMod.natCast_eq_zero_iff N ℓ).mp hN
            have hmul : (N : ZMod ℓ) * (v : ZMod ℓ) = (M : ZMod ℓ) := by
              have := congrArg (· * (v : ZMod ℓ)) h2
              simp only [mul_assoc, Units.val_inv_eq_inv_val, inv_mul_cancel₀ hv_ne, mul_one] at this
              exact this
            rw [hru₀_eq]
            calc (v : ZMod ℓ) = (N : ZMod ℓ)⁻¹ * ((N : ZMod ℓ) * (v : ZMod ℓ)) := by rw [← mul_assoc, inv_mul_cancel₀ hN0, one_mul]
              _ = (M : ZMod ℓ) * (N : ZMod ℓ)⁻¹ := by rw [hmul, mul_comm]
        have hne0 : aFn (φ t) ≠ 0 := fun h0 => hnd (by simp [h0])
        simp only [ramanujanSumMod_prime_sq hℓ, hne0, hnd, ↓reduceIte]
  have hlift : IsUnit ((v : ZMod ℓ).val : ZMod (ℓ ^ 2)) := by
    have hcop : Nat.Coprime (v : ZMod ℓ).val ℓ := (ZMod.isUnit_iff_coprime _ ℓ).mp (by rw [ZMod.natCast_zmod_val]; exact v.isUnit)
    exact (ZMod.isUnit_iff_coprime _ (ℓ ^ 2)).mpr (hcop.pow_right 2)
  refine hfiber_zero hlift.unit ?_
  apply Units.ext
  rw [hred_val, hlift.unit_spec, map_natCast, ZMod.natCast_zmod_val]

/-! ## Concrete Non-Vacuity Witness (`M = 11, N = 13, ℓ = 3, 5`) -/

/-- Non-vacuity witness: `A_{11, 13}(0; 3) = 4`, `A_{11, 13}(0; 9) = 0`,
`A_{11, 13}(0; 5) = 6`, `A_{11, 13}(0; 25) = 0`. -/
example :
    nearDiagKernelA0 11 13 3 = 4 ∧
    nearDiagKernelA0 11 13 (3 ^ 2) = 0 ∧
    nearDiagKernelA0 11 13 5 = 6 ∧
    nearDiagKernelA0 11 13 (5 ^ 2) = 0 :=
  ⟨by rw [nearDiagKernelA0_prime_eq (by decide) (by decide) (by decide) (by decide)]; norm_num,
   nearDiagKernelA0_prime_sq_eq_zero (by decide) (by decide) (by decide) (by decide),
   by rw [nearDiagKernelA0_prime_eq (by decide) (by decide) (by decide) (by decide)]; norm_num,
   nearDiagKernelA0_prime_sq_eq_zero (by decide) (by decide) (by decide) (by decide)⟩

end

end Gamma1Density
