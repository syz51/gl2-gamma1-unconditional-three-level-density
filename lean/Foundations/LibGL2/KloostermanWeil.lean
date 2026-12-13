/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-GL2` :
Pure-Mathlib prime-power Salié bound (`e ≥ 2`, all primes including `p = 2`), named non-vacuous
external-hypothesis prime-modulus Weil input `WeilKloostermanPrimeInput` (with concrete verified small-`p`
witnesses `p = 2, 3, 5`), and unconditional derivation of the full composite Weil Kloosterman bound
`‖S(m, n; c)‖ ≤ τ(c) · √(gcd(m, n, c)) · √c`.
-/
import Foundations.LibGL2.KloostermanSalie
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.NumberTheory.Divisors

set_option autoImplicit false

namespace Foundations.LibGL2

open Complex Finset
open scoped Real ComplexConjugate BigOperators

/-! ## 3. Pure-Mathlib Elementary Salié Bound (`e ≥ 2`) -/

/-- **Pure-Mathlib Elementary Salié Bound (`e ≥ 2`, `p ∤ gcd(m, n)`):**
For EVERY prime `p` (including `p = 2`), every `e ≥ 2`, and `(m, n)` not both divisible by `p`:
`‖S(m, n; p^e)‖ ≤ (e + 1) * √(p^e)`. -/
theorem norm_kloostermanSum_prime_pow_coprime_le {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e)
    {m n : ℤ} (hcop : ¬ (p : ℤ) ∣ m ∨ ¬ (p : ℤ) ∣ n) :
    ‖kloostermanSum m n (p ^ e)‖ ≤ ((e + 1 : ℕ) : ℝ) * Real.sqrt ((p ^ e : ℕ) : ℝ) := by
  wlog hn : ¬ (p : ℤ) ∣ n generalizing m n
  · rw [kloostermanSum_symm]; exact this hcop.symm (hcop.resolve_right hn)
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have hn_unit : ∀ j : ℕ, 1 ≤ j → IsUnit (n : ZMod (p ^ j)) := by
    intro j hj
    have hcop_np : Nat.Coprime n.natAbs p :=
      (hp.coprime_iff_not_dvd.mpr fun h => hn (Int.ofNat_dvd_left.mpr h)).symm
    have hu_abs : IsUnit ((n.natAbs : ℕ) : ZMod (p ^ j)) :=
      (ZMod.isUnit_iff_coprime _ _).mpr (hcop_np.pow_right j)
    rcases Int.natAbs_eq n with hpos | hneg
    · rw [hpos]; simpa using hu_abs
    · have : (n : ZMod (p ^ j)) = -((n.natAbs : ℕ) : ZMod (p ^ j)) := by
        simpa using congrArg (Int.cast (R := ZMod (p ^ j))) hneg
      rw [this]; exact hu_abs.neg
  rcases Nat.even_or_odd e with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · -- Even `e = j + j = 2j` (`j ≥ 1`).
    have hj : 1 ≤ j := by omega
    have : NeZero (p ^ j) := ⟨pow_ne_zero j hp.ne_zero⟩
    rw [kloostermanSum_prime_pow_hensel hp hj le_rfl m n, norm_mul, norm_pow, Complex.norm_natCast]
    have hfilt_eq : (Finset.univ.filter fun u : (ZMod (p ^ j))ˣ =>
          (n : ZMod (p ^ j)) * (ZMod.castHom (Nat.pow_dvd_pow p le_rfl) (ZMod (p ^ j)) u) ^ 2 =
            (m : ZMod (p ^ j))) =
        Finset.univ.filter fun u : (ZMod (p ^ j))ˣ =>
          (u : ZMod (p ^ j)) ^ 2 = (hn_unit j hj).unit⁻¹ * (m : ZMod (p ^ j)) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZMod.castHom_self, RingHom.id_apply]
      constructor
      · intro h
        have h1 := congrArg (fun x => (((hn_unit j hj).unit⁻¹ : (ZMod (p ^ j))ˣ) : ZMod (p ^ j)) * x) h
        have hinv : (((hn_unit j hj).unit⁻¹ : (ZMod (p ^ j))ˣ) : ZMod (p ^ j)) * (n : ZMod (p ^ j)) = 1 :=
          (hn_unit j hj).val_inv_mul
        simpa [← mul_assoc, hinv] using h1
      · intro h
        have h1 := congrArg (fun x => (n : ZMod (p ^ j)) * x) h
        have hmul : (n : ZMod (p ^ j)) * (((hn_unit j hj).unit⁻¹ : (ZMod (p ^ j))ˣ) : ZMod (p ^ j)) = 1 :=
          (hn_unit j hj).mul_val_inv
        simpa [← mul_assoc, hmul] using h1
    have hsum_le : ∀ g : (ZMod (p ^ j))ˣ → ZMod (p ^ (j + j)),
        ‖∑ u ∈ Finset.univ.filter (fun u : (ZMod (p ^ j))ˣ =>
          (n : ZMod (p ^ j)) * (ZMod.castHom (Nat.pow_dvd_pow p le_rfl) (ZMod (p ^ j)) u) ^ 2 =
            (m : ZMod (p ^ j))), addCharMod (p ^ (j + j)) (g u)‖ ≤
        ((Finset.univ.filter fun u : (ZMod (p ^ j))ˣ =>
          (u : ZMod (p ^ j)) ^ 2 = (hn_unit j hj).unit⁻¹ * (m : ZMod (p ^ j))).card : ℝ) := by
      intro g
      rw [hfilt_eq]
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      calc ∑ u ∈ _, ‖addCharMod (p ^ (j + j)) (g u)‖ = ∑ _u ∈ _, (1 : ℝ) :=
            Finset.sum_congr rfl fun _ _ => norm_addCharMod _ _
        _ = ((Finset.univ.filter fun u : (ZMod (p ^ j))ˣ =>
              (u : ZMod (p ^ j)) ^ 2 = (hn_unit j hj).unit⁻¹ * (m : ZMod (p ^ j))).card : ℝ) := by
            simp
    have hsqrt : Real.sqrt ((p ^ (j + j) : ℕ) : ℝ) = (p : ℝ) ^ j := by
      rw [pow_add, Nat.cast_mul, Nat.cast_pow, Real.sqrt_mul_self (by positivity)]
    rw [hsqrt]
    have hcard_bound : ((Finset.univ.filter fun u : (ZMod (p ^ j))ˣ =>
          (u : ZMod (p ^ j)) ^ 2 = (hn_unit j hj).unit⁻¹ * (m : ZMod (p ^ j))).card : ℝ) ≤
        ((j + j + 1 : ℕ) : ℝ) := by
      by_cases hp2 : p = 2
      · subst hp2
        rcases eq_or_lt_of_le hj with rfl | hj2
        · have h1 : (Finset.univ.filter fun u : (ZMod (2 ^ 1))ˣ =>
              (u : ZMod (2 ^ 1)) ^ 2 = (hn_unit 1 hj).unit⁻¹ * (m : ZMod (2 ^ 1))).card ≤ 1 := by
            calc _ ≤ Fintype.card (ZMod (2 ^ 1))ˣ := Finset.card_le_univ _
              _ = 1 := by rw [ZMod.card_units_eq_totient]; decide
          exact_mod_cast h1.trans (by omega)
        · exact_mod_cast (card_sq_eq_two_pow_le_four hj _).trans (by omega)
      · exact_mod_cast (card_sq_eq_odd_prime_pow_le_two hp hp2 hj _).trans (by omega)
    calc (p : ℝ) ^ j * ‖∑ u ∈ _, _‖
        ≤ (p : ℝ) ^ j * ((j + j + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left ((hsum_le _).trans hcard_bound) (by positivity)
      _ = ((j + j + 1 : ℕ) : ℝ) * (p : ℝ) ^ j := mul_comm _ _
  · -- Odd `e = 2 * j + 1 = (j + 1) + j` (`j ≥ 1`).
    have hj : 1 ≤ j := by omega
    have : NeZero (p ^ j) := ⟨pow_ne_zero j hp.ne_zero⟩
    have : NeZero (p ^ (j + 1)) := ⟨pow_ne_zero (j + 1) hp.ne_zero⟩
    have h2j1 : 2 * j + 1 = (j + 1) + j := by omega
    rw [h2j1, kloostermanSum_prime_pow_hensel hp hj (Nat.le_succ j) m n, norm_mul, norm_pow,
      Complex.norm_natCast]
    have hdvd_j : p ^ j ∣ p ^ (j + 1) := Nat.pow_dvd_pow p (Nat.le_succ j)
    let proj : (ZMod (p ^ (j + 1)))ˣ →* (ZMod (p ^ j))ˣ :=
      Units.map (ZMod.castHom hdvd_j (ZMod (p ^ j))).toMonoidHom
    by_cases hm : (p : ℤ) ∣ m
    · have hempty : (Finset.univ.filter fun u : (ZMod (p ^ (j + 1)))ˣ =>
          (n : ZMod (p ^ j)) * (ZMod.castHom hdvd_j (ZMod (p ^ j)) u) ^ 2 = (m : ZMod (p ^ j))) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro u _ heq
        have hproj1 := congrArg (ZMod.castHom (dvd_pow_self p (by omega : j ≠ 0)) (ZMod p)) heq
        simp only [map_mul, map_pow, map_intCast] at hproj1
        have hm0 : (m : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hm
        rw [hm0] at hproj1
        have hnu : IsUnit (n : ZMod p) := by
          simpa using (hn_unit j hj).map (ZMod.castHom (dvd_pow_self p (by omega : j ≠ 0)) (ZMod p))
        have huu : IsUnit (ZMod.castHom (dvd_pow_self p (by omega : j ≠ 0)) (ZMod p)
            (ZMod.castHom hdvd_j (ZMod (p ^ j)) u)) := (u.isUnit.map _).map _
        have : Fact p.Prime := ⟨hp⟩
        exact (hnu.mul (huu.pow 2)).ne_zero hproj1
      rw [hempty, Finset.sum_empty, norm_zero, mul_zero]; positivity
    · set S₀ : Finset (ZMod (p ^ j))ˣ := Finset.univ.filter fun u₀ : (ZMod (p ^ j))ˣ =>
        (n : ZMod (p ^ j)) * (u₀ : ZMod (p ^ j)) ^ 2 = (m : ZMod (p ^ j))
      set S₁ : Finset (ZMod (p ^ (j + 1)))ˣ := Finset.univ.filter fun u : (ZMod (p ^ (j + 1)))ˣ =>
        (n : ZMod (p ^ j)) * (ZMod.castHom hdvd_j (ZMod (p ^ j)) u) ^ 2 = (m : ZMod (p ^ j))
      have hmaps : ∀ u ∈ S₁, proj u ∈ S₀ := fun u hu => by
        simp only [S₁, S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact hu
      have hfib_bound : ∀ u₀ ∈ S₀,
          ‖∑ u ∈ S₁.filter (fun u => proj u = u₀),
            addCharMod (p ^ ((j + 1) + j))
              ((m : ZMod (p ^ ((j + 1) + j))) *
                (((ZMod.unitOfCoprime u.val.val
                  ((ZMod.isUnit_iff_coprime _ _).mp (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)
                    |>.coprime_dvd_right (dvd_pow_self p (by omega : j + 1 ≠ 0))
                    |>.pow_right ((j + 1) + j)))⁻¹ : (ZMod (p ^ ((j + 1) + j)))ˣ) :
                  ZMod (p ^ ((j + 1) + j))) +
                (n : ZMod (p ^ ((j + 1) + j))) * (u.val.val : ZMod (p ^ ((j + 1) + j))))‖ ≤
            if p = 2 then (2 : ℝ) else Real.sqrt (p : ℝ) := by
        intro u₀ hu₀
        have hu₀_eq : (n : ZMod (p ^ j)) * (u₀ : ZMod (p ^ j)) ^ 2 = (m : ZMod (p ^ j)) :=
          (Finset.mem_filter.mp hu₀).2
        have hcop_u₀ : Nat.Coprime u₀.val.val p :=
          ((ZMod.isUnit_iff_coprime _ _).mp (by rw [ZMod.natCast_zmod_val]; exact u₀.isUnit)).coprime_dvd_right
            (dvd_pow_self p (by omega : j ≠ 0))
        have : NeZero p := ⟨hp.ne_zero⟩
        have hcop_shift : ∀ t : ZMod p, Nat.Coprime (u₀.val.val + t.val * p ^ j) p := fun t => by
          rw [Nat.coprime_comm]
          have h1 : p ∣ t.val * p ^ j := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _
          obtain ⟨r, hr⟩ := h1
          rw [hr, mul_comm p r, Nat.coprime_add_mul_right_right]
          exact Nat.coprime_comm.mp hcop_u₀
        let mkFib (t : ZMod p) : (ZMod (p ^ (j + 1)))ˣ :=
          ZMod.unitOfCoprime (u₀.val.val + t.val * p ^ j) ((hcop_shift t).pow_right (j + 1))
        have hmkFib_lt : ∀ t : ZMod p, u₀.val.val + t.val * p ^ j < p ^ (j + 1) := fun t => by
          have hu_lt : u₀.val.val < p ^ j := u₀.val.val_lt
          have ht_le : t.val + 1 ≤ p := t.val_lt
          calc u₀.val.val + t.val * p ^ j < p ^ j + t.val * p ^ j := by omega
            _ = (t.val + 1) * p ^ j := by ring
            _ ≤ p * p ^ j := Nat.mul_le_mul_right _ ht_le
            _ = p ^ (j + 1) := by rw [pow_succ, mul_comm]
        have hmkFib_val : ∀ t : ZMod p, (mkFib t).val.val = u₀.val.val + t.val * p ^ j := fun t => by
          change ((u₀.val.val + t.val * p ^ j : ℕ) : ZMod (p ^ (j + 1))).val = _
          exact ZMod.val_natCast_of_lt (hmkFib_lt t)
        have hmkFib_mem : ∀ t : ZMod p, mkFib t ∈ S₁.filter (fun u => proj u = u₀) := fun t => by
          have hproj_t : proj (mkFib t) = u₀ := by
            apply Units.ext
            change ZMod.castHom hdvd_j (ZMod (p ^ j)) ((u₀.val.val + t.val * p ^ j : ℕ) : ZMod (p ^ (j + 1))) = _
            rw [map_natCast]; push_cast
            rw [ZMod.natCast_zmod_val, ← Nat.cast_pow, ZMod.natCast_self, mul_zero, add_zero]
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hproj_t⟩
          rw [show ZMod.castHom hdvd_j (ZMod (p ^ j)) (mkFib t) = (u₀ : ZMod (p ^ j)) from
            congrArg Units.val hproj_t]
          exact hu₀_eq
        have hmkFib_surj : ∀ u ∈ S₁.filter (fun u => proj u = u₀), ∃ t : ZMod p, mkFib t = u := by
          intro u hu
          have hpu : proj u = u₀ := (Finset.mem_filter.mp hu).2
          have hmod : (u.val.val : ZMod (p ^ j)) = (u₀ : ZMod (p ^ j)) := by
            have := congrArg Units.val hpu
            change ZMod.castHom hdvd_j (ZMod (p ^ j)) (u : ZMod (p ^ (j + 1))) = _ at this
            rw [← ZMod.natCast_zmod_val (u : ZMod (p ^ (j + 1))), map_natCast] at this
            exact this
          have hrem : u.val.val % p ^ j = u₀.val.val := by
            have h1 := congrArg ZMod.val hmod
            rwa [ZMod.val_natCast] at h1
          have hdiv_lt : u.val.val / p ^ j < p := by
            have hu_lt : u.val.val < p ^ j * p := lt_of_lt_of_eq u.val.val_lt (pow_succ p j)
            exact (Nat.div_lt_iff_lt_mul (pow_pos hp.pos j)).mpr (by simpa [mul_comm] using hu_lt)
          refine ⟨((u.val.val / p ^ j : ℕ) : ZMod p), Units.ext ?_⟩
          apply ZMod.val_injective (p ^ (j + 1))
          rw [hmkFib_val, ZMod.val_natCast_of_lt hdiv_lt, ← hrem]
          exact Nat.mod_add_div' u.val.val (p ^ j)
        have hsum_eq : (∑ u ∈ S₁.filter (fun u => proj u = u₀),
            addCharMod (p ^ ((j + 1) + j))
              ((m : ZMod (p ^ ((j + 1) + j))) *
                (((ZMod.unitOfCoprime u.val.val
                  ((ZMod.isUnit_iff_coprime _ _).mp (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)
                    |>.coprime_dvd_right (dvd_pow_self p (by omega : j + 1 ≠ 0))
                    |>.pow_right ((j + 1) + j)))⁻¹ : (ZMod (p ^ ((j + 1) + j)))ˣ) :
                  ZMod (p ^ ((j + 1) + j))) +
                (n : ZMod (p ^ ((j + 1) + j))) * (u.val.val : ZMod (p ^ ((j + 1) + j))))) =
            ∑ t : ZMod p,
              addCharMod (p ^ ((j + 1) + j))
                ((m : ZMod (p ^ ((j + 1) + j))) *
                  (((ZMod.unitOfCoprime (u₀.val.val + t.val * p ^ j)
                    ((hcop_shift t).pow_right ((j + 1) + j)))⁻¹ :
                    (ZMod (p ^ ((j + 1) + j)))ˣ) : ZMod (p ^ ((j + 1) + j))) +
                  (n : ZMod (p ^ ((j + 1) + j))) *
                    ((u₀.val.val + t.val * p ^ j : ℕ) : ZMod (p ^ ((j + 1) + j)))) := by
          refine (Finset.sum_nbij' (fun t => mkFib t) (fun u => ((u.val.val / p ^ j : ℕ) : ZMod p))
            (fun t _ => hmkFib_mem t) (fun _ _ => Finset.mem_univ _)
            (fun t _ => by
              rw [hmkFib_val, Nat.add_mul_div_right _ _ (pow_pos hp.pos j),
                Nat.div_eq_of_lt u₀.val.val_lt, zero_add, ZMod.natCast_zmod_val])
            (fun u hu => by
              obtain ⟨t, rfl⟩ := hmkFib_surj u hu
              congr 1
              rw [hmkFib_val, Nat.add_mul_div_right _ _ (pow_pos hp.pos j),
                Nat.div_eq_of_lt u₀.val.val_lt, zero_add, ZMod.natCast_zmod_val])
            (fun t _ => by
              congr 2
              · congr 2; apply Units.ext; simp only [hmkFib_val]
              · simp [hmkFib_val])).symm
        rw [hsum_eq]
        by_cases hp2 : p = 2
        · subst hp2
          simp only [↓reduceIte]
          calc ‖∑ t : ZMod 2, addCharMod _ _‖
              ≤ ∑ t : ZMod 2, ‖addCharMod _ _‖ := norm_sum_le _ _
            _ = ∑ _t : ZMod 2, (1 : ℝ) := Finset.sum_congr rfl fun _ _ => norm_addCharMod _ _
            _ = 2 := by simp [ZMod.card]
        · simp only [hp2, ↓reduceIte]
          have : Fact p.Prime := ⟨hp⟩
          let U₀ : (ZMod (p ^ ((j + 1) + j)))ˣ :=
            ZMod.unitOfCoprime u₀.val.val (hcop_u₀.pow_right ((j + 1) + j))
          have h3j : ((p ^ j : ℕ) : ZMod (p ^ ((j + 1) + j))) ^ 3 = 0 := by
            rw [← Nat.cast_pow, ← pow_mul, ZMod.natCast_eq_zero_iff]
            exact Nat.pow_dvd_pow p (by omega)
          have hinv_expand : ∀ t : ZMod p,
              (((ZMod.unitOfCoprime (u₀.val.val + t.val * p ^ j)
                ((hcop_shift t).pow_right ((j + 1) + j)))⁻¹ :
                (ZMod (p ^ ((j + 1) + j)))ˣ) : ZMod (p ^ ((j + 1) + j))) =
              ((U₀⁻¹ : (ZMod (p ^ ((j + 1) + j)))ˣ) : ZMod (p ^ ((j + 1) + j))) -
                ((U₀⁻¹ : (ZMod (p ^ ((j + 1) + j)))ˣ) : ZMod (p ^ ((j + 1) + j))) ^ 2 *
                  (t.val : ZMod (p ^ ((j + 1) + j))) * (p ^ j : ℕ) +
                ((U₀⁻¹ : (ZMod (p ^ ((j + 1) + j)))ˣ) : ZMod (p ^ ((j + 1) + j))) ^ 3 *
                  (t.val : ZMod (p ^ ((j + 1) + j))) ^ 2 *
                  ((p ^ j : ℕ) : ZMod (p ^ ((j + 1) + j))) ^ 2 := by
            intro t
            let ut : (ZMod (p ^ ((j + 1) + j)))ˣ :=
              ZMod.unitOfCoprime (u₀.val.val + t.val * p ^ j) ((hcop_shift t).pow_right ((j + 1) + j))
            apply ut.isUnit.mul_left_cancel
            rw [Units.mul_inv]
            have hut : (ut : ZMod (p ^ ((j + 1) + j))) =
                (U₀ : ZMod (p ^ ((j + 1) + j))) + (t.val : ZMod (p ^ ((j + 1) + j))) * (p ^ j : ℕ) := by
              simp [ut, U₀, ZMod.coe_unitOfCoprime]
            have hU0 : (U₀ : ZMod (p ^ ((j + 1) + j))) *
                ((U₀⁻¹ : (ZMod (p ^ ((j + 1) + j)))ˣ) : ZMod (p ^ ((j + 1) + j))) = 1 := by simp
            rw [hut]
            symm
            calc ((U₀ : ZMod (p ^ ((j + 1) + j))) + (t.val : ZMod (p ^ ((j + 1) + j))) * (p ^ j : ℕ)) *
                  (((U₀⁻¹ : (ZMod (p ^ ((j + 1) + j)))ˣ) : ZMod (p ^ ((j + 1) + j))) -
                    ((U₀⁻¹ : (ZMod (p ^ ((j + 1) + j)))ˣ) : ZMod (p ^ ((j + 1) + j))) ^ 2 *
                      (t.val : ZMod (p ^ ((j + 1) + j))) * (p ^ j : ℕ) +
                    ((U₀⁻¹ : (ZMod (p ^ ((j + 1) + j)))ˣ) : ZMod (p ^ ((j + 1) + j))) ^ 3 *
                      (t.val : ZMod (p ^ ((j + 1) + j))) ^ 2 *
                      ((p ^ j : ℕ) : ZMod (p ^ ((j + 1) + j))) ^ 2)
                = ((U₀ : ZMod (p ^ ((j + 1) + j))) * ((U₀⁻¹ : (ZMod (p ^ ((j + 1) + j)))ˣ) : ZMod (p ^ ((j + 1) + j)))) +
                  (1 - (U₀ : ZMod (p ^ ((j + 1) + j))) * ((U₀⁻¹ : (ZMod (p ^ ((j + 1) + j)))ˣ) : ZMod (p ^ ((j + 1) + j)))) *
                    (((U₀⁻¹ : (ZMod (p ^ ((j + 1) + j)))ˣ) : ZMod (p ^ ((j + 1) + j))) * (t.val : ZMod (p ^ ((j + 1) + j))) * (p ^ j : ℕ)) -
                  (1 - (U₀ : ZMod (p ^ ((j + 1) + j))) * ((U₀⁻¹ : (ZMod (p ^ ((j + 1) + j)))ˣ) : ZMod (p ^ ((j + 1) + j)))) *
                    (((U₀⁻¹ : (ZMod (p ^ ((j + 1) + j)))ˣ) : ZMod (p ^ ((j + 1) + j))) ^ 2 * (t.val : ZMod (p ^ ((j + 1) + j))) ^ 2 * ((p ^ j : ℕ) : ZMod (p ^ ((j + 1) + j))) ^ 2) +
                  ((U₀⁻¹ : (ZMod (p ^ ((j + 1) + j)))ˣ) : ZMod (p ^ ((j + 1) + j))) ^ 3 *
                    (t.val : ZMod (p ^ ((j + 1) + j))) ^ 3 * ((p ^ j : ℕ) : ZMod (p ^ ((j + 1) + j))) ^ 3 := by ring
              _ = 1 := by rw [hU0, h3j]; ring
          let inv0Z : ℤ := ((U₀⁻¹ : (ZMod (p ^ ((j + 1) + j)))ˣ).val.val : ℤ)
          have hlin_dvd : ((p ^ j : ℕ) : ℤ) ∣ (n - m * inv0Z ^ 2) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            have hinv0_mod : (inv0Z : ZMod (p ^ j)) * (u₀ : ZMod (p ^ j)) = 1 := by
              have h1 : (((U₀⁻¹ : (ZMod (p ^ ((j + 1) + j)))ˣ) : ZMod (p ^ ((j + 1) + j))) *
                  (U₀ : ZMod (p ^ ((j + 1) + j)))) = 1 := by simp
              have h2 := congrArg (ZMod.castHom (Nat.pow_dvd_pow p (by omega : j ≤ (j + 1) + j))
                (ZMod (p ^ j))) h1
              rw [map_mul, map_one] at h2
              have hL : ZMod.castHom (Nat.pow_dvd_pow p (by omega : j ≤ (j + 1) + j)) (ZMod (p ^ j))
                  (((U₀⁻¹ : (ZMod (p ^ ((j + 1) + j)))ˣ) : ZMod (p ^ ((j + 1) + j)))) =
                  (inv0Z : ZMod (p ^ j)) := by
                conv_lhs => rw [← ZMod.natCast_zmod_val
                  (((U₀⁻¹ : (ZMod (p ^ ((j + 1) + j)))ˣ) : ZMod (p ^ ((j + 1) + j)))), map_natCast]
                simp [inv0Z]
              have hR : ZMod.castHom (Nat.pow_dvd_pow p (by omega : j ≤ (j + 1) + j)) (ZMod (p ^ j))
                  (U₀ : ZMod (p ^ ((j + 1) + j))) = (u₀ : ZMod (p ^ j)) := by
                simp [U₀, ZMod.coe_unitOfCoprime]
              rwa [hL, hR] at h2
            have hu_sq_inv : (n : ZMod (p ^ j)) - (m : ZMod (p ^ j)) * (inv0Z : ZMod (p ^ j)) ^ 2 = 0 := by
              calc (n : ZMod (p ^ j)) - (m : ZMod (p ^ j)) * (inv0Z : ZMod (p ^ j)) ^ 2
                  = (n : ZMod (p ^ j)) - ((n : ZMod (p ^ j)) * (u₀ : ZMod (p ^ j)) ^ 2) *
                      (inv0Z : ZMod (p ^ j)) ^ 2 := by rw [hu₀_eq]
                _ = (n : ZMod (p ^ j)) - (n : ZMod (p ^ j)) *
                      ((inv0Z : ZMod (p ^ j)) * (u₀ : ZMod (p ^ j))) ^ 2 := by ring
                _ = 0 := by rw [hinv0_mod]; ring
            simpa using hu_sq_inv
          obtain ⟨B, hB⟩ := hlin_dvd
          let c₀ : ZMod (p ^ ((j + 1) + j)) :=
            (m : ZMod (p ^ ((j + 1) + j))) * ((U₀⁻¹ : (ZMod (p ^ ((j + 1) + j)))ˣ) : ZMod (p ^ ((j + 1) + j))) +
              (n : ZMod (p ^ ((j + 1) + j))) * (u₀.val.val : ZMod (p ^ ((j + 1) + j)))
          let qa : ZMod p := (m : ZMod p) * (inv0Z : ZMod p) ^ 3
          let qb : ZMod p := (B : ZMod p)
          have hterm_quad : ∀ t : ZMod p,
              addCharMod (p ^ ((j + 1) + j))
                ((m : ZMod (p ^ ((j + 1) + j))) *
                  (((ZMod.unitOfCoprime (u₀.val.val + t.val * p ^ j)
                    ((hcop_shift t).pow_right ((j + 1) + j)))⁻¹ :
                    (ZMod (p ^ ((j + 1) + j)))ˣ) : ZMod (p ^ ((j + 1) + j))) +
                  (n : ZMod (p ^ ((j + 1) + j))) *
                    ((u₀.val.val + t.val * p ^ j : ℕ) : ZMod (p ^ ((j + 1) + j)))) =
              addCharMod (p ^ ((j + 1) + j)) c₀ * addCharMod p (qa * t ^ 2 + qb * t) := by
            intro t
            rw [hinv_expand t]
            have harg : (m : ZMod (p ^ ((j + 1) + j))) *
                  (((U₀⁻¹ : (ZMod (p ^ ((j + 1) + j)))ˣ) : ZMod (p ^ ((j + 1) + j))) -
                    ((U₀⁻¹ : (ZMod (p ^ ((j + 1) + j)))ˣ) : ZMod (p ^ ((j + 1) + j))) ^ 2 *
                      (t.val : ZMod (p ^ ((j + 1) + j))) * (p ^ j : ℕ) +
                    ((U₀⁻¹ : (ZMod (p ^ ((j + 1) + j)))ˣ) : ZMod (p ^ ((j + 1) + j))) ^ 3 *
                      (t.val : ZMod (p ^ ((j + 1) + j))) ^ 2 *
                      ((p ^ j : ℕ) : ZMod (p ^ ((j + 1) + j))) ^ 2) +
                  (n : ZMod (p ^ ((j + 1) + j))) *
                    ((u₀.val.val + t.val * p ^ j : ℕ) : ZMod (p ^ ((j + 1) + j))) =
                c₀ + ((((p ^ (2 * j) : ℕ) : ℤ) * (m * inv0Z ^ 3 * (t.val : ℤ) ^ 2 + B * (t.val : ℤ)) : ℤ) :
                  ZMod (p ^ ((j + 1) + j))) := by
              have hinv0_cast : (inv0Z : ZMod (p ^ ((j + 1) + j))) =
                  ((U₀⁻¹ : (ZMod (p ^ ((j + 1) + j)))ˣ) : ZMod (p ^ ((j + 1) + j))) := by simp [inv0Z]
              have hB_cast : (n : ZMod (p ^ ((j + 1) + j))) -
                  (m : ZMod (p ^ ((j + 1) + j))) * (inv0Z : ZMod (p ^ ((j + 1) + j))) ^ 2 =
                  ((p ^ j : ℕ) : ZMod (p ^ ((j + 1) + j))) * (B : ZMod (p ^ ((j + 1) + j))) := by
                simpa using congrArg (Int.cast (R := ZMod (p ^ ((j + 1) + j)))) hB
              have hp2j : ((p ^ (2 * j) : ℕ) : ZMod (p ^ ((j + 1) + j))) =
                  ((p ^ j : ℕ) : ZMod (p ^ ((j + 1) + j))) ^ 2 := by
                rw [← Nat.cast_pow, ← pow_mul, mul_comm]
              simp only [c₀, Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_natCast,
                Nat.cast_add, Nat.cast_mul, hp2j, ← hinv0_cast]
              linear_combination (t.val : ZMod (p ^ ((j + 1) + j))) *
                ((p ^ j : ℕ) : ZMod (p ^ ((j + 1) + j))) * hB_cast
            rw [harg, addCharMod_add]
            congr 1
            have hpow_eq : p ^ ((j + 1) + j) = p ^ (2 * j) * p := by rw [← pow_succ]; congr 1; omega
            rw [hpow_eq]
            have hcancel := addCharMod_mul_left_cancel (pow_ne_zero (2 * j) hp.ne_zero) hp.ne_zero
              (m * inv0Z ^ 3 * (t.val : ℤ) ^ 2 + B * (t.val : ℤ))
            simpa [qa, qb, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
              ZMod.natCast_zmod_val] using hcancel
          simp_rw [hterm_quad, ← Finset.mul_sum, norm_mul, norm_addCharMod, one_mul]
          have hqa_ne : qa ≠ 0 := by
            have hm_ne : (m : ZMod p) ≠ 0 := fun h => hm ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
            have hinv_ne : (inv0Z : ZMod p) ≠ 0 := by
              intro h0
              have h1 : (((U₀⁻¹ : (ZMod (p ^ ((j + 1) + j)))ˣ) : ZMod (p ^ ((j + 1) + j))) *
                  (U₀ : ZMod (p ^ ((j + 1) + j)))) = 1 := by simp
              have h2 := congrArg (ZMod.castHom (dvd_pow_self p (by omega : (j + 1) + j ≠ 0))
                (ZMod p)) h1
              rw [map_mul, map_one] at h2
              have hL : ZMod.castHom (dvd_pow_self p (by omega : (j + 1) + j ≠ 0)) (ZMod p)
                  (((U₀⁻¹ : (ZMod (p ^ ((j + 1) + j)))ˣ) : ZMod (p ^ ((j + 1) + j)))) =
                  (inv0Z : ZMod p) := by
                conv_lhs => rw [← ZMod.natCast_zmod_val
                  (((U₀⁻¹ : (ZMod (p ^ ((j + 1) + j)))ˣ) : ZMod (p ^ ((j + 1) + j)))), map_natCast]
                simp [inv0Z]
              rw [hL, h0, zero_mul] at h2
              exact zero_ne_one h2
            exact mul_ne_zero hm_ne (pow_ne_zero 3 hinv_ne)
          have hsq := norm_quadGaussSum_sq hp hp2 hqa_ne (b := qb)
          rw [← Real.sqrt_sq (norm_nonneg _), hsq]
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have htri := (norm_sum_le S₀ _).trans
        ((Finset.sum_le_sum fun u₀ hu₀ => hfib_bound u₀ hu₀).trans
          (le_of_eq (by rw [Finset.sum_const, nsmul_eq_mul])))
      have hS₀_eq : S₀ = Finset.univ.filter fun u₀ : (ZMod (p ^ j))ˣ =>
          (u₀ : ZMod (p ^ j)) ^ 2 = (hn_unit j hj).unit⁻¹ * (m : ZMod (p ^ j)) := by
        ext u₀
        simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h
          have h1 := congrArg (fun x => (((hn_unit j hj).unit⁻¹ : (ZMod (p ^ j))ˣ) : ZMod (p ^ j)) * x) h
          have hinv := (hn_unit j hj).val_inv_mul
          simpa [← mul_assoc, hinv] using h1
        · intro h
          have h1 := congrArg (fun x => (n : ZMod (p ^ j)) * x) h
          have hmul := (hn_unit j hj).mul_val_inv
          simpa [← mul_assoc, hmul] using h1
      have hsqrt_odd : Real.sqrt ((p ^ ((j + 1) + j) : ℕ) : ℝ) = (p : ℝ) ^ j * Real.sqrt (p : ℝ) := by
        have hpow : ((p ^ ((j + 1) + j) : ℕ) : ℝ) = ((p : ℝ) ^ j) ^ 2 * (p : ℝ) := by
          push_cast; rw [← pow_mul, ← pow_succ]; congr 1; omega
        rw [hpow, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      rw [hsqrt_odd]
      by_cases hp2 : p = 2
      · subst hp2
        simp only [↓reduceIte] at htri
        have hcard_mul : (S₀.card : ℝ) * 2 ≤ (((j + 1 + j) + 1 : ℕ) : ℝ) * Real.sqrt 2 := by
          have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
            rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
          rcases eq_or_lt_of_le hj with rfl | hj2
          · have h1 : S₀.card ≤ 1 := by
              calc S₀.card ≤ Fintype.card (ZMod (2 ^ 1))ˣ := Finset.card_le_univ _
                _ = 1 := by rw [ZMod.card_units_eq_totient]; decide
            have h1R : (S₀.card : ℝ) ≤ 1 := by exact_mod_cast h1
            push_cast; nlinarith
          · rcases eq_or_lt_of_le (show 2 ≤ j by omega) with rfl | hj3
            · have h2 : S₀.card ≤ 2 := by
                calc S₀.card ≤ Fintype.card (ZMod (2 ^ 2))ˣ := Finset.card_le_univ _
                  _ = 2 := by rw [ZMod.card_units_eq_totient]; decide
              have h2R : (S₀.card : ℝ) ≤ 2 := by exact_mod_cast h2
              push_cast; nlinarith
            · have h4 : S₀.card ≤ 4 := by rw [hS₀_eq]; exact card_sq_eq_two_pow_le_four hj _
              have h4R : (S₀.card : ℝ) ≤ 4 := by exact_mod_cast h4
              have hjR : (8 : ℝ) ≤ (((j + 1 + j) + 1 : ℕ) : ℝ) := by
                exact_mod_cast (show 8 ≤ j + 1 + j + 1 by omega)
              nlinarith
        calc (2 : ℝ) ^ j * ‖∑ u₀ ∈ S₀, _‖
            ≤ (2 : ℝ) ^ j * ((S₀.card : ℝ) * 2) := mul_le_mul_of_nonneg_left htri (by positivity)
          _ ≤ (2 : ℝ) ^ j * ((((j + 1 + j) + 1 : ℕ) : ℝ) * Real.sqrt 2) :=
              mul_le_mul_of_nonneg_left hcard_mul (by positivity)
          _ = (((j + 1 + j) + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ j * Real.sqrt 2) := by ring
      · simp only [hp2, ↓reduceIte] at htri
        have h2 : S₀.card ≤ 2 := by rw [hS₀_eq]; exact card_sq_eq_odd_prime_pow_le_two hp hp2 hj _
        have h2R : (S₀.card : ℝ) ≤ (((j + 1 + j) + 1 : ℕ) : ℝ) := by
          exact_mod_cast h2.trans (by omega)
        calc (p : ℝ) ^ j * ‖∑ u₀ ∈ S₀, _‖
            ≤ (p : ℝ) ^ j * ((S₀.card : ℝ) * Real.sqrt (p : ℝ)) :=
              mul_le_mul_of_nonneg_left htri (by positivity)
          _ ≤ (p : ℝ) ^ j * ((((j + 1 + j) + 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ)) := by gcongr
          _ = (((j + 1 + j) + 1 : ℕ) : ℝ) * ((p : ℝ) ^ j * Real.sqrt (p : ℝ)) := by ring

/-! ## 4. Typed external-hypothesis Prime-Modulus Weil Input & Full Composite Weil Bound -/

/-- **Typed external-hypothesis Hypothesis for Weil's Kloosterman Bound at Prime Moduli (1948):**
Packages the deep algebraic-geometry / Stepanov–Bombieri prime-modulus bound
`‖S(m, n; p)‖ ≤ 2 √p` whenever `p` is prime and `p ∤ gcd(m, n)`.
All prime powers `p^e` (`e ≥ 2`) and all composite moduli `c` are proved unconditionally in pure
Mathlib from this single prime-modulus input (`weil_kloosterman_bound`). -/
structure WeilKloostermanPrimeInput : Prop where
  bound : ∀ (p : ℕ), p.Prime → ∀ (m n : ℤ),
    (¬ (p : ℤ) ∣ m ∨ ¬ (p : ℤ) ∣ n) →
      ‖kloostermanSum m n p‖ ≤ 2 * Real.sqrt (p : ℝ)

/-- Prime-power Weil bound for ALL `e ≥ 1` and ALL `m, n ∈ ℤ`. -/
theorem weil_kloosterman_prime_pow (hW : WeilKloostermanPrimeInput) {p e : ℕ} (hp : p.Prime)
    (he : 1 ≤ e) (m n : ℤ) :
    ‖kloostermanSum m n (p ^ e)‖ ≤
      ((e + 1 : ℕ) : ℝ) * Real.sqrt (Nat.gcd m.natAbs (Nat.gcd n.natAbs (p ^ e)) : ℝ) *
        Real.sqrt ((p ^ e : ℕ) : ℝ) := by
  induction e, he using Nat.le_induction generalizing m n with
  | base =>
    simp only [pow_one]
    by_cases hboth : (p : ℤ) ∣ m ∧ (p : ℤ) ∣ n
    · have hgcd : Nat.gcd m.natAbs (Nat.gcd n.natAbs p) = p := by
        rw [Nat.gcd_eq_right (Int.ofNat_dvd_left.mp hboth.2)]
        exact Nat.gcd_eq_right (Int.ofNat_dvd_left.mp hboth.1)
      rw [hgcd, mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg p)]
      calc ‖kloostermanSum m n p‖
          ≤ (Nat.totient p : ℝ) := norm_kloostermanSum_le_totient m n p
        _ ≤ (p : ℝ) := by exact_mod_cast Nat.totient_le p
        _ ≤ ((1 + 1 : ℕ) : ℝ) * (p : ℝ) := by norm_num; linarith [Nat.cast_nonneg (α := ℝ) p]
    · have hcop : ¬ (p : ℤ) ∣ m ∨ ¬ (p : ℤ) ∣ n := not_and_or.mp hboth
      have hgcd_ge : (1 : ℝ) ≤ Real.sqrt (Nat.gcd m.natAbs (Nat.gcd n.natAbs p) : ℝ) := by
        have hpos : 1 ≤ Nat.gcd m.natAbs (Nat.gcd n.natAbs p) :=
          Nat.pos_of_ne_zero (by intro h; simp [Nat.gcd_eq_zero_iff, hp.ne_zero] at h)
        rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hpos
      calc ‖kloostermanSum m n p‖
          ≤ 2 * Real.sqrt (p : ℝ) := hW.bound p hp m n hcop
        _ = ((1 + 1 : ℕ) : ℝ) * 1 * Real.sqrt (p : ℝ) := by norm_num
        _ ≤ ((1 + 1 : ℕ) : ℝ) * Real.sqrt (Nat.gcd m.natAbs (Nat.gcd n.natAbs p) : ℝ) *
              Real.sqrt (p : ℝ) := by gcongr
  | succ k hk ih =>
    by_cases hboth : (p : ℤ) ∣ m ∧ (p : ℤ) ∣ n
    · rw [kloostermanSum_prime_pow_dvd hp (by omega) hboth.1 hboth.2, norm_mul,
        Complex.norm_natCast, Nat.add_sub_cancel]
      have hih := ih (m / p) (n / p)
      have hgcd_eq : Nat.gcd m.natAbs (Nat.gcd n.natAbs (p ^ (k + 1))) =
          p * Nat.gcd (m / p).natAbs (Nat.gcd (n / p).natAbs (p ^ k)) := by
        obtain ⟨m', rfl⟩ := hboth.1
        obtain ⟨n', rfl⟩ := hboth.2
        rw [Int.mul_ediv_cancel_left _ (by exact_mod_cast hp.ne_zero),
          Int.mul_ediv_cancel_left _ (by exact_mod_cast hp.ne_zero),
          Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast,
          pow_succ, mul_comm (p ^ k) p, Nat.gcd_mul_left, Nat.gcd_mul_left]
      rw [hgcd_eq, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg p),
        pow_succ, Nat.cast_mul, Real.sqrt_mul (by positivity)]
      have hsqrt_p : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg p)
      have hmono : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (k + 1)
      calc (p : ℝ) * ‖kloostermanSum (m / p) (n / p) (p ^ k)‖
          ≤ (p : ℝ) * (((k + 1 : ℕ) : ℝ) *
              Real.sqrt (Nat.gcd (m / p).natAbs (Nat.gcd (n / p).natAbs (p ^ k)) : ℝ) *
              Real.sqrt ((p ^ k : ℕ) : ℝ)) := by gcongr
        _ = ((k + 1 : ℕ) : ℝ) *
              (Real.sqrt (p : ℝ) * Real.sqrt (Nat.gcd (m / p).natAbs (Nat.gcd (n / p).natAbs (p ^ k)) : ℝ)) *
              (Real.sqrt ((p ^ k : ℕ) : ℝ) * Real.sqrt (p : ℝ)) := by
            conv_lhs => rw [← hsqrt_p]
            ring
        _ ≤ ((k + 1 + 1 : ℕ) : ℝ) *
              (Real.sqrt (p : ℝ) * Real.sqrt (Nat.gcd (m / p).natAbs (Nat.gcd (n / p).natAbs (p ^ k)) : ℝ)) *
              (Real.sqrt ((p ^ k : ℕ) : ℝ) * Real.sqrt (p : ℝ)) := by gcongr
    · have hcop : ¬ (p : ℤ) ∣ m ∨ ¬ (p : ℤ) ∣ n := not_and_or.mp hboth
      have hgcd_ge : (1 : ℝ) ≤ Real.sqrt (Nat.gcd m.natAbs (Nat.gcd n.natAbs (p ^ (k + 1))) : ℝ) := by
        have hpos : 1 ≤ Nat.gcd m.natAbs (Nat.gcd n.natAbs (p ^ (k + 1))) :=
          Nat.pos_of_ne_zero (by intro h; simp [Nat.gcd_eq_zero_iff, hp.ne_zero] at h)
        rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hpos
      calc ‖kloostermanSum m n (p ^ (k + 1))‖
          ≤ ((k + 1 + 1 : ℕ) : ℝ) * Real.sqrt ((p ^ (k + 1) : ℕ) : ℝ) :=
            norm_kloostermanSum_prime_pow_coprime_le hp (by omega) hcop
        _ = ((k + 1 + 1 : ℕ) : ℝ) * 1 * Real.sqrt ((p ^ (k + 1) : ℕ) : ℝ) := by ring
        _ ≤ ((k + 1 + 1 : ℕ) : ℝ) *
              Real.sqrt (Nat.gcd m.natAbs (Nat.gcd n.natAbs (p ^ (k + 1))) : ℝ) *
              Real.sqrt ((p ^ (k + 1) : ℕ) : ℝ) := by gcongr

/-- **Full Composite-Modulus Weil Kloosterman Bound:**
Unconditionally derived from `WeilKloostermanPrimeInput` + pure-Mathlib prime-power Salié bound +
twisted CRT multiplicativity:
`‖S(m, n; c)‖ ≤ τ(c) · √(gcd(m, n, c)) · √c` for EVERY `c ≥ 1` and `m, n ∈ ℤ`. -/
theorem weil_kloosterman_bound (hW : WeilKloostermanPrimeInput)
    (m n : ℤ) {c : ℕ} (hc : c ≠ 0) :
    ‖kloostermanSum m n c‖ ≤
      ((Nat.divisors c).card : ℝ) * Real.sqrt (Nat.gcd m.natAbs (Nat.gcd n.natAbs c) : ℝ) *
        Real.sqrt (c : ℝ) := by
  induction c using Nat.recOnPosPrimePosCoprime generalizing m n with
  | zero => exact absurd rfl hc
  | one => rw [kloostermanSum_one, norm_one]; simp
  | prime_pow p e hp he =>
    have hdiv : (Nat.divisors (p ^ e)).card = e + 1 := by
      rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
    rw [hdiv]
    exact weil_kloosterman_prime_pow hW hp he m n
  | coprime a b ha hb hcop iha ihb =>
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    have : NeZero a := ⟨ha0⟩
    have : NeZero b := ⟨hb0⟩
    have hbu : IsUnit (b : ZMod a) := (ZMod.isUnit_iff_coprime b a).mpr hcop.symm
    have hau : IsUnit (a : ZMod b) := (ZMod.isUnit_iff_coprime a b).mpr hcop
    let u₁ : ℤ := (hbu.unit⁻¹.val.val : ℤ)
    let u₂ : ℤ := (hau.unit⁻¹.val.val : ℤ)
    have hu₁ : ((b : ℤ) * u₁ : ZMod a) = 1 := by
      simp only [u₁, Int.cast_natCast, ZMod.natCast_zmod_val]; exact hbu.mul_val_inv
    have hu₂ : ((a : ℤ) * u₂ : ZMod b) = 1 := by
      simp only [u₂, Int.cast_natCast, ZMod.natCast_zmod_val]; exact hau.mul_val_inv
    rw [kloostermanSum_mul_coprime ha0 hb0 hcop m n u₁ u₂ hu₁ hu₂, norm_mul]
    have hcop_u₁ : Nat.Coprime u₁.natAbs a := by
      rw [← ZMod.isUnit_iff_coprime]
      change IsUnit ((hbu.unit⁻¹.val.val : ℕ) : ZMod a)
      rw [ZMod.natCast_zmod_val]; exact hbu.unit⁻¹.isUnit
    have hcop_u₂ : Nat.Coprime u₂.natAbs b := by
      rw [← ZMod.isUnit_iff_coprime]
      change IsUnit ((hau.unit⁻¹.val.val : ℕ) : ZMod b)
      rw [ZMod.natCast_zmod_val]; exact hau.unit⁻¹.isUnit
    have hgcd_cancel : ∀ {k u d : ℕ}, Nat.Coprime u d → Nat.gcd (k * u) d = Nat.gcd k d := by
      intro k u d hcd
      exact hcd.gcd_mul_right_cancel k
    have hgcd_u₁ : Nat.gcd (m * u₁).natAbs (Nat.gcd (n * u₁).natAbs a) =
        Nat.gcd m.natAbs (Nat.gcd n.natAbs a) := by
      rw [Int.natAbs_mul, Int.natAbs_mul, hgcd_cancel hcop_u₁,
        hgcd_cancel (hcop_u₁.coprime_dvd_right (Nat.gcd_dvd_right _ _))]
    have hgcd_u₂ : Nat.gcd (m * u₂).natAbs (Nat.gcd (n * u₂).natAbs b) =
        Nat.gcd m.natAbs (Nat.gcd n.natAbs b) := by
      rw [Int.natAbs_mul, Int.natAbs_mul, hgcd_cancel hcop_u₂,
        hgcd_cancel (hcop_u₂.coprime_dvd_right (Nat.gcd_dvd_right _ _))]
    have hgcd_mul : Nat.gcd m.natAbs (Nat.gcd n.natAbs (a * b)) =
        Nat.gcd m.natAbs (Nat.gcd n.natAbs a) * Nat.gcd m.natAbs (Nat.gcd n.natAbs b) := by
      have hg : ∀ k : ℕ, Nat.gcd k (a * b) = Nat.gcd k a * Nat.gcd k b := fun k => hcop.gcd_mul k
      have hg_cop : Nat.Coprime (Nat.gcd n.natAbs a) (Nat.gcd n.natAbs b) :=
        (hcop.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right (Nat.gcd_dvd_right _ _)
      rw [hg n.natAbs, hg_cop.gcd_mul]
    have hdiv_mul : (Nat.divisors (a * b)).card = (Nat.divisors a).card * (Nat.divisors b).card := by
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
          have hy : y₁ = y₂ := Nat.eq_of_mul_eq_mul_left
            (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero ha0 h₁.1.1)) heq
          exact Prod.ext rfl hy
        · intro d hd
          rw [Nat.mem_divisors] at hd
          refine ⟨(Nat.gcd d a, Nat.gcd d b), ?_, ?_⟩
          · simp only [Finset.mem_product, Nat.mem_divisors]
            exact ⟨⟨Nat.gcd_dvd_right d a, ha0⟩, ⟨Nat.gcd_dvd_right d b, hb0⟩⟩
          · rw [← hcop.gcd_mul d]
            exact Nat.gcd_eq_left hd.1
      rw [← hbij, Finset.card_product]
    have ha_bd := iha (m * u₁) (n * u₁) ha0
    have hb_bd := ihb (m * u₂) (n * u₂) hb0
    rw [hgcd_u₁] at ha_bd
    rw [hgcd_u₂] at hb_bd
    calc ‖kloostermanSum (m * u₁) (n * u₁) a‖ * ‖kloostermanSum (m * u₂) (n * u₂) b‖
        ≤ (((Nat.divisors a).card : ℝ) * Real.sqrt (Nat.gcd m.natAbs (Nat.gcd n.natAbs a) : ℝ) *
            Real.sqrt (a : ℝ)) *
          (((Nat.divisors b).card : ℝ) * Real.sqrt (Nat.gcd m.natAbs (Nat.gcd n.natAbs b) : ℝ) *
            Real.sqrt (b : ℝ)) :=
          mul_le_mul ha_bd hb_bd (norm_nonneg _) (by positivity)
      _ = ((Nat.divisors (a * b)).card : ℝ) *
            Real.sqrt (Nat.gcd m.natAbs (Nat.gcd n.natAbs (a * b)) : ℝ) *
            Real.sqrt ((a * b : ℕ) : ℝ) := by
          rw [hdiv_mul, hgcd_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
            Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _)]
          ring

/-! ## 5. Concrete Small-Prime Weil Witnesses (`p = 2, 3, 5`) -/

/-- Concrete small-prime Weil witnesses at `p = 2, 3, 5`: `‖S(m, n; p)‖ ≤ 2 √p`. -/
theorem weil_kloosterman_small_primes (m n : ℤ) :
    ‖kloostermanSum m n 2‖ ≤ 2 * Real.sqrt 2 ∧
      ‖kloostermanSum m n 3‖ ≤ 2 * Real.sqrt 3 ∧
      ‖kloostermanSum m n 5‖ ≤ 2 * Real.sqrt 5 := by
  refine ⟨?_, ?_, ?_⟩
  · calc ‖kloostermanSum m n 2‖ ≤ (Nat.totient 2 : ℝ) := norm_kloostermanSum_le_totient m n 2
      _ = 1 := by norm_num
      _ ≤ 2 * Real.sqrt 2 := by
        have : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        linarith
  · calc ‖kloostermanSum m n 3‖ ≤ (Nat.totient 3 : ℝ) := norm_kloostermanSum_le_totient m n 3
      _ = 2 := by rw [Nat.totient_prime Nat.prime_three]; norm_num
      _ ≤ 2 * Real.sqrt 3 := by
        have : (1 : ℝ) ≤ Real.sqrt 3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        linarith
  · calc ‖kloostermanSum m n 5‖ ≤ (Nat.totient 5 : ℝ) := norm_kloostermanSum_le_totient m n 5
      _ = 4 := by rw [Nat.totient_prime Nat.prime_five]; norm_num
      _ ≤ 2 * Real.sqrt 5 := by
        have : (2 : ℝ) ≤ Real.sqrt 5 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        linarith

/-- Non-vacuity witness: concrete prime-power Salié bound at `3²`, `2³` and small-prime Weil
witnesses at `p = 2, 3, 5`. -/
example :
    ‖kloostermanSum 1 1 (3 ^ 2)‖ ≤ ((2 + 1 : ℕ) : ℝ) * Real.sqrt ((3 ^ 2 : ℕ) : ℝ) ∧
      ‖kloostermanSum 1 1 (2 ^ 3)‖ ≤ ((3 + 1 : ℕ) : ℝ) * Real.sqrt ((2 ^ 3 : ℕ) : ℝ) ∧
      ‖kloostermanSum 1 1 2‖ ≤ 2 * Real.sqrt 2 ∧
      ‖kloostermanSum 1 1 3‖ ≤ 2 * Real.sqrt 3 ∧
      ‖kloostermanSum 1 1 5‖ ≤ 2 * Real.sqrt 5 :=
  ⟨norm_kloostermanSum_prime_pow_coprime_le Nat.prime_three le_rfl (Or.inl (by decide)),
    norm_kloostermanSum_prime_pow_coprime_le Nat.prime_two (by omega) (Or.inl (by decide)),
    (weil_kloosterman_small_primes 1 1).1,
    (weil_kloosterman_small_primes 1 1).2.1,
    (weil_kloosterman_small_primes 1 1).2.2⟩

end Foundations.LibGL2
