/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Foundations.LibGL2.BesselJ
import Foundations.LibGL2.PoincareFourier
import Foundations.LibGL2.Weight2Petersson.TwistedKloostermanWeil

/-!
# Cusp-`α` Generalized Kloosterman Bounds & Unconditional `k = 2` Convergence

Defines the cusp-`α` generalized Kloosterman sum `cuspedKloostermanSum q χ α m n c` for any
`α ∈ SL(2, ℤ)` and proves its uniform-in-`n` Weil bound, together with unconditional absolute
summability of the `k = 2` Bessel `J₁` Kloosterman series and `c^{-2 - 2s}` Dirichlet series for
all `Re(s) > -1/4`.

* `cuspedKloostermanSum` & `cuspedKloostermanSum_weil_bound`: `‖S_χ^{(α)}(m, n; c)‖ ≤ q³ m² τ(c) √c`.
* `summable_kloostermanChi_besselJ1`: unconditional `k = 2` Kloosterman–Bessel `J₁` summability.
* `summable_cuspedKloosterman_dirichlet`: unconditional `Re(s) > -1/4` Dirichlet summability.
-/

set_option autoImplicit false

namespace Foundations.LibGL2.Weight2Petersson

open Complex Real Finset Matrix.SpecialLinearGroup
open Foundations.LibGL2
open scoped Real BigOperators ComplexConjugate MatrixGroups

/-- Generalized Kloosterman sum at an arbitrary cusp `α ∈ SL(2, ℤ)` for level `q`, nebentypus `χ`:
`S_χ^{(α)}(m, n; c) = ∑_{d ∈ ZMod (q*c), IsUnit (d mod c), q ∣ c α₁₁ - d α₁₀} conj(χ(-c α₀₁ + d α₀₀)) e(m d⁻¹/c + n d/(qc))`. -/
noncomputable def cuspedKloostermanSum (q : ℕ) (χ : DirichletCharacter ℂ q) (α : SL(2, ℤ))
    (m n : ℤ) (c : ℕ) : ℂ :=
  generalizedKloosterman q c
    (fun d => if ((c : ℤ) * α 1 1 : ZMod q) - d * (α 1 0 : ZMod q) = 0 then
        conj (χ (-((c : ℤ) * α 0 1 : ZMod q) + d * (α 0 0 : ZMod q)))
      else 0) m n

private lemma cusped_mod_zero_iff {q : ℕ} [NeZero q] (α : SL(2, ℤ)) (c : ℕ) (d : ZMod q) :
    ((c : ℤ) * α 1 1 : ZMod q) - d * (α 1 0 : ZMod q) = 0 ↔
      ∀ p ∈ q.primeFactors,
        ((c : ℤ) * α 1 1 : ZMod (p ^ q.factorization p)) -
          ZMod.castHom (Nat.ordProj_dvd q p) (ZMod (p ^ q.factorization p)) d *
            (α 1 0 : ZMod (p ^ q.factorization p)) = 0 := by
  constructor
  · intro h0 p _
    have h1 := congrArg (ZMod.castHom (Nat.ordProj_dvd q p) (ZMod (p ^ q.factorization p))) h0
    simpa [map_sub, map_mul, map_intCast, map_natCast, map_zero] using h1
  · intro hall
    let val : ℤ := (c : ℤ) * α 1 1 - (d.val : ℤ) * α 1 0
    have hval_q : (val : ZMod q) = ((c : ℤ) * α 1 1 : ZMod q) - d * (α 1 0 : ZMod q) := by
      simp [val]
    have hdvd : (q : ℤ) ∣ val := by
      rw [nat_eq_prod_primeFactors (NeZero.ne q), Nat.cast_prod]
      refine Finset.prod_dvd_of_coprime ?_ fun p hp => ?_
      · intro p₁ hp₁ p₂ hp₂ hne
        have h1 := Nat.prime_of_mem_primeFactors hp₁
        have h2 := Nat.prime_of_mem_primeFactors hp₂
        exact Nat.isCoprime_iff_coprime.mpr
          ((h1.coprime_iff_not_dvd.mpr fun h => hne ((Nat.prime_dvd_prime_iff_eq h1 h2).mp h)).pow _ _)
      · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have hcast : (d.val : ZMod (p ^ q.factorization p)) =
            ZMod.castHom (Nat.ordProj_dvd q p) (ZMod (p ^ q.factorization p)) d := by
          conv_rhs => rw [← d.natCast_zmod_val, map_natCast]
        simpa [val, hcast] using hall p hp
    rw [← hval_q, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hdvd

/-- **Unconditional Uniform-in-`n` Cusp-`α` Weil Kloosterman Bound:**
For every `q ≥ 1`, `χ : DirichletCharacter ℂ q`, `α ∈ SL(2, ℤ)`, `m ≥ 1`, `n : ℤ`, and `c ≥ 1`:
`‖cuspedKloostermanSum q χ α m n c‖ ≤ q³ · m² · τ(c) · √c`. -/
theorem cuspedKloostermanSum_weil_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (α : SL(2, ℤ)) {m : ℕ} (hm : 1 ≤ m) (n : ℤ) {c : ℕ} (hc : c ≠ 0) :
    ‖cuspedKloostermanSum q χ α (m : ℤ) n c‖ ≤
      (q : ℝ) ^ 3 * (m : ℝ) ^ 2 * ((Nat.divisors c).card : ℝ) * Real.sqrt (c : ℝ) := by
  let swχ := dirichletCharacterSplitWeight χ
  let sw : SplitModWeight q (fun d =>
      if ((c : ℤ) * α 1 1 : ZMod q) - d * (α 1 0 : ZMod q) = 0 then
        conj (χ (-((c : ℤ) * α 0 1 : ZMod q) + d * (α 0 0 : ZMod q)))
      else 0) :=
    { localW := fun p x =>
        if ((c : ℤ) * α 1 1 : ZMod (p ^ q.factorization p)) - x * (α 1 0 : ZMod (p ^ q.factorization p)) = 0 then
          swχ.localW p (-((c : ℤ) * α 0 1 : ZMod (p ^ q.factorization p)) + x * (α 0 0 : ZMod (p ^ q.factorization p)))
        else 0
      norm_le := fun p x => by split_ifs; exact swχ.norm_le p _; simp
      eq_prod := fun d => by
        by_cases h0 : ((c : ℤ) * α 1 1 : ZMod q) - d * (α 1 0 : ZMod q) = 0
        · simp only [h0, ↓reduceIte]
          rw [swχ.eq_prod]
          refine Finset.prod_congr rfl fun p hp => ?_
          have hp0 := (cusped_mod_zero_iff α c d).mp h0 p hp
          simp only [hp0, ↓reduceIte]
          congr 1; simp [map_add, map_neg, map_mul, map_intCast, map_natCast]
        · simp only [h0, ↓reduceIte]
          have hex : ∃ p ∈ q.primeFactors,
              ((c : ℤ) * α 1 1 : ZMod (p ^ q.factorization p)) -
                ZMod.castHom (Nat.ordProj_dvd q p) (ZMod (p ^ q.factorization p)) d *
                  (α 1 0 : ZMod (p ^ q.factorization p)) ≠ 0 := by
            by_contra hall; push Not at hall; exact h0 ((cusped_mod_zero_iff α c d).mpr hall)
          obtain ⟨p, hp, hne⟩ := hex
          exact (Finset.prod_eq_zero hp (by simp only [hne, ↓reduceIte])).symm }
  have hbd := generalizedKloosterman_weil_bound (NeZero.ne q) hc sw
    (m := (m : ℤ)) (Int.natCast_ne_zero.mpr (by omega)) n
  simpa [cuspedKloostermanSum] using hbd

/-- Unconditional absolute summability of `c ↦ (S_χ(m, n; c) / c) J₁(4π √(mn) / c)` on `PosMult q`. -/
theorem summable_kloostermanChi_besselJ1 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    Summable fun c : PosMult q =>
      (kloostermanSumChi q χ (m : ℤ) (n : ℤ) c.1 / (c.1 : ℂ)) *
        Complex.besselJ ((1 : ℕ) : ℂ) ((4 * π * Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ) : ℝ) : ℂ) := by
  let C : ℝ := (q : ℝ) ^ 2 * (m : ℝ) ^ 2 * (2 * π * Real.sqrt ((m * n : ℕ) : ℝ))
  let toPNat : PosMult q → ℕ+ := fun c => ⟨c.1, c.2.1⟩
  have hinj : Function.Injective toPNat := fun _ _ h => Subtype.ext (congrArg PNat.val h)
  have hdom : Summable fun c : PosMult q => C * (((Nat.divisors c.1).card : ℝ) * (c.1 : ℝ) ^ (-(3 / 2 : ℝ))) :=
    ((summable_divisors_rpow (by norm_num : (1 : ℝ) < 3 / 2)).comp_injective hinj).mul_left C
  refine Summable.of_norm_bounded hdom fun c => ?_
  have hc_pos : (0 : ℝ) < (c.1 : ℝ) := Nat.cast_pos.mpr c.2.1
  have hW := weil_kloostermanChi_bound_unconditional χ hm (n : ℤ) c.2.1.ne' c.2.2
  have hJ := norm_besselJ_ofReal_le_pow 1 (4 * π * Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ))
  have hnn : 0 ≤ 4 * π * Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ) := by positivity
  rw [pow_one, Nat.factorial_one, abs_of_nonneg hnn] at hJ
  have hJ' : ‖Complex.besselJ ((1 : ℕ) : ℂ) ((4 * π * Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ) : ℝ) : ℂ)‖ ≤
      4 * π * Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ) / 2 := by
    simpa using hJ
  have hpow : Real.sqrt (c.1 : ℝ) / (c.1 : ℝ) / (c.1 : ℝ) = (c.1 : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hc_pos,
      ← Real.rpow_add hc_pos]; congr 1; norm_num
  rw [norm_mul, norm_div, Complex.norm_natCast]
  calc ‖kloostermanSumChi q χ (m : ℤ) (n : ℤ) c.1‖ / (c.1 : ℝ) *
        ‖Complex.besselJ ((1 : ℕ) : ℂ) ((4 * π * Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ) : ℝ) : ℂ)‖
      ≤ ((q : ℝ) ^ 2 * (m : ℝ) ^ 2 * ((Nat.divisors c.1).card : ℝ) * Real.sqrt (c.1 : ℝ) / (c.1 : ℝ)) *
          (4 * π * Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ) / 2) :=
        mul_le_mul (div_le_div_of_nonneg_right hW hc_pos.le) hJ' (norm_nonneg _) (by positivity)
    _ = C * (((Nat.divisors c.1).card : ℝ) * (Real.sqrt (c.1 : ℝ) / (c.1 : ℝ) / (c.1 : ℝ))) := by
        simp only [C]; ring
    _ = C * (((Nat.divisors c.1).card : ℝ) * (c.1 : ℝ) ^ (-(3 / 2 : ℝ))) := by rw [hpow]

/-- Unconditional absolute summability of `c ↦ S_χ^{(α)}(m, n; c) / c^(2 + 2s)` for ALL
`s : ℂ` with `-1/4 < s.re` (uniformly in `n ∈ ℤ`!). -/
theorem summable_cuspedKloosterman_dirichlet {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (α : SL(2, ℤ)) {m : ℕ} (hm : 1 ≤ m) (n : ℤ) {s : ℂ} (hs : -(1 / 4 : ℝ) < s.re) :
    Summable fun c : ℕ+ =>
      cuspedKloostermanSum q χ α (m : ℤ) n c.1 / ((c.1 : ℂ) ^ (2 + 2 * s)) := by
  let C : ℝ := (q : ℝ) ^ 3 * (m : ℝ) ^ 2
  have hdom : Summable fun c : ℕ+ =>
      C * (((Nat.divisors c.1).card : ℝ) * (c.1 : ℝ) ^ (-(3 / 2 + 2 * s.re))) :=
    (summable_divisors_rpow (by linarith : (1 : ℝ) < 3 / 2 + 2 * s.re)).mul_left C
  refine Summable.of_norm_bounded hdom fun c => ?_
  have hc_pos : (0 : ℝ) < (c.1 : ℝ) := Nat.cast_pos.mpr c.2
  have hW := cuspedKloostermanSum_weil_bound χ α hm n c.2.ne'
  rw [norm_div, show (c.1 : ℂ) = ((c.1 : ℝ) : ℂ) by norm_cast,
    Complex.norm_cpow_eq_rpow_re_of_pos hc_pos, show (2 + 2 * s).re = 2 + 2 * s.re by simp]
  have hpow : Real.sqrt (c.1 : ℝ) / (c.1 : ℝ) ^ (2 + 2 * s.re) = (c.1 : ℝ) ^ (-(3 / 2 + 2 * s.re)) := by
    rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hc_pos.le, ← Real.rpow_add hc_pos]
    congr 1; ring
  calc ‖cuspedKloostermanSum q χ α (m : ℤ) n c.1‖ / (c.1 : ℝ) ^ (2 + 2 * s.re)
      ≤ ((q : ℝ) ^ 3 * (m : ℝ) ^ 2 * ((Nat.divisors c.1).card : ℝ) * Real.sqrt (c.1 : ℝ)) /
          (c.1 : ℝ) ^ (2 + 2 * s.re) := div_le_div_of_nonneg_right hW (by positivity)
    _ = C * (((Nat.divisors c.1).card : ℝ) * (Real.sqrt (c.1 : ℝ) / (c.1 : ℝ) ^ (2 + 2 * s.re))) := by
        simp only [C]; ring
    _ = C * (((Nat.divisors c.1).card : ℝ) * (c.1 : ℝ) ^ (-(3 / 2 + 2 * s.re))) := by rw [hpow]

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: unconditional `k = 2` Bessel `J₁` summability and `Re(s) = -1/8 > -1/4`
cusped Kloosterman Dirichlet summability at level `q = 5`. -/
example (χ : DirichletCharacter ℂ 5) :
    (Summable fun c : PosMult 5 =>
      (kloostermanSumChi 5 χ 1 2 c.1 / (c.1 : ℂ)) *
        Complex.besselJ ((1 : ℕ) : ℂ) ((4 * π * Real.sqrt ((1 * 2 : ℕ) : ℝ) / (c.1 : ℝ) : ℝ) : ℂ)) ∧
    (Summable fun c : ℕ+ =>
      cuspedKloostermanSum 5 χ 1 1 2 c.1 / ((c.1 : ℂ) ^ (2 + 2 * (-(1 / 8 : ℂ))))) :=
  ⟨summable_kloostermanChi_besselJ1 χ le_rfl 2,
   summable_cuspedKloosterman_dirichlet χ 1 le_rfl 2 (by norm_num)⟩

end Foundations.LibGL2.Weight2Petersson
