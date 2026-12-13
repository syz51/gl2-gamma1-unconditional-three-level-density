/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-GL2` :
Cycle-free core discharge of `WeilKloostermanPrimeInput` (`‖S(m, n; p)‖ ≤ 2 √p` for all primes `p`
and `p ∤ gcd(m, n)`) by bridging `LibGL2.kloostermanSum` directly to `StepanovWeil.PrimeWeil`.
Imports ONLY `LibGL2.KloostermanWeil` and `StepanovWeil.PrimeWeil` so any `LibGL2`, `LibGL2Gamma1`,
or `LibGL2Maass` module can import `weilKloostermanPrimeInput_unconditional` without circularity or
cross-package layering inversion.
-/
import Foundations.LibGL2.KloostermanWeil
import Foundations.LibGL2.StepanovWeil.PrimeWeil

/-!
# Cycle-Free Core Discharge of `WeilKloostermanPrimeInput`

* `addCharMod_eq_stdAddChar`: exact identity `addCharMod c a = ZMod.stdAddChar a` for `[NeZero c]`.
* `kloostermanSum_eq_completeKloosterman`: exact equality
  `kloostermanSum m n c = StepanovWeil.completeKloosterman c (n : ZMod c) m`.
* `weil_kloosterman_prime_unconditional`: unconditional prime-modulus Weil bound
  `‖kloostermanSum m n p‖ ≤ 2 * Real.sqrt (p : ℝ)`.
* `weilKloostermanPrimeInput_unconditional : WeilKloostermanPrimeInput`: unconditional
  zero-hypothesis inhabitant of `WeilKloostermanPrimeInput`.
* `weil_kloosterman_prime_pow_unconditional` & `weil_kloosterman_bound_unconditional`:
  unconditional prime-power and composite-modulus Weil bounds.
-/

set_option autoImplicit false

namespace Foundations.LibGL2

open Complex Finset
open scoped Real BigOperators

/-! ## 1. Exact Normalization & Phase Bridge (`addCharMod` ↔ `ZMod.stdAddChar`) -/

/-- Exact phase equality between `LibGL2.addCharMod c` and Mathlib's `ZMod.stdAddChar` for `c ≠ 0`. -/
theorem addCharMod_eq_stdAddChar {c : ℕ} [NeZero c] (a : ZMod c) :
    addCharMod c a = ZMod.stdAddChar a := by
  rw [addCharMod_eq_exp (NeZero.ne c), ZMod.stdAddChar_apply, ZMod.toCircle_apply]

/-- Exact equality between `LibGL2.kloostermanSum m n c` and the ported
`StepanovWeil.completeKloosterman c (n : ZMod c) m` for every `c ≠ 0`. -/
theorem kloostermanSum_eq_completeKloosterman {c : ℕ} [NeZero c] (m n : ℤ) :
    kloostermanSum m n c = StepanovWeil.completeKloosterman c (n : ZMod c) m := by
  rw [kloostermanSum_eq_sum, StepanovWeil.completeKloosterman_eq_sum_units]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [addCharMod_eq_stdAddChar, add_comm]

/-! ## 2. Unconditional Prime-Modulus Weil Bound & `WeilKloostermanPrimeInput` Discharge -/

/-- **Unconditional Prime-Modulus Weil Kloosterman Bound (Stepanov–Harcos, Pure Mathlib):**
For EVERY prime `p` (including `p = 2`) and every `m, n ∈ ℤ` not both divisible by `p`:
`‖kloostermanSum m n p‖ ≤ 2 * Real.sqrt (p : ℝ)`. -/
theorem weil_kloosterman_prime_unconditional {p : ℕ} (hp : p.Prime) (m n : ℤ)
    (hcop : ¬ (p : ℤ) ∣ m ∨ ¬ (p : ℤ) ∣ n) :
    ‖kloostermanSum m n p‖ ≤ 2 * Real.sqrt (p : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [kloostermanSum_eq_completeKloosterman]
  exact StepanovWeil.completeKloosterman_prime_primitive_weil p n m hcop.symm

/-- **Unconditional Pure-Mathlib Discharge of `WeilKloostermanPrimeInput`:**
Zero hypotheses, zero `sorry`, zero custom axioms. -/
theorem weilKloostermanPrimeInput_unconditional : WeilKloostermanPrimeInput where
  bound _ hp m n hcop := weil_kloosterman_prime_unconditional hp m n hcop

/-- Unconditional prime-power Weil Kloosterman bound for all primes `p`, all `e ≥ 1`, and all `m, n ∈ ℤ`. -/
theorem weil_kloosterman_prime_pow_unconditional {p e : ℕ} (hp : p.Prime)
    (he : 1 ≤ e) (m n : ℤ) :
    ‖kloostermanSum m n (p ^ e)‖ ≤
      ((e + 1 : ℕ) : ℝ) * Real.sqrt (Nat.gcd m.natAbs (Nat.gcd n.natAbs (p ^ e)) : ℝ) *
        Real.sqrt ((p ^ e : ℕ) : ℝ) :=
  weil_kloosterman_prime_pow weilKloostermanPrimeInput_unconditional hp he m n

/-- **Unconditional Full Composite-Modulus Weil Kloosterman Bound:**
For EVERY `c ≠ 0` and EVERY `m, n ∈ ℤ`:
`‖S(m, n; c)‖ ≤ τ(c) · √(gcd(m, n, c)) · √c`. -/
theorem weil_kloosterman_bound_unconditional (m n : ℤ) {c : ℕ} (hc : c ≠ 0) :
    ‖kloostermanSum m n c‖ ≤
      ((Nat.divisors c).card : ℝ) * Real.sqrt (Nat.gcd m.natAbs (Nat.gcd n.natAbs c) : ℝ) *
        Real.sqrt (c : ℝ) :=
  weil_kloosterman_bound weilKloostermanPrimeInput_unconditional m n hc

/-! ## 3. Concrete Non-Vacuity Witnesses (`p = 2, 3, 5, 7, 11` and Composite `c = 15`) -/

/-- Non-vacuity witness: unconditional prime and composite Weil Kloosterman bounds at
`p = 2, 3, 5, 7, 11` and `c = 15`. -/
example :
    ‖kloostermanSum 1 1 2‖ ≤ 2 * Real.sqrt 2 ∧
      ‖kloostermanSum 1 1 3‖ ≤ 2 * Real.sqrt 3 ∧
      ‖kloostermanSum 1 2 5‖ ≤ 2 * Real.sqrt 5 ∧
      ‖kloostermanSum 1 1 7‖ ≤ 2 * Real.sqrt 7 ∧
      ‖kloostermanSum 2 3 11‖ ≤ 2 * Real.sqrt 11 ∧
      ‖kloostermanSum 1 2 15‖ ≤
        ((Nat.divisors 15).card : ℝ) * Real.sqrt (Nat.gcd 1 (Nat.gcd 2 15) : ℝ) *
          Real.sqrt (15 : ℝ) :=
  ⟨weil_kloosterman_prime_unconditional Nat.prime_two 1 1 (Or.inl (by decide)),
    weil_kloosterman_prime_unconditional Nat.prime_three 1 1 (Or.inl (by decide)),
    weil_kloosterman_prime_unconditional Nat.prime_five 1 2 (Or.inl (by decide)),
    weil_kloosterman_prime_unconditional (by decide) 1 1 (Or.inl (by decide)),
    weil_kloosterman_prime_unconditional (by decide) 2 3 (Or.inl (by decide)),
    by simpa using weil_kloosterman_bound_unconditional 1 2 (c := 15) (by decide)⟩

end Foundations.LibGL2
