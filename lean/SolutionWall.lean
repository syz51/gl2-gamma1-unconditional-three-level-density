/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Gamma1Density.NearDiagKernelEval
import Mathlib.Tactic

/-!
# Certified Solution — Shard 3: Exact Near-Diagonal Twisted Kloosterman Kernel Evaluation

Zero-`sorry` implementation matching `StatementWall.lean` identically (`lean/comparator-wall.json`).
-/

set_option autoImplicit false

namespace Gamma1Density.Paper

open Complex Gamma1Density

noncomputable section

theorem thm3_near_diagonal_kernel_eval :
    ∀ {M N ℓ : ℕ} (hℓ : ℓ.Prime), ¬ ℓ ∣ M → ¬ ℓ ∣ N → ¬ ℓ ∣ Int.natAbs ((M : ℤ) - (N : ℤ)) →
      haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩
      haveI : NeZero (ℓ ^ 2) := ⟨pow_ne_zero 2 hℓ.ne_zero⟩
      nearDiagKernelA0 M N ℓ = (ℓ : ℂ) + 1 ∧ nearDiagKernelA0 M N (ℓ ^ 2) = 0 :=
  fun hℓ hM hN hMN =>
    ⟨nearDiagKernelA0_prime_eq hℓ hM hN hMN, nearDiagKernelA0_prime_sq_eq_zero hℓ hM hN hMN⟩

end

end Gamma1Density.Paper
