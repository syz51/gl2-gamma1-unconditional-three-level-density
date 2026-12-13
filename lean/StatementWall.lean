/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Gamma1Density.Defs
import Mathlib.Tactic

/-!
# Proof-Free Specification — Shard 3: Exact Near-Diagonal Twisted Kloosterman Kernel Evaluation

Comparator challenge module for Shard 3 (`lean/comparator-wall.json`), stating
`Gamma1Density.Paper.thm3_near_diagonal_kernel_eval` (Theorem 1.3): exact prime and prime-square
evaluation of the `h = 0` near-diagonal twisted Kloosterman kernel `A_{M, N}(0; c)`.
-/

set_option autoImplicit false

namespace Gamma1Density.Paper

open Complex Gamma1Density

noncomputable section

/-- **Theorem 1.3 (Exact Prime and Prime-Square Evaluation of the Near-Diagonal Kernel `A_{M, N}(0; c)`):**
For all positive integers `M, N` and every prime `ℓ ∤ M N (M - N)`,
`nearDiagKernelA0 M N ℓ = ℓ + 1` and `nearDiagKernelA0 M N (ℓ ^ 2) = 0`. -/
theorem thm3_near_diagonal_kernel_eval :
    ∀ {M N ℓ : ℕ} (hℓ : ℓ.Prime), ¬ ℓ ∣ M → ¬ ℓ ∣ N → ¬ ℓ ∣ Int.natAbs ((M : ℤ) - (N : ℤ)) →
      haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩
      haveI : NeZero (ℓ ^ 2) := ⟨pow_ne_zero 2 hℓ.ne_zero⟩
      nearDiagKernelA0 M N ℓ = (ℓ : ℂ) + 1 ∧ nearDiagKernelA0 M N (ℓ ^ 2) = 0 := by
  sorry

end

end Gamma1Density.Paper
