/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Foundations.LibGL2.Kloosterman

/-!
# Shared Near-Diagonal Arithmetic Kernel Definition (`Gamma1Density.Defs`)

Proof-free definition of the `h = 0` near-diagonal twisted Kloosterman kernel
`nearDiagKernelA0 M N c = ∑_{m ∈ (ZMod c)ˣ} e(-m⁻¹(M + N)/c) S(M, N m⁻²; c)`
shared by `StatementWall.lean` and `Gamma1Density.NearDiagKernelEval`.
-/

set_option autoImplicit false

namespace Gamma1Density

open Complex Real Finset
open Foundations.LibGL2
open scoped Real BigOperators Classical

noncomputable section

/-- Exact `h = 0` near-diagonal arithmetic kernel
`A_{M, N}(0; c) = ∑_{m ∈ (ZMod c)ˣ} e(-m⁻¹(M + N)/c) ∑_{x ∈ (ZMod c)ˣ} e((M x + N m⁻² x⁻¹)/c)`. -/
def nearDiagKernelA0 (M N c : ℕ) [NeZero c] : ℂ :=
  ∑ m : (ZMod c)ˣ,
    addCharMod c (-(↑(m⁻¹ : (ZMod c)ˣ) : ZMod c) * ((M + N : ℤ) : ZMod c)) *
    ∑ x : (ZMod c)ˣ,
      addCharMod c (((M : ℤ) : ZMod c) * (x : ZMod c) +
        ((N : ℤ) : ZMod c) * (↑(m⁻¹ : (ZMod c)ˣ) : ZMod c) ^ 2 * (↑(x⁻¹ : (ZMod c)ˣ) : ZMod c))

end

end Gamma1Density
