/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
SPDX-License-Identifier: Apache-2.0

Minimal compatibility slice lifting Mathlib's `CuspForm.discriminant` (`Δ`) to
`CuspForm (Gamma0 1) 12` and `CuspForm (Gamma1 1) 12` via `FormalMath.ModularForms.Interface`.
-/
import FormalMath.ModularForms.Interface
import Mathlib.NumberTheory.ModularForms.Discriminant

set_option autoImplicit false

namespace FormalMath.ModularForms

open ModularForm UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

/-- Ramanujan's discriminant cusp form `Δ` viewed in Mathlib's `CuspForm (Gamma0 1) 12`. -/
noncomputable def discriminantGamma0 : CuspForm (Gamma0 1) 12 where
  toFun := CuspForm.discriminant
  slash_action_eq' g hg := by
    rcases hg with ⟨γ, _, rfl⟩
    exact CuspForm.discriminant.slash_action_eq' _ ⟨γ, rfl⟩
  holo' := CuspForm.discriminant.holo'
  zero_at_cusps' {c} hc :=
    CuspForm.discriminant.zero_at_cusps' (hc.mono (by
      rintro _ ⟨γ, _, rfl⟩
      exact ⟨γ, rfl⟩))

/-- Ramanujan's discriminant cusp form `Δ` viewed in Mathlib's `CuspForm (Gamma1 1) 12`. -/
noncomputable def discriminantGamma1 : CuspForm (Gamma1 1) 12 :=
  RamanujanPeterssonNebentypus.ofGamma0 discriminantGamma0

/-- `Δ ∈ S₁₂(Γ₀(1))` is nonzero (`Δ(i) ≠ 0`). -/
theorem discriminantGamma0_ne_zero : discriminantGamma0 ≠ 0 := by
  intro h
  have hi : discriminantGamma0 UpperHalfPlane.I = 0 := by
    rw [h]
    rfl
  exact ModularForm.discriminant_ne_zero UpperHalfPlane.I hi

/-- `Δ ∈ S₁₂(Γ₁(1))` is nonzero. -/
theorem discriminantGamma1_ne_zero : discriminantGamma1 ≠ 0 := by
  intro h
  have hi : discriminantGamma1 UpperHalfPlane.I = 0 := by
    rw [h]
    rfl
  exact ModularForm.discriminant_ne_zero UpperHalfPlane.I hi

/-- `Δ ∈ S₁₂(Γ₀(1))` is normalized: `a₁(Δ) = (qExpansion 1 Δ).coeff 1 = 1`. -/
theorem coeff_discriminantGamma0_one :
    RamanujanPeterssonGeneral.coeff discriminantGamma0 1 = 1 :=
  ModularForm.discriminant_qExpansion_coeff_one

/-- `Δ ∈ S₁₂(Γ₁(1))` is normalized: `a₁(Δ) = (qExpansion 1 Δ).coeff 1 = 1`. -/
theorem coeff_discriminantGamma1_one :
    RamanujanPeterssonNebentypus.coeff discriminantGamma1 1 = 1 :=
  ModularForm.discriminant_qExpansion_coeff_one

/-- `Δ ∈ S₁₂(Γ₁(1))` has trivial nebentypus `1 : DirichletCharacter ℂ 1`. -/
theorem hasNebentypus_one_discriminantGamma1 :
    HasNebentypus (1 : DirichletCharacter ℂ 1) discriminantGamma1 :=
  RamanujanPeterssonNebentypus.hasNebentypus_one_ofGamma0 discriminantGamma0

end FormalMath.ModularForms
