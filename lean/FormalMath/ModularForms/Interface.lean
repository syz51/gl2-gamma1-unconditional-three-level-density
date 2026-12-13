/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
Ported from `AxiomMath/RamanujanPetersson`@dd91d581966c5c49e9b1221afe2530e326718dba (`Challenge/Basic.lean`).
Local modifications: relocated under `FormalMath.ModularForms`; converted Lean `v4.35.0`
`module`/`public` syntax to non-module Lean `v4.36.0`; omitted the two `sorry` theorem stubs and
packaged the exact Deligne Ramanujan–Petersson bound signatures as the typed external-hypothesis hypothesis
structure `RamanujanPeterssonDeligneInput`, with zero-`sorry` helper lemmas (`ofGamma0`,
`ofNebentypus`, `eigenvalue_eq_coeff`, `normalized_coeff_le_two`).
-/
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-!
# Pure-Mathlib Ramanujan–Petersson Modular-Form Interface

Pure-Mathlib definitions and typed external-hypothesis Deligne bound interface ported verbatim from
`AxiomMath/RamanujanPetersson@dd91d581966c5c49e9b1221afe2530e326718dba` (`Challenge/Basic.lean`)
over Mathlib's `CuspForm (Gamma0 N) k`, `CuspForm (Gamma1 N) k`, `qExpansion 1`, and
`DirichletCharacter ℂ N`.

## Main definitions

* `RamanujanPeterssonGeneral.coeff`, `RamanujanPeterssonGeneral.IsHeckeEigenformAt`:
  `q`-expansion coefficients and `T_p`-eigenform predicate on `CuspForm (Gamma0 N) k`.
* `RamanujanPeterssonNebentypus.coeff`, `RamanujanPeterssonNebentypus.HasNebentypus`,
  `RamanujanPeterssonNebentypus.IsHeckeEigenformAt`,
  `RamanujanPeterssonNebentypus.HolomorphicNewform`:
  nebentypus transformation law, twisted `T_p`-eigenform predicate, and normalized Hecke
  eigenforms on `CuspForm (Gamma1 N) k`.
* `RamanujanPeterssonDeligneInput`: named typed external-hypothesis hypothesis structure packaging the exact
  signatures of `RamanujanPeterssonGeneral.ramanujan_petersson` and
  `RamanujanPeterssonNebentypus.ramanujan_petersson` (`|a_p(f)| ≤ 2 p^((k-1)/2)` for `k ≥ 2`,
  `p ∤ N`, arbitrary nebentypus `χ`) so `Lib-GL2` can build directly on it and standalone Mode-4
  releases can discharge it via upstream `AxiomMath/RamanujanPetersson` with zero axiom gap.
-/

set_option autoImplicit false

namespace FormalMath.ModularForms

namespace RamanujanPeterssonGeneral

open ModularForm UpperHalfPlane CongruenceSubgroup

/-- The `n`-th `q`-expansion coefficient of a cusp form of level `Γ₀(N)` (cusp width `1`). -/
noncomputable def coeff {N : ℕ} {k : ℤ} (f : CuspForm (Gamma0 N) k) (n : ℕ) : ℂ :=
  (qExpansion 1 f).coeff n

/-- `f` is an eigenform of the Hecke operator `T_p` with eigenvalue `c`, stated on
`q`-expansions: `a_{pn} + p^(k-1) a_{n/p} = c aₙ` for all `n`, the second term only when
`p ∣ n` (the action of `T_p` on `S_k(Γ₀(N))` for `p ∤ N`). -/
def IsHeckeEigenformAt {N : ℕ} {k : ℤ} (f : CuspForm (Gamma0 N) k) (p : ℕ) (c : ℂ) : Prop :=
  ∀ n : ℕ, coeff f (p * n) + (if p ∣ n then (p : ℂ) ^ (k - 1) * coeff f (n / p) else 0) =
    c * coeff f n

/-- For a normalized (`a₁ = 1`) `T_p`-eigenform at a prime `p`, the Hecke eigenvalue equals `a_p`. -/
theorem IsHeckeEigenformAt.eigenvalue_eq_coeff {N : ℕ} {k : ℤ} {f : CuspForm (Gamma0 N) k}
    {p : ℕ} {c : ℂ} (hp : p.Prime) (h₁ : coeff f 1 = 1) (h : IsHeckeEigenformAt f p c) :
    c = coeff f p := by
  have hspec := h 1
  simp [hp.not_dvd_one, h₁] at hspec
  exact hspec.symm

/-- The zero cusp form on `Γ₀(N)` has vanishing `q`-expansion coefficients. -/
theorem coeff_zero {N : ℕ} {k : ℤ} (n : ℕ) : coeff (0 : CuspForm (Gamma0 N) k) n = 0 := by
  unfold coeff
  change (qExpansion 1 (0 : ℍ → ℂ)).coeff n = 0
  rw [UpperHalfPlane.qExpansion_zero]
  simp

/-- The zero cusp form on `Γ₀(N)` satisfies `IsHeckeEigenformAt` for every `p` and `c`. -/
theorem isHeckeEigenformAt_zero {N : ℕ} {k : ℤ} (p : ℕ) (c : ℂ) :
    IsHeckeEigenformAt (0 : CuspForm (Gamma0 N) k) p c := by
  intro n
  simp [coeff_zero]

end RamanujanPeterssonGeneral

namespace RamanujanPeterssonNebentypus

open ModularForm UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

/-- The `n`-th `q`-expansion coefficient of a cusp form of level `Γ₁(N)` (cusp width `1`). -/
noncomputable def coeff {N : ℕ} {k : ℤ} (f : CuspForm (Gamma1 N) k) (n : ℕ) : ℂ :=
  (qExpansion 1 f).coeff n

/-- `f` has nebentypus `χ`: `f ∣[k] σ = χ(d) f` for every `σ = [[a, b], [c, d]] ∈ Γ₀(N)`. -/
def HasNebentypus {N : ℕ} {k : ℤ} (χ : DirichletCharacter ℂ N)
    (f : CuspForm (Gamma1 N) k) : Prop :=
  ∀ σ : SL(2, ℤ), σ ∈ Gamma0 N →
    (⇑f ∣[k] σ) = (χ ((σ 1 1 : ℤ) : ZMod N)) • (⇑f : UpperHalfPlane → ℂ)

/-- `f` is an eigenform of the Hecke operator `T_p` with eigenvalue `c` for the character `χ`,
stated on `q`-expansions: `a_{pn} + χ(p) p^(k-1) a_{n/p} = c aₙ` for all `n`, the second term
only when `p ∣ n`. -/
def IsHeckeEigenformAt {N : ℕ} {k : ℤ} (χ : DirichletCharacter ℂ N)
    (f : CuspForm (Gamma1 N) k) (p : ℕ) (c : ℂ) : Prop :=
  ∀ n : ℕ, coeff f (p * n) + (if p ∣ n then χ p * (p : ℂ) ^ (k - 1) * coeff f (n / p) else 0) =
    c * coeff f n

/-- A cusp form of weight `k` for `Γ₁(N)` with nebentypus `χ`, normalized by `a₁ = 1`, which is an
eigenform of `T_p` for every prime `p ∤ N`. No newform (primitivity) condition is imposed. -/
structure HolomorphicNewform (N : ℕ) (k : ℤ) (χ : DirichletCharacter ℂ N) where
  toCuspForm : CuspForm (Gamma1 N) k
  nebentypus : HasNebentypus χ toCuspForm
  normalized : coeff toCuspForm 1 = 1
  heckeEigen : ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∃ c : ℂ, IsHeckeEigenformAt χ toCuspForm p c

/-- For a normalized (`a₁ = 1`) `T_p`-eigenform at a prime `p`, the Hecke eigenvalue equals `a_p`. -/
theorem IsHeckeEigenformAt.eigenvalue_eq_coeff {N : ℕ} {k : ℤ} {χ : DirichletCharacter ℂ N}
    {f : CuspForm (Gamma1 N) k} {p : ℕ} {c : ℂ} (hp : p.Prime) (h₁ : coeff f 1 = 1)
    (h : IsHeckeEigenformAt χ f p c) : c = coeff f p := by
  have hspec := h 1
  simp [hp.not_dvd_one, h₁] at hspec
  exact hspec.symm

/-- The zero cusp form on `Γ₁(N)` has vanishing `q`-expansion coefficients. -/
theorem coeff_zero {N : ℕ} {k : ℤ} (n : ℕ) : coeff (0 : CuspForm (Gamma1 N) k) n = 0 := by
  unfold coeff
  change (qExpansion 1 (0 : ℍ → ℂ)).coeff n = 0
  rw [UpperHalfPlane.qExpansion_zero]
  simp

/-- The zero cusp form on `Γ₁(N)` has any nebentypus `χ`. -/
theorem hasNebentypus_zero {N : ℕ} {k : ℤ} (χ : DirichletCharacter ℂ N) :
    HasNebentypus χ (0 : CuspForm (Gamma1 N) k) := by
  intro σ _
  ext τ
  simp [ModularForm.SL_slash_apply]

/-- The zero cusp form on `Γ₁(N)` satisfies `IsHeckeEigenformAt` for every `χ`, `p`, and `c`. -/
theorem isHeckeEigenformAt_zero {N : ℕ} {k : ℤ} (χ : DirichletCharacter ℂ N) (p : ℕ) (c : ℂ) :
    IsHeckeEigenformAt χ (0 : CuspForm (Gamma1 N) k) p c := by
  intro n
  simp [coeff_zero]

/-- `Γ₁(N) ≤ Γ₀(N)` inside `SL(2, ℤ)`. -/
theorem gamma1_le_gamma0 (N : ℕ) : Gamma1 N ≤ Gamma0 N := by
  intro σ hσ
  rw [CongruenceSubgroup.Gamma1_mem] at hσ
  rw [CongruenceSubgroup.Gamma0_mem]
  exact hσ.2.2

/-- Restrict a cusp form on `Γ₀(N)` to `Γ₁(N)` via `Γ₁(N) ≤ Γ₀(N)`. -/
def ofGamma0 {N : ℕ} {k : ℤ} (f : CuspForm (Gamma0 N) k) : CuspForm (Gamma1 N) k where
  toFun := f
  slash_action_eq' g hg := by
    rcases hg with ⟨γ, hγ, rfl⟩
    exact f.slash_action_eq' _ ⟨γ, gamma1_le_gamma0 N hγ, rfl⟩
  holo' := f.holo'
  zero_at_cusps' {c} hc :=
    f.zero_at_cusps' (hc.mono (Subgroup.map_mono (gamma1_le_gamma0 N)))

/-- Restricting a `Γ₀(N)` cusp form to `Γ₁(N)` preserves every `q`-expansion coefficient. -/
theorem coeff_ofGamma0 {N : ℕ} {k : ℤ} (f : CuspForm (Gamma0 N) k) (n : ℕ) :
    coeff (ofGamma0 f) n = RamanujanPeterssonGeneral.coeff f n := rfl

/-- Any cusp form on `Γ₀(N)` has trivial nebentypus `1 : DirichletCharacter ℂ N` when viewed on
`Γ₁(N)`. -/
theorem hasNebentypus_one_ofGamma0 {N : ℕ} {k : ℤ} (f : CuspForm (Gamma0 N) k) :
    HasNebentypus (1 : DirichletCharacter ℂ N) (ofGamma0 f) := by
  intro σ hσ
  have hslash : (⇑(ofGamma0 f) ∣[k] σ) = ⇑(ofGamma0 f) := by
    change (⇑f ∣[k] σ) = ⇑f
    exact f.slash_action_eq' _ ⟨σ, hσ, rfl⟩
  have hunit : IsUnit ((σ 1 1 : ℤ) : ZMod N) := by
    have hdet := σ.2
    rw [Matrix.det_fin_two] at hdet
    have h10 : ((σ 1 0 : ℤ) : ZMod N) = 0 := by
      rw [CongruenceSubgroup.Gamma0_mem] at hσ
      exact hσ
    have hmul : ((σ 0 0 : ℤ) : ZMod N) * ((σ 1 1 : ℤ) : ZMod N) = 1 := by
      have hcast := congrArg (Int.cast (R := ZMod N)) hdet
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_one, h10, mul_zero, sub_zero] at hcast
      exact hcast
    exact isUnit_iff_exists_inv.mpr ⟨((σ 0 0 : ℤ) : ZMod N), by rw [mul_comm]; exact hmul⟩
  rw [hslash, MulChar.one_apply hunit, one_smul]

/-- For a prime `p ∤ N`, `IsHeckeEigenformAt` for `Γ₀(N)` matches `IsHeckeEigenformAt` for
`Γ₁(N)` with trivial nebentypus `1`. -/
theorem isHeckeEigenformAt_one_ofGamma0 {N : ℕ} {k : ℤ} {f : CuspForm (Gamma0 N) k}
    {p : ℕ} {c : ℂ} (hp : p.Prime) (hpN : ¬ p ∣ N)
    (h : RamanujanPeterssonGeneral.IsHeckeEigenformAt f p c) :
    IsHeckeEigenformAt (1 : DirichletCharacter ℂ N) (ofGamma0 f) p c := by
  intro n
  have hcop : Nat.Coprime p N := hp.coprime_iff_not_dvd.mpr hpN
  have hunit : IsUnit (p : ZMod N) := (ZMod.isUnit_iff_coprime p N).mpr hcop
  have hchi : (1 : DirichletCharacter ℂ N) (p : ZMod N) = 1 := MulChar.one_apply hunit
  simpa [coeff_ofGamma0, hchi] using h n

end RamanujanPeterssonNebentypus

/-- Top-level convenience alias for `RamanujanPeterssonNebentypus.HasNebentypus`. -/
abbrev HasNebentypus := @RamanujanPeterssonNebentypus.HasNebentypus

/-- Top-level convenience alias for `RamanujanPeterssonNebentypus.HolomorphicNewform`. -/
abbrev HolomorphicNewform := @RamanujanPeterssonNebentypus.HolomorphicNewform

section DeligneInput

open ModularForm UpperHalfPlane CongruenceSubgroup

/-- **Typed external-hypothesis Hypothesis for Deligne's Ramanujan–Petersson Theorem (1974):**
Packages the exact signatures of `RamanujanPeterssonGeneral.ramanujan_petersson` and
`RamanujanPeterssonNebentypus.ramanujan_petersson` from
`AxiomMath/RamanujanPetersson@dd91d581966c5c49e9b1221afe2530e326718dba` (`Challenge/Basic.lean`),
bounding `‖a_p(f)‖ ≤ 2 p^((k - 1) / 2)` for every holomorphic normalized Hecke eigenform of weight
`k ≥ 2`, level `N ≥ 1`, and arbitrary nebentypus `χ` at every good prime `p ∤ N`.

Standalone Mode-4 releases adding `AxiomMath/RamanujanPetersson` as an upstream Lake dependency
discharge this structure directly with zero axiom gap. -/
structure RamanujanPeterssonDeligneInput : Prop where
  /-- Deligne bound on `CuspForm (Gamma0 N) k` (`RamanujanPeterssonGeneral.ramanujan_petersson`). -/
  ramanujan_petersson_general :
    ∀ (N : ℕ) [NeZero N] (k : ℤ) (_hk : 2 ≤ k)
      (f : CuspForm (Gamma0 N) k) (_h₁ : RamanujanPeterssonGeneral.coeff f 1 = 1)
      (_heigen : ∀ p : ℕ, p.Prime → ¬ p ∣ N →
        ∃ c : ℂ, RamanujanPeterssonGeneral.IsHeckeEigenformAt f p c),
      ∀ p : ℕ, p.Prime → ¬ p ∣ N →
        ‖RamanujanPeterssonGeneral.coeff f p‖ ≤ 2 * (p : ℝ) ^ (((k : ℝ) - 1) / 2)
  /-- Deligne bound on `CuspForm (Gamma1 N) k` with nebentypus `χ`
  (`RamanujanPeterssonNebentypus.ramanujan_petersson`). -/
  ramanujan_petersson_nebentypus :
    ∀ (N : ℕ) [NeZero N] (k : ℤ) (_hk : 2 ≤ k)
      (χ : DirichletCharacter ℂ N) (f : RamanujanPeterssonNebentypus.HolomorphicNewform N k χ),
      ∀ p : ℕ, p.Prime → ¬ p ∣ N →
        ‖RamanujanPeterssonNebentypus.coeff f.toCuspForm p‖ ≤ 2 * (p : ℝ) ^ (((k : ℝ) - 1) / 2)

/-- The nebentypus Deligne bound on `Γ₁(N)` already implies the `Γ₀(N)` bound (taking trivial
nebentypus `χ = 1`), yielding a full `RamanujanPeterssonDeligneInput`. -/
theorem RamanujanPeterssonDeligneInput.ofNebentypus
    (hneben :
      ∀ (N : ℕ) [NeZero N] (k : ℤ) (_hk : 2 ≤ k)
        (χ : DirichletCharacter ℂ N) (f : RamanujanPeterssonNebentypus.HolomorphicNewform N k χ),
        ∀ p : ℕ, p.Prime → ¬ p ∣ N →
          ‖RamanujanPeterssonNebentypus.coeff f.toCuspForm p‖ ≤
            2 * (p : ℝ) ^ (((k : ℝ) - 1) / 2)) :
    RamanujanPeterssonDeligneInput where
  ramanujan_petersson_general N _ k hk f h₁ heigen p hp hpN := by
    let F : RamanujanPeterssonNebentypus.HolomorphicNewform N k 1 :=
      { toCuspForm := RamanujanPeterssonNebentypus.ofGamma0 f
        nebentypus := RamanujanPeterssonNebentypus.hasNebentypus_one_ofGamma0 f
        normalized := h₁
        heckeEigen := fun q hq hqN => by
          obtain ⟨c, hc⟩ := heigen q hq hqN
          exact ⟨c, RamanujanPeterssonNebentypus.isHeckeEigenformAt_one_ofGamma0 hq hqN hc⟩ }
    exact hneben N k hk 1 F p hp hpN
  ramanujan_petersson_nebentypus := hneben

/-- Normalized Satake/Hecke coefficient form `‖a_p(f)‖ / p^((k - 1) / 2) ≤ 2` for a
`HolomorphicNewform N k χ` at any good prime `p ∤ N`. -/
theorem RamanujanPeterssonDeligneInput.normalized_coeff_le_two
    (hRP : RamanujanPeterssonDeligneInput) {N : ℕ} [NeZero N] {k : ℤ} (hk : 2 ≤ k)
    {χ : DirichletCharacter ℂ N} (f : RamanujanPeterssonNebentypus.HolomorphicNewform N k χ)
    {p : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ N) :
    ‖RamanujanPeterssonNebentypus.coeff f.toCuspForm p‖ / (p : ℝ) ^ (((k : ℝ) - 1) / 2) ≤ 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ (((k : ℝ) - 1) / 2) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) _
  exact (div_le_iff₀ hp_pos).mpr (hRP.ramanujan_petersson_nebentypus N k hk χ f p hp hpN)

/-- Normalized Hecke eigenvalue bound `‖c‖ ≤ 2 p^((k - 1) / 2)` for any `T_p`-eigenvalue `c` of a
`HolomorphicNewform N k χ` at a good prime `p ∤ N`. -/
theorem RamanujanPeterssonDeligneInput.hecke_eigenvalue_le
    (hRP : RamanujanPeterssonDeligneInput) {N : ℕ} [NeZero N] {k : ℤ} (hk : 2 ≤ k)
    {χ : DirichletCharacter ℂ N} (f : RamanujanPeterssonNebentypus.HolomorphicNewform N k χ)
    {p : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ N) {c : ℂ}
    (hc : RamanujanPeterssonNebentypus.IsHeckeEigenformAt χ f.toCuspForm p c) :
    ‖c‖ ≤ 2 * (p : ℝ) ^ (((k : ℝ) - 1) / 2) := by
  rw [hc.eigenvalue_eq_coeff hp f.normalized]
  exact hRP.ramanujan_petersson_nebentypus N k hk χ f p hp hpN

end DeligneInput

/-- Concrete non-vacuity witness: the zero cusp form on `Γ₀(3)` lifts via `ofGamma0` to a cusp
form on `Γ₁(3)` with trivial nebentypus `1` and satisfies `IsHeckeEigenformAt` at `p = 2`. -/
example :
    HasNebentypus (1 : DirichletCharacter ℂ 3)
      (RamanujanPeterssonNebentypus.ofGamma0 (0 : CuspForm (CongruenceSubgroup.Gamma0 3) 2)) ∧
      RamanujanPeterssonNebentypus.IsHeckeEigenformAt (1 : DirichletCharacter ℂ 3)
        (RamanujanPeterssonNebentypus.ofGamma0 (0 : CuspForm (CongruenceSubgroup.Gamma0 3) 2)) 2 5 :=
  ⟨RamanujanPeterssonNebentypus.hasNebentypus_one_ofGamma0 _,
    RamanujanPeterssonNebentypus.isHeckeEigenformAt_one_ofGamma0 Nat.prime_two (by decide)
      (RamanujanPeterssonGeneral.isHeckeEigenformAt_zero 2 5)⟩

end FormalMath.ModularForms
