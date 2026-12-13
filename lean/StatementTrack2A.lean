/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Foundations.LibGL2Gamma1.ReducedFractionPetersson
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic

/-!
# Proof-Free Specification — Shard 2: Unconditional All-`n` Bilinear Off-Diagonal Decay on `R_n^{ALS}`

Comparator challenge module for Shard 2 (`lean/comparator-track2a.json`), stating
`Gamma1Density.Paper.thm2_all_n_als_polytope` (Theorem 1.2).
-/

set_option autoImplicit false

namespace Gamma1Density.Paper

open Complex Real Finset Filter Topology MeasureTheory Set CongruenceSubgroup
open FormalMath.ModularForms Foundations.LibGL2 Foundations.LibGL2Gamma1
open scoped Real BigOperators Classical ComplexConjugate InnerProductSpace

noncomputable section

/-- **Theorem 1.2 (Unconditional All-`n` Bilinear Off-Diagonal Decay on `R_n^{ALS}`, All `k ≥ 2`):**
For every weight `k ≥ 2`, every `n ≥ 1`, every support vector `σ ∈ R_n^{ALS}`
(`2 ∑ σ_j - σ_{j0} < 3`), and every bipartition `A ⊔ B = univ`, the harmonic bilinear
off-diagonal sum over disjoint dyadic shells converges unconditionally to `0` as `Q → ∞`. -/
theorem thm2_all_n_als_polytope {k n : ℕ} (hk : 2 ≤ k)
    (σ u : Fin n → ℝ) (j0 : Fin n) (h_nonneg : ∀ j, 0 ≤ u j) (h_le : ∀ j, u j ≤ σ j)
    (h_als : 2 * Finset.univ.sum σ - σ j0 < 3)
    (A Bpart : Finset (Fin n)) (hdisj_part : Disjoint A Bpart) (hcov : A ∪ Bpart = Finset.univ)
    {C_W C_α C_β C_M C_N : ℝ} (hCW : 0 ≤ C_W) (hCα : 0 ≤ C_α) (hCβ : 0 ≤ C_β)
    (hCM : 1 ≤ C_M) (hCN : 1 ≤ C_N)
    (Qset S_M S_N : ℕ → Finset ℕ) (M₀ N₀ : ℕ → ℕ)
    (hQsub : ∀ Q : ℕ, 1 ≤ Q → Qset Q ⊆ Finset.Ico Q (2 * Q))
    (hM₀_pos : ∀ Q : ℕ, 1 ≤ Q → 1 ≤ M₀ Q) (hN₀_pos : ∀ Q : ℕ, 1 ≤ Q → 1 ≤ N₀ Q)
    (hM₀_le : ∀ Q : ℕ, 1 ≤ Q → (M₀ Q : ℝ) ≤ C_M * (Q : ℝ) ^ (A.sum u))
    (hN₀_le : ∀ Q : ℕ, 1 ≤ Q → (N₀ Q : ℝ) ≤ C_N * (Q : ℝ) ^ (Bpart.sum u))
    (hSM : ∀ Q : ℕ, 1 ≤ Q → S_M Q ⊆ Finset.Ico (M₀ Q) (2 * M₀ Q))
    (hSN : ∀ Q : ℕ, 1 ≤ Q → S_N Q ⊆ Finset.Ico (N₀ Q) (2 * N₀ Q))
    (hdisj_S : ∀ Q : ℕ, 1 ≤ Q → Disjoint (S_M Q) (S_N Q))
    (W α β : ℕ → ℕ → ℂ)
    (hW_bd : ∀ Q : ℕ, 1 ≤ Q → ∀ q ∈ Qset Q, ‖W Q q‖ ≤ C_W / (Q : ℝ) ^ 2)
    (hα_bd : ∀ Q : ℕ, 1 ≤ Q → ∀ m ∈ S_N Q, ‖α Q m‖ ≤ C_α / Real.sqrt (N₀ Q : ℝ))
    (hβ_bd : ∀ Q : ℕ, 1 ≤ Q → ∀ m ∈ S_M Q, ‖β Q m‖ ≤ C_β / Real.sqrt (M₀ Q : ℝ))
    (ι : ℕ → (q : ℕ) → [NeZero q] → DirichletCharacter ℂ q → Type)
    (instFintype : ∀ Q q [NeZero q] χ, Fintype (ι Q q χ))
    (b : ∀ Q : ℕ, (q : ℕ) → [NeZero q] → (χ : DirichletCharacter ℂ q) →
      ι Q q χ → nebentypusSubmodule q (k : ℤ) χ)
    (hne : ∀ Q q, q ∈ Qset Q → ∀ [NeZero q], ∀ χ : DirichletCharacter ℂ q,
      χ.IsPrimitive → χ (-1) = (-1 : ℂ) ^ k → ∀ i : ι Q q χ, b Q q χ i ≠ 0)
    (h1 : ∀ Q q, q ∈ Qset Q → ∀ [NeZero q], ∀ χ : DirichletCharacter ℂ q,
      χ.IsPrimitive → χ (-1) = (-1 : ℂ) ^ k → ∀ i : ι Q q χ,
        RamanujanPeterssonNebentypus.coeff (b Q q χ i).1 1 = 1)
    (horth : ∀ Q q, q ∈ Qset Q → ∀ [NeZero q], ∀ χ : DirichletCharacter ℂ q,
      χ.IsPrimitive → χ (-1) = (-1 : ℂ) ^ k → Pairwise fun i j => ⟪b Q q χ i, b Q q χ j⟫_ℂ = 0)
    (hspan : ∀ Q q, q ∈ Qset Q → ∀ [NeZero q], ∀ χ : DirichletCharacter ℂ q,
      χ.IsPrimitive → χ (-1) = (-1 : ℂ) ^ k → Submodule.span ℂ (Set.range (b Q q χ)) = ⊤) :
    Tendsto (fun Q : ℕ =>
      ∑ q ∈ Qset Q, if hq : q = 0 then (0 : ℂ) else
        letI : NeZero q := ⟨hq⟩
        W Q q * ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q =>
            χ.IsPrimitive ∧ χ (-1) = (-1 : ℂ) ^ k),
          ∑ i : ι Q q χ, (harmonicWeightNebentypus q k χ (b Q q χ i) : ℂ) *
            ((∑ m ∈ S_M Q, β Q m * conj (normHeckeCoeffGamma1 (b Q q χ i).1 m)) *
             (∑ m ∈ S_N Q, α Q m * normHeckeCoeffGamma1 (b Q q χ i).1 m)))
      atTop (nhds 0) := by
  sorry

end

end Gamma1Density.Paper
