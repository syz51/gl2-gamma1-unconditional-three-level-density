/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import SolutionTrack1
import SolutionTrack2A
import SolutionWall

/-!
# Headline Showcase (`Headline.lean`) — Canonical Raw-Mathlib Statements of Theorems 1.1–1.3

Self-contained entry point for auditing the exact mathematical statements of the three main
theorems of *Unconditional Harmonic Unitary One-Level Density to `(-3, 3)` and All-`n` Bilinear
Off-Diagonal Decay for Dyadic-Level `Γ₁(q)` Cusp Forms via Reduced-Fraction Parseval and the
Additive Large Sieve* directly
in canonical Mathlib primitives (`nebentypusSubmodule`, `DirichletCharacter.IsPrimitive`,
`completedLStdGamma1`, `analyticOrderAt`, `MeasureTheory.integral`, `Filter.Tendsto`):

1. **`headline_thm1_one_level_density_sigma_three` (Theorem 1.1):** Completely unconditional
   (zero RH, zero GRH, zero Deligne) harmonic `Γ₁(q)` unitary 1-level density on `(-3, 3)` for
   all weights `k ≥ 2`, together with eventual `Θ(1)` harmonic family mass `≥ c_W / 40`.
2. **`headline_thm2_all_n_als_polytope` (Theorem 1.2):** Completely unconditional all-`n` (`n ≥ 1`)
   bilinear off-diagonal `Filter.Tendsto ... (nhds 0)` on `R_n^{ALS} = {2 ∑ σ_j - max_i σ_i < 3}`
   for all weights `k ≥ 2`.
3. **`headline_thm3_near_diagonal_kernel_eval` (Theorem 1.3):** Exact prime (`ℓ + 1`) and
   prime-square (`0`) evaluations of the `h = 0` near-diagonal twisted Kloosterman kernel
   `A_{M, N}(0; c)` for every prime `ℓ ∤ M N (M - N)`.

## Modeling Conventions

* **Infinite zero sum (`tsum` + `analyticOrderAt`):** Because each `L(s, f)` has infinitely many
  nontrivial zeros, the multiplicity-weighted zero sum is written directly as Mathlib's `tsum`
  (`∑'`) over `{ρ : ℂ // completedLStdGamma1 q _ f.1 ρ = 0}` with multiplicity
  `(analyticOrderAt (completedLStdGamma1 q _ f.1) ρ.1).toNat`, weighted by the raw Bochner
  Fourier–Mellin integral `∫ v : ℝ, ψ v * Complex.exp ((ρ.1 - 1 / 2) * (log Q * v))`.
* **Orthogonal basis quantification:** As documented in `lean/DEPARTURES.md`, Theorems 1.1 and 1.2
  (and the specialization `example` below) quantify universally over any finite spanning orthogonal
  normalized Hecke-newform basis `(ι, b)` of `nebentypusSubmodule q (k : ℤ) χ`.
* **Table B segregation:** Classical formalized prerequisites (Stepanov–Harcos Weil, Montgomery–
  Vaughan ALS, Atkin–Lehner–Li + Petersson `k ≥ 2`, and zero-Deligne explicit formula) live
  strictly in `Gamma1Density.KnownExternalInputs` and are never included here.
-/

set_option autoImplicit false

namespace Gamma1Density.Headline

open Complex Real Finset Filter Topology MeasureTheory Set CongruenceSubgroup
open FormalMath.ModularForms Foundations.LibGL2 Foundations.LibGL2Gamma1
open Foundations.LibGL2Gamma1.ExplicitFormula Gamma1Density Gamma1Density.Paper
open scoped Real BigOperators Classical ComplexConjugate InnerProductSpace

noncomputable section

/-- **Theorem 1.1 (Headline Showcase):** Unconditional harmonic `Γ₁(q)` unitary 1-level density
to `(-3, 3)` for all weights `k ≥ 2` (zero RH, zero GRH, zero Deligne), with `Θ(1)` family mass. -/
theorem headline_thm1_one_level_density_sigma_three {k : ℕ} (hk : 2 ≤ k) {σ c_W C_W : ℝ}
    (hσ0 : 0 < σ) (hσ3 : σ < 3) (hcW : 0 < c_W) (hcC : c_W ≤ C_W)
    {ψ : ℝ → ℂ} (hψ2 : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ)
    (heven : ∀ u : ℝ, ψ (-u) = ψ u) (hreal : ∀ u : ℝ, conj (ψ u) = ψ u)
    (hsupp : ∀ v : ℝ, σ < |v| → ψ v = 0)
    (W : ℕ → ℕ → ℝ) (hW_bd : ∀ Q : ℕ, 1 ≤ Q → ∀ q ∈ Finset.Ico Q (2 * Q),
      c_W / (Q : ℝ) ^ 2 ≤ W Q q ∧ W Q q ≤ C_W / (Q : ℝ) ^ 2)
    (ι : ℕ → (q : ℕ) → [NeZero q] → DirichletCharacter ℂ q → Type)
    (instFintype : ∀ Q q [NeZero q] χ, Fintype (ι Q q χ))
    (b : ∀ Q : ℕ, (q : ℕ) → [NeZero q] → (χ : DirichletCharacter ℂ q) →
      ι Q q χ → nebentypusSubmodule q (k : ℤ) χ)
    (hne : ∀ Q q, q ∈ Finset.Ico Q (2 * Q) → ∀ [NeZero q], ∀ χ : DirichletCharacter ℂ q,
      χ.IsPrimitive → χ (-1) = (-1 : ℂ) ^ k → ∀ i : ι Q q χ, b Q q χ i ≠ 0)
    (h1 : ∀ Q q, q ∈ Finset.Ico Q (2 * Q) → ∀ [NeZero q], ∀ χ : DirichletCharacter ℂ q,
      χ.IsPrimitive → χ (-1) = (-1 : ℂ) ^ k → ∀ i : ι Q q χ,
        RamanujanPeterssonNebentypus.coeff (b Q q χ i).1 1 = 1)
    (horth : ∀ Q q, q ∈ Finset.Ico Q (2 * Q) → ∀ [NeZero q], ∀ χ : DirichletCharacter ℂ q,
      χ.IsPrimitive → χ (-1) = (-1 : ℂ) ^ k → Pairwise fun i j => ⟪b Q q χ i, b Q q χ j⟫_ℂ = 0)
    (hspan : ∀ Q q, q ∈ Finset.Ico Q (2 * Q) → ∀ [NeZero q], ∀ χ : DirichletCharacter ℂ q,
      χ.IsPrimitive → χ (-1) = (-1 : ℂ) ^ k → Submodule.span ℂ (Set.range (b Q q χ)) = ⊤)
    (hnew : ∀ Q : ℕ, 1 ≤ Q → ∀ q ∈ Finset.Ico Q (2 * Q), ∀ [NeZero q], ∀ χ : DirichletCharacter ℂ q,
      χ.IsPrimitive → χ (-1) = (-1 : ℂ) ^ k → ∀ i : ι Q q χ,
        IsNebentypusHeckeNewform q (k : ℤ) χ (b Q q χ i)) :
    (∃ Q₀ : ℕ, ∀ Q ≥ Q₀, c_W / 40 ≤
      ‖∑ q ∈ Finset.Ico Q (2 * Q), if hq : q = 0 then (0 : ℂ) else
        letI : NeZero q := ⟨hq⟩
        (W Q q : ℂ) * ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q =>
            χ.IsPrimitive ∧ χ (-1) = (-1 : ℂ) ^ k),
          ∑ i : ι Q q χ, (harmonicWeightNebentypus q k χ (b Q q χ i) : ℂ)‖) ∧
    Tendsto (fun Q : ℕ =>
      (∑ q ∈ Finset.Ico Q (2 * Q), if hq : q = 0 then (0 : ℂ) else
        letI : NeZero q := ⟨hq⟩
        (W Q q : ℂ) * ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q =>
            χ.IsPrimitive ∧ χ (-1) = (-1 : ℂ) ^ k),
          ∑ i : ι Q q χ, (harmonicWeightNebentypus q k χ (b Q q χ i) : ℂ) *
            ∑' ρ : {ρ : ℂ // completedLStdGamma1 q (by omega) (b Q q χ i).1 ρ = 0},
              ((analyticOrderAt (completedLStdGamma1 q (by omega) (b Q q χ i).1) ρ.1).toNat : ℂ) *
                ∫ v : ℝ, ψ v * Complex.exp ((ρ.1 - 1 / 2) * ((Real.log (Q : ℝ) * v : ℝ) : ℂ))) /
      (∑ q ∈ Finset.Ico Q (2 * Q), if hq : q = 0 then (0 : ℂ) else
        letI : NeZero q := ⟨hq⟩
        (W Q q : ℂ) * ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q =>
            χ.IsPrimitive ∧ χ (-1) = (-1 : ℂ) ^ k),
          ∑ i : ι Q q χ, (harmonicWeightNebentypus q k χ (b Q q χ i) : ℂ)))
      atTop (nhds (ψ 0)) :=
  Paper.thm1_one_level_density_sigma_three hk hσ0 hσ3 hcW hcC
    hψ2 hψc heven hreal hsupp W hW_bd ι instFintype b hne h1 horth hspan hnew

/-- **Theorem 1.2 (Headline Showcase):** Unconditional all-`n` bilinear off-diagonal decay on
`R_n^{ALS}` for all weights `k ≥ 2`. -/
theorem headline_thm2_all_n_als_polytope {k n : ℕ} (hk : 2 ≤ k)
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
      atTop (nhds 0) :=
  Paper.thm2_all_n_als_polytope hk σ u j0 h_nonneg h_le h_als A Bpart hdisj_part hcov
    hCW hCα hCβ hCM hCN Qset S_M S_N M₀ N₀ hQsub hM₀_pos hN₀_pos hM₀_le hN₀_le hSM hSN hdisj_S
    W α β hW_bd hα_bd hβ_bd ι instFintype b hne h1 horth hspan

/-- **Theorem 1.3 (Headline Showcase):** Exact prime (`ℓ + 1`) and prime-square (`0`) evaluations
of the `h = 0` near-diagonal twisted Kloosterman kernel `A_{M, N}(0; c)` for `ℓ ∤ M N (M - N)`. -/
theorem headline_thm3_near_diagonal_kernel_eval :
    ∀ {M N ℓ : ℕ} (hℓ : ℓ.Prime), ¬ ℓ ∣ M → ¬ ℓ ∣ N → ¬ ℓ ∣ Int.natAbs ((M : ℤ) - (N : ℤ)) →
      haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩
      haveI : NeZero (ℓ ^ 2) := ⟨pow_ne_zero 2 hℓ.ne_zero⟩
      nearDiagKernelA0 M N ℓ = (ℓ : ℂ) + 1 ∧ nearDiagKernelA0 M N (ℓ ^ 2) = 0 :=
  Paper.thm3_near_diagonal_kernel_eval

/-! ## Specialization Witness Preserving Every Headline Conclusion -/

/-- Specialization witness instantiating EVERY conclusion of Theorems 1.1, 1.2, and 1.3 at
`k = 2`, `σ = 5/2`, `ψ = quinticBump`, growing dyadic shell `M₀(Q) = Q + 1` (`u = (1, 0)` inside
`σ = (5/2, 1/5)`), and `(M, N) = (11, 13)`, `ℓ ∈ {3, 5}`. Note that the spanning orthogonal
Hecke-newform basis `(ι, b)` remains a parameter of the specialization (not constructively built). -/
example (ι : ℕ → (q : ℕ) → [NeZero q] → DirichletCharacter ℂ q → Type)
    (instFintype : ∀ Q q [NeZero q] χ, Fintype (ι Q q χ))
    (b : ∀ Q : ℕ, (q : ℕ) → [NeZero q] → (χ : DirichletCharacter ℂ q) →
      ι Q q χ → nebentypusSubmodule q (2 : ℤ) χ)
    (hne : ∀ Q q, q ∈ Finset.Ico Q (2 * Q) → ∀ [NeZero q], ∀ χ : DirichletCharacter ℂ q,
      χ.IsPrimitive → χ (-1) = (-1 : ℂ) ^ (2 : ℕ) → ∀ i : ι Q q χ, b Q q χ i ≠ 0)
    (h1 : ∀ Q q, q ∈ Finset.Ico Q (2 * Q) → ∀ [NeZero q], ∀ χ : DirichletCharacter ℂ q,
      χ.IsPrimitive → χ (-1) = (-1 : ℂ) ^ (2 : ℕ) → ∀ i : ι Q q χ,
        RamanujanPeterssonNebentypus.coeff (b Q q χ i).1 1 = 1)
    (horth : ∀ Q q, q ∈ Finset.Ico Q (2 * Q) → ∀ [NeZero q], ∀ χ : DirichletCharacter ℂ q,
      χ.IsPrimitive → χ (-1) = (-1 : ℂ) ^ (2 : ℕ) → Pairwise fun i j => ⟪b Q q χ i, b Q q χ j⟫_ℂ = 0)
    (hspan : ∀ Q q, q ∈ Finset.Ico Q (2 * Q) → ∀ [NeZero q], ∀ χ : DirichletCharacter ℂ q,
      χ.IsPrimitive → χ (-1) = (-1 : ℂ) ^ (2 : ℕ) → Submodule.span ℂ (Set.range (b Q q χ)) = ⊤)
    (hnew : ∀ Q : ℕ, 1 ≤ Q → ∀ q ∈ Finset.Ico Q (2 * Q), ∀ [NeZero q], ∀ χ : DirichletCharacter ℂ q,
      χ.IsPrimitive → χ (-1) = (-1 : ℂ) ^ (2 : ℕ) → ∀ i : ι Q q χ,
        IsNebentypusHeckeNewform q (2 : ℤ) χ (b Q q χ i)) :
    (∃ Q₀ : ℕ, ∀ Q ≥ Q₀, (1 : ℝ) / 40 ≤
      ‖∑ q ∈ Finset.Ico Q (2 * Q), if hq : q = 0 then (0 : ℂ) else
        letI : NeZero q := ⟨hq⟩
        ((1 / (Q : ℝ) ^ 2 : ℝ) : ℂ) * ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q =>
            χ.IsPrimitive ∧ χ (-1) = (-1 : ℂ) ^ (2 : ℕ)),
          ∑ i : ι Q q χ, (harmonicWeightNebentypus q 2 χ (b Q q χ i) : ℂ)‖) ∧
    Tendsto (fun Q : ℕ =>
      (∑ q ∈ Finset.Ico Q (2 * Q), if hq : q = 0 then (0 : ℂ) else
        letI : NeZero q := ⟨hq⟩
        ((1 / (Q : ℝ) ^ 2 : ℝ) : ℂ) * ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q =>
            χ.IsPrimitive ∧ χ (-1) = (-1 : ℂ) ^ (2 : ℕ)),
          ∑ i : ι Q q χ, (harmonicWeightNebentypus q 2 χ (b Q q χ i) : ℂ) *
            ∑' ρ : {ρ : ℂ // completedLStdGamma1 q (by omega) (b Q q χ i).1 ρ = 0},
              ((analyticOrderAt (completedLStdGamma1 q (by omega) (b Q q χ i).1) ρ.1).toNat : ℂ) *
                ∫ v : ℝ, quinticBump v * Complex.exp ((ρ.1 - 1 / 2) * ((Real.log (Q : ℝ) * v : ℝ) : ℂ))) /
      (∑ q ∈ Finset.Ico Q (2 * Q), if hq : q = 0 then (0 : ℂ) else
        letI : NeZero q := ⟨hq⟩
        ((1 / (Q : ℝ) ^ 2 : ℝ) : ℂ) * ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q =>
            χ.IsPrimitive ∧ χ (-1) = (-1 : ℂ) ^ (2 : ℕ)),
          ∑ i : ι Q q χ, (harmonicWeightNebentypus q 2 χ (b Q q χ i) : ℂ)))
      atTop (nhds 1) ∧
    Tendsto (fun Q : ℕ =>
      ∑ q ∈ Finset.Ico Q (2 * Q), if hq : q = 0 then (0 : ℂ) else
        letI : NeZero q := ⟨hq⟩
        ((1 / (Q : ℝ) ^ 2 : ℝ) : ℂ) * ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q =>
            χ.IsPrimitive ∧ χ (-1) = (-1 : ℂ) ^ (2 : ℕ)),
          ∑ i : ι Q q χ, (harmonicWeightNebentypus q 2 χ (b Q q χ i) : ℂ) *
            ((∑ m ∈ ({Q + 1} : Finset ℕ), (1 / Real.sqrt ((Q + 1 : ℕ) : ℝ) : ℂ) *
                conj (normHeckeCoeffGamma1 (b Q q χ i).1 m)) *
             (∑ m ∈ ({1} : Finset ℕ), (1 : ℂ) * normHeckeCoeffGamma1 (b Q q χ i).1 m)))
      atTop (nhds 0) ∧
    (nearDiagKernelA0 11 13 3 = 4 ∧ nearDiagKernelA0 11 13 (3 ^ 2) = 0 ∧
      nearDiagKernelA0 11 13 5 = 6 ∧ nearDiagKernelA0 11 13 (5 ^ 2) = 0) := by
  have hsupp : ∀ v : ℝ, (5 / 2 : ℝ) < |v| → quinticBump v = 0 := fun v hv => by
    rw [lt_abs] at hv
    rcases hv with h | h
    · simp [quinticBump, quinticBumpReal,
        halfSplitCutoff_eq_zero_of_le (by linarith : -v + 1 ≤ -(1 / 2 : ℝ))]
    · simp [quinticBump, quinticBumpReal,
        halfSplitCutoff_eq_zero_of_le (by linarith : v + 1 ≤ -(1 / 2 : ℝ))]
  have hT1 := headline_thm1_one_level_density_sigma_three (k := 2) le_rfl (σ := 5 / 2)
    (c_W := 1) (C_W := 1) (by norm_num) (by norm_num) zero_lt_one le_rfl
    contDiff_quinticBump hasCompactSupport_quinticBump quinticBump_even quinticBump_real hsupp
    (fun Q _ => 1 / (Q : ℝ) ^ 2) (fun _ _ _ _ => ⟨le_rfl, le_rfl⟩)
    ι instFintype b hne h1 horth hspan hnew
  have hT2 := headline_thm2_all_n_als_polytope (k := 2) (n := 2) le_rfl
    ![(5 / 2 : ℝ), 1 / 5] ![(1 : ℝ), 0] 0 (fun j => by fin_cases j <;> norm_num)
    (fun j => by fin_cases j <;> norm_num) (by norm_num [Fin.sum_univ_two])
    {0} {1} (by decide) (by ext j; fin_cases j <;> simp)
    (C_W := 1) (C_α := 1) (C_β := 1) (C_M := 2) (C_N := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun Q => Finset.Ico Q (2 * Q)) (fun Q => {Q + 1}) (fun _ => {1}) (fun Q => Q + 1) (fun _ => 1)
    (fun _ _ => Finset.Subset.refl _) (fun Q _ => by omega) (fun _ _ => le_rfl)
    (fun Q hQ => by
      simp only [Finset.sum_singleton, Matrix.cons_val_zero, Real.rpow_one]
      have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
      push_cast; linarith)
    (fun Q _ => by simp)
    (fun Q _ => by intro x hx; obtain rfl := Finset.mem_singleton.mp hx; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    (fun _ _ => by intro x hx; obtain rfl := Finset.mem_singleton.mp hx; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    (fun Q hQ => by rw [Finset.disjoint_singleton]; omega)
    (fun Q _ => ((1 / (Q : ℝ) ^ 2 : ℝ) : ℂ)) (fun _ _ => (1 : ℂ))
    (fun Q _ => (1 / Real.sqrt ((Q + 1 : ℕ) : ℝ) : ℂ))
    (fun Q _ _ _ => by simp)
    (fun _ _ _ _ => by simp)
    (fun Q _ _ _ => by
      rw [one_div, one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)])
    ι instFintype b hne h1 horth hspan
  have hk3 := headline_thm3_near_diagonal_kernel_eval (M := 11) (N := 13) (ℓ := 3)
    (by decide) (by decide) (by decide) (by decide)
  have hk5 := headline_thm3_near_diagonal_kernel_eval (M := 11) (N := 13) (ℓ := 5)
    (by decide) (by decide) (by decide) (by decide)
  have ht := hT1.2
  rw [quinticBump_zero] at ht
  exact ⟨hT1.1, ht, hT2, hk3.1.trans (by norm_num), hk3.2, hk5.1.trans (by norm_num), hk5.2⟩

end

end Gamma1Density.Headline
