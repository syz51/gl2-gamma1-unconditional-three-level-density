/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Gamma1Density.HeadlineTheorems
import Mathlib.Tactic

/-!
# Certified Solution — Shard 1: Unconditional `(-3, 3)` One-Level Density & Multi-Divisor Parseval

Zero-`sorry` implementation matching `StatementTrack1.lean` identically (`lean/comparator-track1.json`).
-/

set_option autoImplicit false

namespace Gamma1Density.Paper

open Complex Real Finset Filter Topology MeasureTheory Set CongruenceSubgroup
open FormalMath.ModularForms Foundations.LibGL2 Foundations.LibGL2Gamma1
open Foundations.LibGL2Gamma1.ExplicitFormula Gamma1Density
open scoped Real BigOperators Classical ComplexConjugate InnerProductSpace

noncomputable section

theorem thm1_one_level_density_sigma_three {k : ℕ} (hk : 2 ≤ k) {σ c_W C_W : ℝ}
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
  (Gamma1Density.thm1_one_level_density_sigma_three hk hσ0 hσ3 hcW hcC
    hψ2 hψc heven hreal hsupp W hW_bd ι instFintype b hne h1 horth hspan hnew).2

theorem prop_multi_divisor_parseval_and_shell_l2
    (Qset : Finset ℕ) (hQset : ∀ q ∈ Qset, 1 ≤ q) (k m_pet m_chi : ℕ) (W : ℕ → ℂ) :
    (∀ {q' : ℕ} [NeZero q'],
      ∑ y : (ZMod q')ˣ, ‖reducedFractionCoeff Qset k m_pet m_chi W y‖ ^ 2 =
        ((q'.totient : ℝ) / (q' : ℝ) ^ 2) *
          ∑ q ∈ Qset.filter (fun q => q ∣ q'), ‖W q‖ ^ 2 *
            ∑ χ ∈ primParityChars q k, ‖χ (m_chi : ZMod q)‖ ^ 2) ∧
    (∀ {Q' : ℕ}, 1 ≤ Q' →
      ∑ q' ∈ Finset.Ico Q' (2 * Q'), reducedFractionShellMass Qset k m_pet m_chi W q' ≤
        2 * ∑ q ∈ Qset, ‖W q‖ ^ 2) :=
  ⟨fun {q'} _ => (gamma1_exact_multi_divisor_parseval Qset k m_pet m_chi W (q' := q')).1,
   fun hQ' => gamma1_dyadic_shell_l2_bound hQ' hQset k m_pet m_chi W⟩

end

end Gamma1Density.Paper
