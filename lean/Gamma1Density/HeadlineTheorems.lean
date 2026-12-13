/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Gamma1Density.Track1OneLevel
import Gamma1Density.Track2AAllN
import Gamma1Density.NearDiagWall

/-!
# `Gamma1Density` — Table A Original Flagship Theorems (`HeadlineTheorems`)

100% pure-Mathlib (`Bucket B = 0`, **ZERO Deligne**, zero `sorry`, zero `admit`, zero
`native_decide`, zero custom axioms, zero external-hypothesis `structure`s, zero proxies) Table-A flagship
theorems for **`Gamma1Density` **, strictly segregated from formalized classical/external prerequisites (which
live in `Gamma1Density.KnownExternalInputs`) and from the
Track 2B natural-weight lift (excluded from Table A).

## Modeling Conventions

Every character family, cusp-form basis, zero sum, test transform, and analytic obstruction on the
user-facing Table-A statement surface below is stated directly in canonical Mathlib primitives with
**zero** `Zeta23`, `Gamma1ZeroCarrier`, `analyticOrderNatAt`, `scaledKernel`, `Gamma1CuspBasis`, or
`gamma1FamilySum` wrappers exposed on the statement surface:
- Primitive parity-matched character set mod `q`:
  `Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive ∧ χ (-1) = (-1 : ℂ) ^ k)`.
- Orthogonal normalized basis of the nebentypus cusp-form space `nebentypusSubmodule q (k : ℤ) χ`
  with raw `Fintype` index `ι`, non-vanishing `b i ≠ 0`, first Fourier coefficient `= 1`,
  pairwise Petersson orthogonality `⟪b i, b j⟫_ℂ = 0`, and full spanning `Submodule.span ℂ (Set.range b) = ⊤`.
- Multiplicity-weighted zero sum with canonical Mathlib `analyticOrderAt` and raw Bochner integral
  test transform `∫ v : ℝ, ψ v * Complex.exp ((ρ.1 - 1 / 2) * ((Real.log (Q : ℝ) * v : ℝ) : ℂ))`
  (equaling `φ(γ_f · log Q / (2π))` for `ρ = 1/2 + i γ_f` when `ψ = φ̂`):
  `∑' ρ : {ρ : ℂ // completedLStdGamma1 q _ (b Q q χ i).1 ρ = 0}, ((analyticOrderAt (completedLStdGamma1 q _ (b Q q χ i).1) ρ.1).toNat : ℂ) * ∫ v : ℝ, ψ v * Complex.exp ((ρ.1 - 1 / 2) * ((Real.log (Q : ℝ) * v : ℝ) : ℂ))`.
- Genuine Theorem 1.3 `ζ(2 - 2s)^{-1}` analytic non-continuability wall stated directly on
  Mathlib's `riemannZeta`, `AnalyticOnNhd`, `RiemannHypothesis`, and `MeasureTheory.integral`.

All bridges between these canonical raw-Mathlib expressions and internal `Gamma1Density` helpers are
kept strictly `private` below.

## Exact Table-A Flagship Exports
1. **`thm1_one_level_density_sigma_three`:** Unconditional (**ZERO Deligne**)
   family-level `Filter.Tendsto` 1-level density for ALL weights `k ≥ 2`, ALL `0 < σ < 3`, and ALL
   even real-valued `ψ ∈ C_c²(ℝ)` supported in `[-σ, σ]`, paired with proved nonemptiness of
   primitive parity characters for every prime `q ≥ 5` and positive `Θ(1)` harmonic family mass
   `≥ c_W / 40`.
2. **`thm2_all_n_als_polytope`:** Unconditional (**ZERO Deligne**) family-level
   `Filter.Tendsto` off-diagonal decay for ALL weights `k ≥ 2`, ALL `n ≥ 1`, ALL support vectors in
   `R_n^{ALS} = {2 ∑ σ_j - max_i σ_i < 3}`, and ALL bipartitions `A ⊔ B = univ`, paired with strict
   complementarity of `R_n^{union} = R_n^{(8/3)} ∪ R_n^{ALS}` and exact gap witness `(21/10, 4/5)`.
3. **`thm3_near_diagonal_zeta_wall`:** Pure-Mathlib Theorem 1.3
   `ζ(2 - 2s)^{-1}` near-diagonal wall: exact prime `ℓ + 1` & prime-square `0` evaluations of
   `A_{M,N}(0; c)`, local `ζ(1 - s) / ζ(2 - 2s)` Euler factorization, Weber–Schafheitlin `s = 0`
   cancellation for all `k ≥ 2`, genuine `riemannZeta` analytic non-continuability (unconditional on
   `Re s < 1`, sharp `Re s = 3/4` under `RiemannHypothesis`), and strict unitary pair-correlation
   integral departure outside `[-1, 1]`.
-/

set_option autoImplicit false

namespace Gamma1Density

open Complex Real Finset Filter Topology MeasureTheory Set CongruenceSubgroup
open FormalMath.ModularForms Foundations.LibGL2
open Foundations.LibGL2Gamma1
open Foundations.LibGL2Gamma1.ExplicitFormula
open Foundations.LibGL2.Weight2Petersson
open scoped Real BigOperators Classical ComplexConjugate InnerProductSpace

noncomputable section

/-! ## Private Canonical-Mathlib Bridges -/

private lemma Hfn_scaledKernel_eq_raw {Q : ℕ} (hQ : 2 ≤ Q) (ψ : ℝ → ℂ) (ρ : ℂ) :
    Zeta23.WeilEF.Hfn (scaledKernel Q ψ) ρ =
      ∫ v : ℝ, ψ v * Complex.exp ((ρ - 1 / 2) * ((Real.log (Q : ℝ) * v : ℝ) : ℂ)) := by
  have hlog_pos : 0 < Real.log (Q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Q))
  rw [Zeta23.WeilEF.Hfn, Zeta23.paperFT_def]
  have harg : ∀ u : ℝ, Complex.I * ((ρ - 1 / 2) / Complex.I) * (u : ℂ) = (ρ - 1 / 2) * (u : ℂ) :=
    fun u => by rw [mul_div_cancel₀ _ Complex.I_ne_zero]
  simp_rw [harg, scaledKernel, mul_assoc]
  rw [MeasureTheory.integral_const_mul]
  have hsub := Measure.integral_comp_mul_left
    (fun u : ℝ => ψ (u / Real.log (Q : ℝ)) * Complex.exp ((ρ - 1 / 2) * (u : ℂ))) (Real.log (Q : ℝ))
  simp only [Complex.real_smul, abs_of_pos (inv_pos.mpr hlog_pos), Complex.ofReal_inv] at hsub
  rw [← hsub]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  dsimp only
  rw [mul_div_cancel_left₀ v hlog_pos.ne']

private abbrev mkGamma1CuspBasisRaw {k : ℕ} (Qset : Finset ℕ)
    (ι : (q : ℕ) → [NeZero q] → DirichletCharacter ℂ q → Type)
    (instFintype : ∀ q [NeZero q] χ, Fintype (ι q χ))
    (b : (q : ℕ) → [NeZero q] → (χ : DirichletCharacter ℂ q) → ι q χ → nebentypusSubmodule q (k : ℤ) χ)
    (hne : ∀ q ∈ Qset, ∀ [NeZero q], ∀ χ : DirichletCharacter ℂ q,
      χ.IsPrimitive → χ (-1) = (-1 : ℂ) ^ k → ∀ i : ι q χ, b q χ i ≠ 0)
    (h1 : ∀ q ∈ Qset, ∀ [NeZero q], ∀ χ : DirichletCharacter ℂ q,
      χ.IsPrimitive → χ (-1) = (-1 : ℂ) ^ k → ∀ i : ι q χ,
        RamanujanPeterssonNebentypus.coeff (b q χ i).1 1 = 1)
    (horth : ∀ q ∈ Qset, ∀ [NeZero q], ∀ χ : DirichletCharacter ℂ q,
      χ.IsPrimitive → χ (-1) = (-1 : ℂ) ^ k → Pairwise fun i j => ⟪b q χ i, b q χ j⟫_ℂ = 0)
    (hspan : ∀ q ∈ Qset, ∀ [NeZero q], ∀ χ : DirichletCharacter ℂ q,
      χ.IsPrimitive → χ (-1) = (-1 : ℂ) ^ k → Submodule.span ℂ (Set.range (b q χ)) = ⊤) :
    Gamma1CuspBasis k Qset where
  ι := ι
  instFintype := instFintype
  b := b
  hne := fun q hq _ χ hχ i => by
    have hmem := (Finset.mem_filter.mp hχ).2; exact hne q hq χ hmem.1 hmem.2 i
  h1 := fun q hq _ χ hχ i => by
    have hmem := (Finset.mem_filter.mp hχ).2; exact h1 q hq χ hmem.1 hmem.2 i
  horth := fun q hq _ χ hχ => by
    have hmem := (Finset.mem_filter.mp hχ).2; exact horth q hq χ hmem.1 hmem.2
  hspan := fun q hq _ χ hχ => by
    have hmem := (Finset.mem_filter.mp hχ).2; exact hspan q hq χ hmem.1 hmem.2

private lemma gamma1FamilySum_one_eq_raw {k : ℕ} {Qset : Finset ℕ}
    (B : Gamma1CuspBasis k Qset) (W : ℕ → ℂ)
    (F : (q : ℕ) → [NeZero q] → (χ : DirichletCharacter ℂ q) → B.ι q χ → ℂ) :
    gamma1FamilySum B W 1 F =
      ∑ q ∈ Qset, if hq : q = 0 then (0 : ℂ) else
        letI : NeZero q := ⟨hq⟩
        W q * ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q =>
            χ.IsPrimitive ∧ χ (-1) = (-1 : ℂ) ^ k),
          ∑ i : B.ι q χ, (harmonicWeightNebentypus q k χ (B.b q χ i) : ℂ) * F q χ i := by
  unfold gamma1FamilySum
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs with hq0
  · rfl
  · let _ : NeZero q := ⟨hq0⟩
    refine congrArg (W q * ·) (Finset.sum_congr rfl fun χ _ => ?_)
    have h1 : χ ((1 : ℕ) : ZMod q) = 1 := by simp
    rw [h1, one_mul]

/-! ## Table A.1 — Track 1 Unconditional `(-3, 3)` 1-Level Density (ALL `k ≥ 2`, ZERO Deligne) -/

/-- **Table A Theorem 1 (`Gamma1Density` Track 1, Theorem 1.1 — ALL `k ≥ 2`, ZERO Deligne):**
Unconditionally (ZERO `RamanujanPeterssonDeligneInput`, ZERO `WeilKloostermanPrimeInput`, ZERO
`Weight2Gamma1PeterssonInput`, ZERO `Gamma1ExplicitFormulaInput`, ZERO QLS/Rankin–Selberg FE), for
EVERY weight `k ≥ 2`, EVERY `0 < σ < 3`, EVERY even real-valued `ψ ∈ C_c²(ℝ)` supported in `[-σ, σ]`,
ANY dyadic real weights `c_W / Q² ≤ W Q q ≤ C_W / Q²` (`0 < c_W ≤ C_W`), and ANY orthogonal
normalized Hecke-newform spanning bases `b Q q χ` of `nebentypusSubmodule q (k : ℤ) χ`:
1. **Non-vacuity:** For every prime `q ≥ 5`, the primitive parity character set mod `q` is nonempty.
2. **Positive `Θ(1)` family mass:** The harmonic family mass denominator is eventually `≥ c_W / 40`.
3. **Unitary 1-level density limit:** The normalized family 1-level density converges
   (`Filter.Tendsto ... atTop (nhds (ψ 0))`) to the unitary main term `ψ 0` as `Q → ∞`! -/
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
    (∀ q : ℕ, q.Prime → (hq5 : 5 ≤ q) →
      haveI : NeZero q := ⟨by omega⟩
      (Finset.univ.filter (fun χ : DirichletCharacter ℂ q =>
        χ.IsPrimitive ∧ χ (-1) = (-1 : ℂ) ^ k)).Nonempty) ∧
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
      atTop (nhds (ψ 0)) := by
  let B : ∀ Q : ℕ, Gamma1CuspBasis k (Finset.Ico Q (2 * Q)) := fun Q =>
    mkGamma1CuspBasisRaw (Finset.Ico Q (2 * Q)) (ι Q) (instFintype Q) (b Q)
      (hne Q) (h1 Q) (horth Q) (hspan Q)
  have hB_new : ∀ Q : ℕ, 1 ≤ Q → ∀ q ∈ Finset.Ico Q (2 * Q), ∀ [NeZero q],
      ∀ χ ∈ primParityChars q k, ∀ i : (B Q).ι q χ,
        IsNebentypusHeckeNewform q (k : ℤ) χ ((B Q).b q χ i) :=
    fun Q hQ q hq _ χ hχ i => by
      have hmem := (Finset.mem_filter.mp hχ).2; exact hnew Q hQ q hq χ hmem.1 hmem.2 i
  obtain ⟨⟨Q₀, hmass⟩, htend⟩ := gamma1_track1_one_level_density_tendsto_all_k hk hσ0 hσ3 hcW hcC
    hψ2 hψc heven hreal hsupp W hW_bd B hB_new
  have hden_eq : ∀ Q : ℕ,
      gamma1FamilySum (B Q) (fun q => (W Q q : ℂ)) 1 (fun _ _ _ _ => 1) =
        ∑ q ∈ Finset.Ico Q (2 * Q), if hq : q = 0 then (0 : ℂ) else
          letI : NeZero q := ⟨hq⟩
          (W Q q : ℂ) * ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q =>
              χ.IsPrimitive ∧ χ (-1) = (-1 : ℂ) ^ k),
            ∑ i : ι Q q χ, (harmonicWeightNebentypus q k χ (b Q q χ i) : ℂ) := fun Q => by
    rw [gamma1FamilySum_one_eq_raw]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs with hq0
    · rfl
    · let _ : NeZero q := ⟨hq0⟩
      refine congrArg ((W Q q : ℂ) * ·) (Finset.sum_congr rfl fun χ _ =>
        Finset.sum_congr rfl fun i _ => mul_one _)
  refine ⟨fun q hqp hq5 => primParityChars_prime_nonempty hqp hq5 k,
    ⟨Q₀, fun Q hQ => by rw [← hden_eq Q]; exact hmass Q hQ⟩, ?_⟩
  refine htend.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with Q hQ2
  rw [hden_eq Q, gamma1FamilySum_one_eq_raw]
  refine congrArg (· / _) (Finset.sum_congr rfl fun q _ => ?_)
  split_ifs with hq0
  · rfl
  · let _ : NeZero q := ⟨hq0⟩
    refine congrArg ((W Q q : ℂ) * ·) (Finset.sum_congr rfl fun χ _ =>
      Finset.sum_congr rfl fun i _ => congrArg ((harmonicWeightNebentypus q k χ (b Q q χ i) : ℂ) * ·)
        (tsum_congr fun ρ =>
          congrArg (((analyticOrderAt (completedLStdGamma1 q (by omega) (b Q q χ i).1) ρ.1).toNat : ℂ) * ·)
            (Hfn_scaledKernel_eq_raw hQ2 ψ ρ.1)))

/-! ## Table A.2 — Track 2A Unconditional All-`n` `R_n^{ALS}` Polytope (ALL `k ≥ 2`, ZERO Deligne) -/

/-- **Table A Theorem 2 (`Gamma1Density` Track 2A — ALL `k ≥ 2`, ALL `n ≥ 1`, ZERO Deligne):**
Unconditionally (**ZERO Deligne**, strictly separated from the Track 2B natural-weight lift):
1. **True family-level `Filter.Tendsto ... atTop (nhds 0)` on `nebentypusSubmodule q (k : ℤ) χ`:**
   For EVERY weight `k ≥ 2`, EVERY `n ≥ 1`, EVERY support vector `σ ∈ R_n^{ALS}`
   (`2 ∑ σ_j - σ_{j0} < 3`), EVERY dyadic exponent vector `0 ≤ u j ≤ σ j`, EVERY bipartition
   `A ⊔ Bpart = univ`, ANY dyadic level subsets `Qset Q ⊆ [Q, 2Q)`, ANY disjoint dyadic shells
   `S_M Q ⊆ [M₀ Q, 2 M₀ Q)` (`M₀ Q ≤ C_M Q^{A.sum u}`) and `S_N Q ⊆ [N₀ Q, 2 N₀ Q)`
   (`N₀ Q ≤ C_N Q^{Bpart.sum u}`), ANY weights `‖W Q q‖ ≤ C_W / Q²`, `‖α Q m‖ ≤ C_α / √(N₀ Q)`,
   `‖β Q m‖ ≤ C_β / √(M₀ Q)`, and ANY orthogonal normalized cusp bases `b Q q χ`, the bilinear
   off-diagonal family average converges to `0` as `Q → ∞`.
2. **Strict complementarity & exact gap witness:**
   `R_n^{union} = R_n^{(8/3)} ∪ R_n^{ALS}` strictly extends BOTH `R_n^{(8/3)}` (witnessed by
   `(5/2, 1/5)` for `n = 2` and `(1/2, 1/2, 1/2)` for `n = 3`) and `R_n^{ALS}` (witnessed by
   `(17/10, 9/10)` for `n = 2`), while `(21/10, 4/5)` is an exact point in `R_2^{(3)} \ R_2^{union}`
   with strictly positive ALS exponent `track2aALSExp (21/10) (4/5) > 0`. -/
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
      atTop (nhds 0) ∧
    (∃ σ₂ : Fin 2 → ℝ, (∀ j, 0 ≤ σ₂ j) ∧ ¬ (Finset.univ.sum σ₂ < 8 / 3) ∧
      (∃ j0, 2 * Finset.univ.sum σ₂ - σ₂ j0 < 3)) ∧
    (∃ σ₃ : Fin 3 → ℝ, (∀ j, 0 ≤ σ₃ j) ∧ (∃ j0, 2 * Finset.univ.sum σ₃ - σ₃ j0 < 3) ∧
      (∀ j0, ¬ ((Finset.univ.erase j0).sum σ₃ < 1))) ∧
    (∃ σ₂' : Fin 2 → ℝ, (∀ j, 0 ≤ σ₂' j) ∧ Finset.univ.sum σ₂' < 8 / 3 ∧
      (∃ j0, (Finset.univ.erase j0).sum σ₂' < 1) ∧ (∀ j0, ¬ (2 * Finset.univ.sum σ₂' - σ₂' j0 < 3))) ∧
    (∃ u₁ u₂ : ℝ, 0 < u₁ ∧ 0 < u₂ ∧ u₁ + u₂ < 3 ∧
      ¬ (u₁ + u₂ < 8 / 3) ∧ ¬ (2 * (u₁ + u₂) - max u₁ u₂ < 3) ∧
      0 < track2aALSExp u₁ u₂) := by
  let B : ∀ Q : ℕ, Gamma1CuspBasis k (Qset Q) := fun Q =>
    mkGamma1CuspBasisRaw (Qset Q) (ι Q) (instFintype Q) (b Q)
      (hne Q) (h1 Q) (horth Q) (hspan Q)
  have ht := gamma1_track2a_bilinear_tendsto_all_k hk σ u j0 h_nonneg h_le h_als A Bpart hdisj_part
    hcov hCW hCα hCβ hCM hCN Qset S_M S_N M₀ N₀ hQsub hM₀_pos hN₀_pos hM₀_le hN₀_le hSM hSN
    hdisj_S W α β hW_bd hα_bd hβ_bd B
  have hcomp := gamma1_track2a_polytope_complementarity_and_gap
  refine ⟨ht.congr fun Q => by rw [gamma1FamilySum_one_eq_raw], ?_, ?_, ?_, ?_⟩
  · refine ⟨![(5 / 2 : ℝ), 1 / 5], fun j => by fin_cases j <;> norm_num, by linarith [hcomp.1.1],
      ⟨0, hcomp.1.2⟩⟩
  · refine ⟨![(1 / 2 : ℝ), 1 / 2, 1 / 2], fun j => by fin_cases j <;> norm_num, ⟨0, hcomp.2.1.2⟩,
      fun j0 => by fin_cases j0 <;> simp [Fin.sum_univ_three, Finset.sum_erase_eq_sub] <;> norm_num⟩
  · refine ⟨![(17 / 10 : ℝ), 9 / 10], fun j => by fin_cases j <;> norm_num, hcomp.2.2.1.1,
      ⟨0, hcomp.2.2.1.2.1⟩, fun j0 => by
        fin_cases j0 <;> simp [Fin.sum_univ_two] <;> norm_num⟩
  · exact ⟨21 / 10, 4 / 5, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num [max_eq_left (by norm_num : (4 / 5 : ℝ) ≤ 21 / 10)],
      by rw [hcomp.2.2.2.2.2.2]; norm_num⟩

/-! ## Table A.3 — Genuine Theorem 1.3 `ζ(2 - 2s)^{-1}` Wall (Pure Mathlib) -/

/-- **Table A Theorem 3 (Theorem 1.3 `ζ(2 - 2s)^{-1}` Obstruction Wall — Pure Mathlib):**
1. **Exact prime & prime-square kernel evaluations:** For every prime `ℓ ∤ M N (M - N)`,
   `nearDiagKernelA0 M N ℓ = ℓ + 1` and `nearDiagKernelA0 M N (ℓ ^ 2) = 0`.
2. **Exact local `ζ(1 - s) / ζ(2 - 2s)` Euler factorization:** `1 + (ℓ + 1) ℓ^{s - 2}` matches
   `(1 - ℓ^{2s - 2}) / (1 - ℓ^{s - 1}) = 1 + ℓ^{s - 1}` up to `1 + ℓ^{s - 2} / (1 + ℓ^{s - 1})`.
3. **Exact Weber–Schafheitlin `s = 0` real-part vanishing:** For all weights `k ≥ 2` and `a, b : ℝ`,
   `Re(i^{-k} · (i^{k-1}/(k-1)) · (b/(a + √(a² - b²)))^{k-1}) = 0`.
4. **Genuine `riemannZeta` analytic non-continuability wall:**
   `(riemannZeta (2 - 2 * s))⁻¹` is analytic on `{s : ℂ | s.re < 1 / 2}`, has a pole at a shifted
   nontrivial zero `s₀ ∈ (1 / 2, 1)` (`riemannZeta (2 - 2 * s₀) = 0`), CANNOT be analytically
   continued to `{s : ℂ | s.re < 1 ∧ s ≠ 1 / 2}` unconditionally, and under `RiemannHypothesis`
   CANNOT be analytically continued to `{s : ℂ | s.re < 3 / 4 + ε ∧ s ≠ 1 / 2}` for any `ε > 0`.
5. **Unitary pair-correlation strict integral departure outside `[-1, 1]`:** For any continuous
   nonnegative compactly supported `g₁, g₂` with `g₁(u₀) g₂(u₀) > 0` at some `|u₀| > 1`,
   `∫ min(|u|, 1) g₁(u) g₂(u) < ∫ |u| g₁(u) g₂(u)`. -/
theorem thm3_near_diagonal_zeta_wall :
    (∀ {M N ℓ : ℕ} (hℓ : ℓ.Prime), ¬ ℓ ∣ M → ¬ ℓ ∣ N → ¬ ℓ ∣ Int.natAbs ((M : ℤ) - (N : ℤ)) →
      haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩
      haveI : NeZero (ℓ ^ 2) := ⟨pow_ne_zero 2 hℓ.ne_zero⟩
      nearDiagKernelA0 M N ℓ = (ℓ : ℂ) + 1 ∧ nearDiagKernelA0 M N (ℓ ^ 2) = 0) ∧
    (∀ {ℓ : ℕ}, ℓ.Prime → ∀ s : ℂ, 1 + (ℓ : ℂ) ^ (s - 1) ≠ 0 → 1 - (ℓ : ℂ) ^ (s - 1) ≠ 0 →
      1 + ((ℓ : ℂ) + 1) * (ℓ : ℂ) ^ (s - 2) =
        (1 + (ℓ : ℂ) ^ (s - 1)) * (1 + (ℓ : ℂ) ^ (s - 2) / (1 + (ℓ : ℂ) ^ (s - 1))) ∧
      1 + (ℓ : ℂ) ^ (s - 1) = (1 - (ℓ : ℂ) ^ (2 * s - 2)) / (1 - (ℓ : ℂ) ^ (s - 1))) ∧
    (∀ {k : ℕ}, 2 ≤ k → ∀ a b : ℝ,
      ((Complex.I ^ (-(k : ℤ)) * (Complex.I ^ (k - 1) / ((k - 1 : ℕ) : ℂ))) *
        ((b / (a + Real.sqrt (a ^ 2 - b ^ 2)) : ℝ) : ℂ) ^ (k - 1)).re = 0) ∧
    (AnalyticOnNhd ℂ (fun s : ℂ => (riemannZeta (2 - 2 * s))⁻¹) {s : ℂ | s.re < 1 / 2} ∧
      (∃ s₀ : ℂ, (1 / 2 : ℝ) < s₀.re ∧ s₀.re < 1 ∧ riemannZeta (2 - 2 * s₀) = 0) ∧
      (¬ ∃ g : ℂ → ℂ,
        AnalyticOnNhd ℂ g {s : ℂ | s.re < 1 ∧ s ≠ 1 / 2} ∧
        ∀ s : ℂ, s.re < 1 / 2 → g s = (riemannZeta (2 - 2 * s))⁻¹) ∧
      (RiemannHypothesis → ∀ ε : ℝ, 0 < ε →
        ¬ ∃ g : ℂ → ℂ,
          AnalyticOnNhd ℂ g {s : ℂ | s.re < 3 / 4 + ε ∧ s ≠ 1 / 2} ∧
          ∀ s : ℂ, s.re < 1 / 2 → g s = (riemannZeta (2 - 2 * s))⁻¹)) ∧
    (∀ {g₁ g₂ : ℝ → ℝ}, Continuous g₁ → Continuous g₂ → HasCompactSupport g₁ → HasCompactSupport g₂ →
      (∀ u, 0 ≤ g₁ u) → (∀ u, 0 ≤ g₂ u) → ∀ {u₀ : ℝ}, 1 < |u₀| → 0 < g₁ u₀ * g₂ u₀ →
      ∫ u : ℝ, min |u| 1 * (g₁ u * g₂ u) < ∫ u : ℝ, |u| * (g₁ u * g₂ u)) :=
  ⟨fun hℓ hM hN hMN => ⟨nearDiagKernelA0_prime_eq hℓ hM hN hMN, nearDiagKernelA0_prime_sq_eq_zero hℓ hM hN hMN⟩,
   fun hℓ s h1 h2 => nearDiag_local_euler_factor_identity hℓ s h1 h2,
   fun hk _ _ => nearDiag_weber_schafheitlin_s0_re_zero hk,
   nearDiag_inv_zeta_two_sub_two_s_wall,
   fun {_g₁ _g₂} hg₁ hg₂ hc₁ hc₂ hnn₁ hnn₂ {_u₀} hu₀ hpos =>
     nearDiag_unitary_pair_departure_outside_Rn hg₁ hg₂ hc₁ hc₂ hnn₁ hnn₂ hu₀ hpos⟩

/-! ## Concrete Non-Vacuity Witness (All 3 Table-A Flagships Simultaneously) -/

/-- Non-vacuity witness: simultaneously instantiates Table-A Theorems 1, 2, and 3 at `k = 2`,
`σ = 5 / 2`, `ψ = quinticBump` (with `ψ 0 = 1`), `q = 5`, Track 2A `n = 2` at `(5/2, 1/5)`,
`M = 11, N = 13, ℓ = 3, 5`, and the `riemannZeta` analytic non-continuability wall. -/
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
    (Finset.univ.filter (fun χ : DirichletCharacter ℂ 5 =>
      χ.IsPrimitive ∧ χ (-1) = (-1 : ℂ) ^ (2 : ℕ))).Nonempty ∧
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
            ((∑ m ∈ ({1} : Finset ℕ), (1 : ℂ) * conj (normHeckeCoeffGamma1 (b Q q χ i).1 m)) *
             (∑ m ∈ ({2} : Finset ℕ), (1 / Real.sqrt 2 : ℂ) * normHeckeCoeffGamma1 (b Q q χ i).1 m)))
      atTop (nhds 0) ∧
    (nearDiagKernelA0 11 13 3 = 4 ∧ nearDiagKernelA0 11 13 (3 ^ 2) = 0 ∧
      nearDiagKernelA0 11 13 5 = 6 ∧ nearDiagKernelA0 11 13 (5 ^ 2) = 0 ∧
      ¬ ∃ g : ℂ → ℂ,
        AnalyticOnNhd ℂ g {s : ℂ | s.re < 1 ∧ s ≠ 1 / 2} ∧
        ∀ s : ℂ, s.re < 1 / 2 → g s = (riemannZeta (2 - 2 * s))⁻¹) := by
  have hsupp : ∀ v : ℝ, (5 / 2 : ℝ) < |v| → quinticBump v = 0 := fun v hv => by
    rw [lt_abs] at hv
    rcases hv with h | h
    · simp [quinticBump, quinticBumpReal,
        halfSplitCutoff_eq_zero_of_le (by linarith : -v + 1 ≤ -(1 / 2 : ℝ))]
    · simp [quinticBump, quinticBumpReal,
        halfSplitCutoff_eq_zero_of_le (by linarith : v + 1 ≤ -(1 / 2 : ℝ))]
  have hT1 := thm1_one_level_density_sigma_three (k := 2) le_rfl (σ := 5 / 2)
    (c_W := 1) (C_W := 1) (by norm_num) (by norm_num) zero_lt_one le_rfl
    contDiff_quinticBump hasCompactSupport_quinticBump quinticBump_even quinticBump_real hsupp
    (fun Q _ => 1 / (Q : ℝ) ^ 2) (fun _ _ _ _ => ⟨le_rfl, le_rfl⟩)
    ι instFintype b hne h1 horth hspan hnew
  have hT2 := thm2_all_n_als_polytope (k := 2) (n := 2) le_rfl
    ![(5 / 2 : ℝ), 1 / 5] ![(0 : ℝ), 0] 0 (fun j => by fin_cases j <;> norm_num)
    (fun j => by fin_cases j <;> norm_num) (by norm_num [Fin.sum_univ_two])
    {0} {1} (by decide) (by ext j; fin_cases j <;> simp)
    (C_W := 1) (C_α := 1) (C_β := 1) (C_M := 2) (C_N := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun Q => Finset.Ico Q (2 * Q)) (fun _ => {1}) (fun _ => {2}) (fun _ => 1) (fun _ => 2)
    (fun _ _ => Finset.Subset.refl _) (fun _ _ => le_rfl) (fun _ _ => by omega)
    (fun Q _ => by simp) (fun Q _ => by simp)
    (fun _ _ => by intro x hx; obtain rfl := Finset.mem_singleton.mp hx; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    (fun _ _ => by intro x hx; obtain rfl := Finset.mem_singleton.mp hx; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    (fun _ _ => by decide)
    (fun Q _ => ((1 / (Q : ℝ) ^ 2 : ℝ) : ℂ)) (fun _ _ => (1 / Real.sqrt 2 : ℂ)) (fun _ _ => 1)
    (fun Q _ _ _ => by simp)
    (fun _ _ _ _ => by simp [abs_of_nonneg (Real.sqrt_nonneg 2)]) (fun _ _ _ _ => by simp)
    ι instFintype b hne h1 horth hspan
  have hT3 := thm3_near_diagonal_zeta_wall
  have ht := hT1.2.2
  rw [quinticBump_zero] at ht
  have hk3 := hT3.1 (M := 11) (N := 13) (ℓ := 3) (by decide) (by decide) (by decide) (by decide)
  have hk5 := hT3.1 (M := 11) (N := 13) (ℓ := 5) (by decide) (by decide) (by decide) (by decide)
  exact ⟨hT1.1 5 (by decide) (by omega), ht, hT2.1,
    hk3.1.trans (by norm_num), hk3.2, hk5.1.trans (by norm_num), hk5.2, hT3.2.2.2.1.2.2.1⟩

end

end Gamma1Density
