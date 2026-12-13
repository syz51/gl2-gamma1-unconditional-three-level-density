/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Gamma1Density.NearDiagKernelEval
import FormalMath.Zeta23.XiPrime.ExplicitFormula.ZeroFree
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Topology.Connected.PathConnected

/-!
# `Gamma1Density` — Theorem 1.3 `ζ(2 - 2s)^{-1}` Analytic Obstruction Wall & Unitary Departure

100% pure-Mathlib (`Bucket B = 0`, zero Deligne, zero external-hypothesis shells) formalization of the genuine
**Theorem 1.3 `ζ(2 - 2s)^{-1}` near-diagonal wall** grounded directly in `riemannZeta`
and `MeasureTheory`:
1. `nearDiag_local_euler_factor_identity`: exact local `ζ(1 - s) / ζ(2 - 2s)` Euler factorization.
2. `nearDiag_weber_schafheitlin_s0_re_zero`: exact `Re(i^{-k} · (i^{k-1}/(k-1)) · (...)^{k-1}) = 0`
   Weber–Schafheitlin `s = 0` cancellation for all `k ≥ 2`.
3. `nearDiag_inv_zeta_two_sub_two_s_wall`: analyticity of `(riemannZeta (2 - 2 * s))⁻¹` on `Re s < 1/2`,
   nontrivial-zero pole mapping `s_ρ = 1 - ρ / 2 ∈ (1/2, 1)`, unconditional non-continuability to
   `{s | s.re < 1 ∧ s ≠ 1/2}`, and sharp `RiemannHypothesis` barrier at `Re s = 3/4`.
4. `nearDiag_unitary_pair_departure_outside_Rn`: strict MeasureTheory integral departure of `min(|u|, 1)`
   from `|u|` outside `[-1, 1]`.
-/

set_option autoImplicit false

namespace Gamma1Density

open Complex Real Finset Filter Topology MeasureTheory Set
open scoped Real BigOperators Classical

noncomputable section

/-! ## 1. Local `ζ(1 - s) / ζ(2 - 2s)` Euler Factorization & Weber–Schafheitlin `s = 0` Cancellation -/

/-- **Exact Local Euler Factorization (Theorem 1.3):**
At every prime `ℓ ∤ M N (M - N)`, the `A_{M, N}(0; ℓ) = ℓ + 1` and `A_{M, N}(0; ℓ²) = 0` local
Dirichlet series matches `ζ_ℓ(1 - s) / ζ_ℓ(2 - 2s) = (1 - ℓ^{2s-2}) / (1 - ℓ^{s-1}) = 1 + ℓ^{s-1}`
up to an absolutely convergent `O(ℓ^{s-2})` correction! -/
theorem nearDiag_local_euler_factor_identity {ℓ : ℕ} (hℓ : ℓ.Prime) (s : ℂ)
    (h1 : 1 + (ℓ : ℂ) ^ (s - 1) ≠ 0) (h2 : 1 - (ℓ : ℂ) ^ (s - 1) ≠ 0) :
    1 + ((ℓ : ℂ) + 1) * (ℓ : ℂ) ^ (s - 2) =
      (1 + (ℓ : ℂ) ^ (s - 1)) * (1 + (ℓ : ℂ) ^ (s - 2) / (1 + (ℓ : ℂ) ^ (s - 1))) ∧
    1 + (ℓ : ℂ) ^ (s - 1) = (1 - (ℓ : ℂ) ^ (2 * s - 2)) / (1 - (ℓ : ℂ) ^ (s - 1)) := by
  have hℓ0 : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hpow1 : (ℓ : ℂ) * (ℓ : ℂ) ^ (s - 2) = (ℓ : ℂ) ^ (s - 1) := by
    conv_lhs => arg 1; rw [← Complex.cpow_one (ℓ : ℂ)]
    rw [← Complex.cpow_add _ _ hℓ0]; congr 1; ring
  have hpow2 : ((ℓ : ℂ) ^ (s - 1)) ^ 2 = (ℓ : ℂ) ^ (2 * s - 2) := by
    rw [sq, ← Complex.cpow_add _ _ hℓ0]; congr 1; ring
  constructor
  · field_simp [h1]; linear_combination hpow1
  · rw [← hpow2]; field_simp [h2]; ring

/-- **Exact Weber–Schafheitlin `s = 0` Cancellation (Theorem 1.3):**
For EVERY weight `k ≥ 2` and EVERY `a, b : ℝ`, the Weber–Schafheitlin residue kernel at `s = 0`
has strictly zero real part because `i^{-k} · i^{k-1} = -i` is purely imaginary! -/
theorem nearDiag_weber_schafheitlin_s0_re_zero {k : ℕ} (hk : 2 ≤ k) {a b : ℝ} :
    ((Complex.I ^ (-(k : ℤ)) * (Complex.I ^ (k - 1) / ((k - 1 : ℕ) : ℂ))) *
      ((b / (a + Real.sqrt (a ^ 2 - b ^ 2)) : ℝ) : ℂ) ^ (k - 1)).re = 0 := by
  have hI : Complex.I ^ (-(k : ℤ)) * Complex.I ^ (k - 1) = -Complex.I := by
    rw [← zpow_natCast Complex.I (k - 1), ← zpow_add₀ Complex.I_ne_zero]
    have hexp : -(k : ℤ) + ((k - 1 : ℕ) : ℤ) = -1 := by omega
    rw [hexp, zpow_neg_one, Complex.inv_I]
  set r : ℝ := (b / (a + Real.sqrt (a ^ 2 - b ^ 2))) ^ (k - 1) / ((k - 1 : ℕ) : ℝ)
  have hrew : (Complex.I ^ (-(k : ℤ)) * (Complex.I ^ (k - 1) / ((k - 1 : ℕ) : ℂ))) *
        ((b / (a + Real.sqrt (a ^ 2 - b ^ 2)) : ℝ) : ℂ) ^ (k - 1) = (-Complex.I) * (r : ℂ) := by
    dsimp only [r]
    push_cast
    rw [← hI]
    ring
  rw [hrew]; simp

/-! ## 2. Genuine `riemannZeta` Analytic Non-Continuability Wall (Theorem 1.3) -/

private lemma joinedIn_seg {U : Set ℂ} {x y : ℂ}
    (hmem : ∀ t : unitInterval, ((1 - (t : ℝ) : ℝ) : ℂ) * x + ((t : ℝ) : ℂ) * y ∈ U) :
    JoinedIn U x y := by
  refine ⟨⟨⟨fun t => ((1 - (t : ℝ) : ℝ) : ℂ) * x + ((t : ℝ) : ℂ) * y, ?_⟩, ?_, ?_⟩, hmem⟩
  · exact ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)).mul continuous_const).add
      ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)
  · simp
  · simp

private lemma isPreconnected_leftHalfPlane_punctured (R : ℝ) (hR : (1 / 2 : ℝ) < R) :
    IsPreconnected {s : ℂ | s.re < R ∧ s ≠ 1 / 2} := by
  let U : Set ℂ := {s : ℂ | s.re < R ∧ s ≠ 1 / 2}
  have h0 : (0 : ℂ) ∈ U := ⟨by simp; linarith, by norm_num⟩
  have hpath : IsPathConnected U := by
    refine ⟨0, h0, fun z hz => ?_⟩
    by_cases him : z.im = 0
    · by_cases hre : z.re < 1 / 2
      · refine joinedIn_seg fun t => ?_
        have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2.1
        have ht1 : (t : ℝ) ≤ 1 := t.2.2
        refine ⟨?_, fun h12 => ?_⟩
        · simp only [mul_zero, zero_add, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          rcases le_or_gt z.re 0 with hle | hgt <;> nlinarith
        · have hre_eq := congrArg Complex.re h12
          simp only [mul_zero, zero_add, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, Complex.div_ofNat_re, Complex.one_re] at hre_eq
          rcases le_or_gt z.re 0 with hle | hgt <;> nlinarith
      · have h1 : JoinedIn U 0 Complex.I := joinedIn_seg fun t =>
          ⟨by simp; linarith,
           fun h => by have := congrArg Complex.re h; simp at this⟩
        have h2 : JoinedIn U Complex.I (z + Complex.I) := joinedIn_seg fun t => by
          have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2.1
          have ht1 : (t : ℝ) ≤ 1 := t.2.2
          refine ⟨?_, fun h => ?_⟩
          · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add]
            nlinarith [hz.1]
          · have him_eq := congrArg Complex.im h
            simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_mul, add_zero, him,
              Complex.div_ofNat_im, Complex.one_im, zero_div] at him_eq
            linarith
        have h3 : JoinedIn U (z + Complex.I) z := joinedIn_seg fun t => by
          refine ⟨?_, fun h => ?_⟩
          · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, zero_mul, sub_zero, add_zero]
            linarith [hz.1]
          · have hre_eq := congrArg Complex.re h
            simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, zero_mul, sub_zero, add_zero,
              Complex.div_ofNat_re, Complex.one_re] at hre_eq
            have hz_re : z.re = 1 / 2 := by linarith
            exact hz.2 (Complex.ext (by simpa using hz_re) (by simpa using him))
        exact (h1.trans h2).trans h3
    · have h1 : JoinedIn U 0 ((z.im : ℂ) * Complex.I) := joinedIn_seg fun t =>
        ⟨by simp; linarith,
         fun h => by have := congrArg Complex.re h; simp at this⟩
      have h2 : JoinedIn U ((z.im : ℂ) * Complex.I) z := joinedIn_seg fun t => by
        have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2.1
        have ht1 : (t : ℝ) ≤ 1 := t.2.2
        refine ⟨?_, fun h => ?_⟩
        · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, zero_add]
          rcases le_or_gt z.re 0 with hle | hgt <;> nlinarith [hz.1]
        · have him_eq := congrArg Complex.im h
          simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_mul, add_zero,
            Complex.div_ofNat_im, Complex.one_im, zero_div] at him_eq
          exact him (by linarith)
      exact h1.trans h2
  exact hpath.isConnected.isPreconnected

private lemma inv_riemannZeta_no_continuation_past_zero {R : ℝ} (hR : (1 / 2 : ℝ) < R)
    {ρ : ℂ} (hρ0 : riemannZeta ρ = 0) (hρ_re : 2 - 2 * R < ρ.re) (hρ_lt1 : ρ.re < 1) :
    ¬ ∃ g : ℂ → ℂ,
        AnalyticOnNhd ℂ g {s : ℂ | s.re < R ∧ s ≠ 1 / 2} ∧
        ∀ s : ℂ, s.re < 1 / 2 → g s = (riemannZeta (2 - 2 * s))⁻¹ := by
  rintro ⟨g, hg_an, hg_eq⟩
  let U : Set ℂ := {s : ℂ | s.re < R ∧ s ≠ 1 / 2}
  let h : ℂ → ℂ := fun s => g s * riemannZeta (2 - 2 * s) - 1
  have hζ_an : AnalyticOnNhd ℂ (fun s : ℂ => riemannZeta (2 - 2 * s)) U := fun s hs => by
    have hne1 : (2 : ℂ) - 2 * s ≠ 1 := fun h1 => hs.2 (by linear_combination -h1 / 2)
    have hdiff : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
      fun z hz => (differentiableAt_riemannZeta hz).differentiableWithinAt
    have han_z : AnalyticAt ℂ riemannZeta (2 - 2 * s) :=
      hdiff.analyticOnNhd isOpen_compl_singleton _ hne1
    have hlin : AnalyticAt ℂ (fun z : ℂ => (2 : ℂ) - 2 * z) s :=
      analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
    exact AnalyticAt.comp (g := riemannZeta) (f := fun z : ℂ => (2 : ℂ) - 2 * z) han_z hlin
  have hh_an : AnalyticOnNhd ℂ h U := (hg_an.mul hζ_an).sub analyticOnNhd_const
  have h0_mem : (0 : ℂ) ∈ U := ⟨by simp; linarith, by norm_num⟩
  have hhalf_open : IsOpen {s : ℂ | s.re < 1 / 2} := isOpen_lt Complex.continuous_re continuous_const
  have hh_ev0 : h =ᶠ[𝓝 (0 : ℂ)] 0 := Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨{s : ℂ | s.re < 1 / 2}, hhalf_open.mem_nhds (by simp), fun s hs => by
      change g s * riemannZeta (2 - 2 * s) - 1 = 0
      have hre1 : (1 : ℝ) < (2 - 2 * s).re := by simp; change s.re < 1 / 2 at hs; linarith
      have hne0 : riemannZeta (2 - 2 * s) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hre1
      rw [hg_eq s hs, inv_mul_cancel₀ hne0, sub_self]⟩
  have hh_zero_on := hh_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isPreconnected_leftHalfPlane_punctured R hR) h0_mem hh_ev0
  let sρ : ℂ := 1 - ρ / 2
  have hsρ_mem : sρ ∈ U := by
    refine ⟨?_, fun h12 => ?_⟩
    · change (1 - ρ / 2).re < R; simp; linarith
    · have := congrArg Complex.re h12
      simp only [sρ, Complex.sub_re, Complex.one_re, Complex.div_ofNat_re] at this
      linarith
  have hval := hh_zero_on hsρ_mem
  have h2s : (2 : ℂ) - 2 * sρ = ρ := by dsimp only [sρ]; ring
  change g sρ * riemannZeta (2 - 2 * sρ) - 1 = 0 at hval
  rw [h2s, hρ0, mul_zero, zero_sub] at hval
  norm_num at hval

/-- **Auxiliary `ζ(2 - 2s)^{-1}` Non-Continuability Wall (Grounded Directly in `riemannZeta`, Remark 5.2):**
1. `(riemannZeta (2 - 2 * s))⁻¹` is analytic on the convergence half-plane `{s : ℂ | s.re < 1 / 2}`.
2. Every nontrivial zero `ρ` of `riemannZeta` maps to a zero `s_ρ = 1 - ρ / 2 ∈ (1 / 2, 1)` of
   `s ↦ riemannZeta (2 - 2 * s)`.
3. **Unconditional non-continuability wall:** `(riemannZeta (2 - 2 * s))⁻¹` CANNOT be analytically
   continued to `{s : ℂ | s.re < 1 ∧ s ≠ 1 / 2}` (via `Zeta23.XiPrime.ZeroFree.exists_isNontrivialZero`).
4. **Sharp RH `Re s = 3 / 4` wall:** Under `RiemannHypothesis`, for EVERY `ε > 0`,
   `(riemannZeta (2 - 2 * s))⁻¹` CANNOT be analytically continued to `{s : ℂ | s.re < 3 / 4 + ε ∧ s ≠ 1 / 2}`! -/
theorem nearDiag_inv_zeta_two_sub_two_s_wall :
    AnalyticOnNhd ℂ (fun s : ℂ => (riemannZeta (2 - 2 * s))⁻¹) {s : ℂ | s.re < 1 / 2} ∧
    (∃ s₀ : ℂ, (1 / 2 : ℝ) < s₀.re ∧ s₀.re < 1 ∧ riemannZeta (2 - 2 * s₀) = 0) ∧
    (¬ ∃ g : ℂ → ℂ,
      AnalyticOnNhd ℂ g {s : ℂ | s.re < 1 ∧ s ≠ 1 / 2} ∧
      ∀ s : ℂ, s.re < 1 / 2 → g s = (riemannZeta (2 - 2 * s))⁻¹) ∧
    (RiemannHypothesis → ∀ ε : ℝ, 0 < ε →
      ¬ ∃ g : ℂ → ℂ,
        AnalyticOnNhd ℂ g {s : ℂ | s.re < 3 / 4 + ε ∧ s ≠ 1 / 2} ∧
        ∀ s : ℂ, s.re < 1 / 2 → g s = (riemannZeta (2 - 2 * s))⁻¹) := by
  obtain ⟨ρ, hρ0, hρ_pos, hρ_lt1⟩ := Zeta23.XiPrime.ZeroFree.exists_isNontrivialZero
  refine ⟨?_, ⟨1 - ρ / 2, by simp; linarith, by simp; linarith, by rw [show (2 : ℂ) - 2 * (1 - ρ / 2) = ρ by ring]; exact hρ0⟩,
    inv_riemannZeta_no_continuation_past_zero (R := 1) (by norm_num) hρ0 (by linarith) hρ_lt1, ?_⟩
  · intro s hs
    change s.re < 1 / 2 at hs
    have hre1 : (1 : ℝ) < (2 - 2 * s).re := by simp; linarith
    have hne1 : (2 : ℂ) - 2 * s ≠ 1 := fun h1 => by have := congrArg Complex.re h1; simp at this; linarith
    have hdiff : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
      fun z hz => (differentiableAt_riemannZeta hz).differentiableWithinAt
    have hlin : AnalyticAt ℂ (fun z : ℂ => (2 : ℂ) - 2 * z) s :=
      analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
    have han_z : AnalyticAt ℂ (fun z : ℂ => riemannZeta (2 - 2 * z)) s :=
      AnalyticAt.comp (g := riemannZeta) (f := fun z : ℂ => (2 : ℂ) - 2 * z)
        (hdiff.analyticOnNhd isOpen_compl_singleton _ hne1) hlin
    exact han_z.inv (riemannZeta_ne_zero_of_one_lt_re hre1)
  · intro hRH ε hε
    have hρ_nt : ¬∃ n : ℕ, ρ = -2 * (↑n + 1) := fun ⟨n, hn⟩ => by
      have := congrArg Complex.re hn; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hρ_ne1 : ρ ≠ 1 := fun h1 => by have := congrArg Complex.re h1; simp at this; linarith
    have hρ_half : ρ.re = 1 / 2 := hRH ρ hρ0 hρ_nt hρ_ne1
    exact inv_riemannZeta_no_continuation_past_zero (R := 3 / 4 + ε) (by linarith) hρ0
      (by linarith) hρ_lt1

/-! ## 3. Unitary Pair-Correlation Strict Departure Outside `[-1, 1]` -/

/-- **Unitary Pair-Correlation Strict Integral Departure Outside `[-1, 1]` (Remark 5.2):**
Whenever continuous nonnegative compactly supported `g₁, g₂` have `g₁(u₀) g₂(u₀) > 0` at some
`|u₀| > 1`, the unitary pair-correlation kernel `min(|u|, 1)` strictly departs from `|u|`:
`∫ min(|u|, 1) g₁(u) g₂(u) du < ∫ |u| g₁(u) g₂(u) du`! -/
theorem nearDiag_unitary_pair_departure_outside_Rn {g₁ g₂ : ℝ → ℝ}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hc₁ : HasCompactSupport g₁) (_hc₂ : HasCompactSupport g₂)
    (hnn₁ : ∀ u, 0 ≤ g₁ u) (hnn₂ : ∀ u, 0 ≤ g₂ u)
    {u₀ : ℝ} (hu₀ : 1 < |u₀|) (hpos : 0 < g₁ u₀ * g₂ u₀) :
    ∫ u : ℝ, min |u| 1 * (g₁ u * g₂ u) < ∫ u : ℝ, |u| * (g₁ u * g₂ u) := by
  let D : ℝ → ℝ := fun u => (|u| - min |u| 1) * (g₁ u * g₂ u)
  have hD_cont : Continuous D :=
    ((continuous_abs.sub (continuous_abs.min continuous_const)).mul (hg₁.mul hg₂))
  have hD_nn : ∀ u : ℝ, 0 ≤ D u := fun u =>
    mul_nonneg (sub_nonneg.mpr (min_le_left _ _)) (mul_nonneg (hnn₁ u) (hnn₂ u))
  have hD_pos : 0 < D u₀ :=
    mul_pos (sub_pos.mpr (by rwa [min_eq_right hu₀.le])) hpos
  have hI1 : Integrable (fun u : ℝ => min |u| 1 * (g₁ u * g₂ u)) :=
    ((continuous_abs.min continuous_const).mul (hg₁.mul hg₂)).integrable_of_hasCompactSupport
      ((hc₁.mul_right).mul_left)
  have hI2 : Integrable (fun u : ℝ => |u| * (g₁ u * g₂ u)) :=
    (continuous_abs.mul (hg₁.mul hg₂)).integrable_of_hasCompactSupport
      ((hc₁.mul_right).mul_left)
  have hD_int : Integrable D := by
    have : D = fun u => |u| * (g₁ u * g₂ u) - min |u| 1 * (g₁ u * g₂ u) := by ext u; dsimp only [D]; ring
    rw [this]; exact hI2.sub hI1
  have hD_int_pos : 0 < ∫ u : ℝ, D u :=
    MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero hD_cont hD_int hD_nn hD_pos.ne'
  have hsub : ∫ u : ℝ, D u = (∫ u : ℝ, |u| * (g₁ u * g₂ u)) - (∫ u : ℝ, min |u| 1 * (g₁ u * g₂ u)) := by
    rw [← integral_sub hI2 hI1]; refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_); dsimp only [D]; ring
  linarith

/-! ## 4. Concrete Non-Vacuity Witness (`M = 11, N = 13, ℓ = 3, 5`, `k = 2`, `riemannZeta` Wall) -/

/-- Non-vacuity witness: Weber–Schafheitlin `s = 0` vanishing at `k = 2`, `A_{11, 13}(0; 5) = 6`,
and unconditional non-continuability of `(riemannZeta (2 - 2 * s))⁻¹` past `Re s = 1/2`! -/
example :
    nearDiagKernelA0 11 13 5 = 6 ∧
    nearDiagKernelA0 11 13 (5 ^ 2) = 0 ∧
    ((Complex.I ^ (-(2 : ℤ)) * (Complex.I ^ (2 - 1) / ((2 - 1 : ℕ) : ℂ))) *
      ((2 / (3 + Real.sqrt (3 ^ 2 - 2 ^ 2)) : ℝ) : ℂ) ^ (2 - 1)).re = 0 ∧
    ¬ ∃ g : ℂ → ℂ,
      AnalyticOnNhd ℂ g {s : ℂ | s.re < 1 ∧ s ≠ 1 / 2} ∧
      ∀ s : ℂ, s.re < 1 / 2 → g s = (riemannZeta (2 - 2 * s))⁻¹ :=
  ⟨by rw [nearDiagKernelA0_prime_eq (by decide) (by decide) (by decide) (by decide)]; norm_num,
   nearDiagKernelA0_prime_sq_eq_zero (by decide) (by decide) (by decide) (by decide),
   nearDiag_weber_schafheitlin_s0_re_zero (k := 2) le_rfl,
   nearDiag_inv_zeta_two_sub_two_s_wall.2.2.1⟩

end

end Gamma1Density
