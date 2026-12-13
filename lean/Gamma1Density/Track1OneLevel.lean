/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Gamma1Density.Track1FiniteBound

/-!
# `Gamma1Density` — Track 1 Unconditional Family-Level `Filter.Tendsto` `(-3, 3)` 1-Level Density (ALL `k ≥ 2`)

True raw-Mathlib family-level `Filter.Tendsto` convergence for **Track 1 (Theorem 1.1)**
across ALL weights `k ≥ 2` and ALL `0 < σ < 3`, with **ZERO Deligne** and ZERO external
hypotheses:

1. `gamma1_track1_centered_tendsto_zero_all_k`: centered 1-level density family sum converges to `0`.
2. `gamma1_track1_one_level_density_tendsto_all_k`: normalized family 1-level density ratio
   converges to the unitary main term `ψ 0` on `Finset.Ico Q (2 * Q)` with genuine `Θ(1)` mass.
-/

set_option autoImplicit false

namespace Gamma1Density

open Complex Real Finset Filter Topology MeasureTheory CongruenceSubgroup
open FormalMath.ModularForms Foundations.LibGL2
open Foundations.LibGL2Gamma1
open Foundations.LibGL2Gamma1.ExplicitFormula
open Foundations.LibGL2.Weight2Petersson
open scoped Real BigOperators Classical ComplexConjugate ArithmeticFunction

noncomputable section

/-! ## 3. True Raw-Mathlib Family-Level `Filter.Tendsto` Theorems (`ALL k ≥ 2`, `0 < σ < 3`) -/

private lemma clog_le_linear_log {n : ℕ} {A B : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B)
    (h : (n : ℝ) ≤ (Real.exp B) * (A : ℝ) ^ (8 : ℕ)) :
    (Nat.clog 2 n : ℝ) ≤ 2 * (B + 8 * Real.log A) + 1 := by
  by_cases hn : n ≤ 1
  · have : Nat.clog 2 n = 0 := by interval_cases n <;> decide
    rw [this, Nat.cast_zero]
    have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA
    linarith
  · have hc_pos : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
    have hlt : 2 ^ (Nat.clog 2 n - 1) < n := by
      by_contra hle; push Not at hle
      have : Nat.clog 2 n ≤ Nat.clog 2 n - 1 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hle
      omega
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h2 : ((Nat.clog 2 n - 1 : ℕ) : ℝ) * Real.log 2 ≤ B + 8 * Real.log A := by
      have hpos : (0 : ℝ) < Real.exp B * A ^ (8 : ℕ) := by positivity
      calc ((Nat.clog 2 n - 1 : ℕ) : ℝ) * Real.log 2
          = Real.log (((2 ^ (Nat.clog 2 n - 1) : ℕ) : ℝ)) := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
        _ ≤ Real.log (Real.exp B * A ^ (8 : ℕ)) :=
            Real.log_le_log (by positivity) (le_trans (by exact_mod_cast hlt.le) h)
        _ = B + 8 * Real.log A := by rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow]; push_cast; rfl
    have hc : (Nat.clog 2 n : ℝ) ≤ ((Nat.clog 2 n - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : Nat.clog 2 n ≤ (Nat.clog 2 n - 1) + 1)
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.clog 2 n - 1)]

/-- **TRACK 1 HEADLINE THEOREM (Unnormalized Centered `Filter.Tendsto ... (𝓝 0)`, ALL `k ≥ 2`, `0 < σ < 3`):**
Unconditionally (**ZERO Deligne**, ZERO Weil/Weight2/EF/QLS/RS-FE hypotheses!), for EVERY weight
`k ≥ 2`, EVERY `0 < σ < 3`, EVERY even real-valued `ψ ∈ C_c²(ℝ)` supported in `[-σ, σ]`, ANY
dyadic level subsets `Qset Q ⊆ [Q, 2Q)`, ANY weights `‖W Q q‖ ≤ C_W / Q²`, and ANY orthogonal
normalized Hecke-newform bases `B Q` of `nebentypusSubmodule q (k : ℤ) χ`:
the centered 1-level density family sum converges to `0` as `Q → ∞`! -/
theorem gamma1_track1_centered_tendsto_zero_all_k {k : ℕ} (hk : 2 ≤ k) {σ C_W : ℝ}
    (hσ0 : 0 < σ) (hσ3 : σ < 3) (hCW : 0 ≤ C_W)
    {ψ : ℝ → ℂ} (hψ2 : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ)
    (heven : ∀ u : ℝ, ψ (-u) = ψ u) (hreal : ∀ u : ℝ, conj (ψ u) = ψ u)
    (hsupp : ∀ v : ℝ, σ < |v| → ψ v = 0)
    (Qset : ℕ → Finset ℕ) (hQsub : ∀ Q : ℕ, 1 ≤ Q → Qset Q ⊆ Finset.Ico Q (2 * Q))
    (W : ℕ → ℕ → ℂ) (hW_bd : ∀ Q : ℕ, 1 ≤ Q → ∀ q ∈ Qset Q, ‖W Q q‖ ≤ C_W / (Q : ℝ) ^ 2)
    (B : ∀ Q : ℕ, Gamma1CuspBasis k (Qset Q))
    (hB_new : ∀ Q : ℕ, 1 ≤ Q → ∀ q ∈ Qset Q, ∀ [NeZero q], ∀ χ ∈ primParityChars q k,
      ∀ i : (B Q).ι q χ, IsNebentypusHeckeNewform q (k : ℤ) χ ((B Q).b q χ i)) :
    Tendsto (fun Q : ℕ =>
      gamma1FamilySum (B Q) (W Q) 1 (fun q _ χ i =>
        (∑' ρ : Gamma1ZeroCarrier q (by omega) ((B Q).b q χ i).1,
          (analyticOrderNatAt (completedLStdGamma1 q (by omega) ((B Q).b q χ i).1) ρ.1 : ℂ) *
            Zeta23.WeilEF.Hfn (scaledKernel Q ψ) ρ.1) - ψ 0))
      atTop (nhds 0) := by
  obtain ⟨M_ψ', hM_ψ'⟩ := hψc.exists_bound_of_continuous hψ2.continuous
  set M_ψ : ℝ := max M_ψ' 1
  have hM_pos : 0 < M_ψ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_bd : ∀ v : ℝ, ‖ψ v‖ ≤ M_ψ := fun v => (hM_ψ' v).trans (le_max_left _ _)
  obtain ⟨C_arch, hC_arch, harch_bd⟩ := norm_archTermGamma1_one_scaled_le (k := (k : ℤ)) (by exact_mod_cast hk) hψ2 hψc heven
  rw [tendsto_zero_iff_norm_tendsto_zero]
  set α_exp : ℝ := max ((σ - 3) / 2) (-(1 / 2 : ℝ))
  have hα_neg : α_exp < 0 := max_lt (by linarith) (by norm_num)
  set C_dom : ℝ := 2 * (9000 * gamma1OffDiagConst k * C_W * (σ * M_ψ) +
      600000 * C_W * (σ * M_ψ) + 6000 * gamma1MassErrConst k * C_W * (σ * M_ψ) +
      12000 * gamma1OffDiagConst k * C_W * (σ * M_ψ) +
      (Real.log 2 * M_ψ + C_arch) * (2 * C_W + 200 * gamma1MassErrConst k * C_W + 1)) + 1
  have hdom_tend : Tendsto (fun Q : ℕ =>
      C_dom * ((Real.log (Q : ℝ) + 1) ^ 2 * (Q : ℝ) ^ α_exp + (Real.log (Q : ℝ))⁻¹)) atTop (nhds 0) := by
    have h1 := tendsto_log_pow_mul_rpow_neg_zero hα_neg 2
    have h2 : Tendsto (fun Q : ℕ => (Real.log (Q : ℝ))⁻¹) atTop (nhds 0) :=
      (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop
    simpa using (h1.add h2).const_mul C_dom
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hdom_tend
  filter_upwards [Filter.eventually_ge_atTop (16 : ℕ)] with Q hQ16
  have hQ1 : 1 ≤ Q := by omega
  have hQ2 : 2 ≤ Q := by omega
  have hQ3 : 3 ≤ Q := by omega
  have : NeZero Q := ⟨by omega⟩
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ_ge1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
  have hlog1 : 1 ≤ Real.log (Q : ℝ) := by
    rw [← Real.log_exp 1]
    refine Real.log_le_log (Real.exp_pos 1) ?_
    have hQ16R : (16 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ16
    linarith [Real.exp_one_lt_d9]
  have hlog_pos : 0 < Real.log (Q : ℝ) := by linarith
  -- Split `Z(k_Q, f) - ψ 0 = (Z(k_Q, f) - arch(Q, k_Q)) + arch(1, k_Q)`.
  have harch_eq : archTermGamma1 Q (k : ℤ) (scaledKernel Q ψ) - ψ 0 =
      archTermGamma1 1 (k : ℤ) (scaledKernel Q ψ) := by
    have hs := archTermGamma1_sub_eq (q := Q) (Q := 1) (k := (k : ℤ)) (by exact_mod_cast hk)
      (contDiff_scaledKernel Q hψ2) (hasCompactSupport_scaledKernel hQ2 hψc)
    simp only [Nat.cast_one, div_one, scaledKernel, zero_div] at hs
    rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hlog_pos.ne'), one_mul] at hs
    linear_combination hs
  have hsplit_arch : gamma1FamilySum (B Q) (W Q) 1 (fun q _ χ i =>
        (∑' ρ : Gamma1ZeroCarrier q (by omega) ((B Q).b q χ i).1,
          (analyticOrderNatAt (completedLStdGamma1 q (by omega) ((B Q).b q χ i).1) ρ.1 : ℂ) *
            Zeta23.WeilEF.Hfn (scaledKernel Q ψ) ρ.1) - ψ 0) =
      gamma1FamilySum (B Q) (W Q) 1 (fun q _ χ i =>
        (∑' ρ : Gamma1ZeroCarrier q (by omega) ((B Q).b q χ i).1,
          (analyticOrderNatAt (completedLStdGamma1 q (by omega) ((B Q).b q χ i).1) ρ.1 : ℂ) *
            Zeta23.WeilEF.Hfn (scaledKernel Q ψ) ρ.1) -
          archTermGamma1 Q (k : ℤ) (scaledKernel Q ψ)) +
      gamma1FamilySum (B Q) (W Q) 1 (fun _ _ _ _ => archTermGamma1 1 (k : ℤ) (scaledKernel Q ψ)) := by
    rw [← gamma1FamilySum_add]
    exact gamma1FamilySum_congr (B Q) (W Q) 1 fun _ _ _ _ _ _ => by linear_combination harch_eq
  rw [hsplit_arch]
  have hmain_bd := gamma1_even_one_level_density_bound_all_k hk hQ2 (hQsub Q hQ1) hCW (W Q) (hW_bd Q hQ1)
    (B Q) (hB_new Q hQ1) (contDiff_scaledKernel Q hψ2) (hasCompactSupport_scaledKernel hQ2 hψc)
    (scaledKernel_even Q heven) (scaledKernel_real Q hreal) (R_supp := σ * Real.log (Q : ℝ))
    (M_test := M_ψ / Real.log (Q : ℝ)) (by positivity) (by positivity)
    (fun u hu => scaledKernel_support hQ2 hsupp hu) (fun u => norm_scaledKernel_le hQ2 hM_bd u)
  have harch_fam : ‖gamma1FamilySum (B Q) (W Q) 1 (fun _ _ _ _ => archTermGamma1 1 (k : ℤ) (scaledKernel Q ψ))‖ ≤
      (C_arch / Real.log (Q : ℝ)) *
        (2 * C_W + gamma1MassErrConst k * C_W * (((4 * Nat.clog 2 ((2 * Q) ^ 4 + 1) + 81 : ℕ) : ℝ)) *
          (Q : ℝ) ^ (-(3 / 2 : ℝ))) :=
    (norm_gamma1FamilySum_le_mul_absMass (B Q) (W Q) 1 _ _ fun _ _ _ _ _ _ => harch_bd Q hQ3).trans
      (mul_le_mul_of_nonneg_left (gamma1FamilyAbsMass_le_unconditional hk hQ1 (hQsub Q hQ1) hCW (W Q) (hW_bd Q hQ1) (B Q))
        (by positivity))
  -- Elementary growth bounds on `N = ⌈Q^σ⌉₊`, `D₁`, `D₂`, `Llog` in terms of `Q` and `log Q + 1`.
  set N : ℕ := ⌈Real.exp (σ * Real.log (Q : ℝ))⌉₊
  set D₁ : ℕ := Nat.clog 2 (N + 1)
  set D₂ : ℕ := Nat.clog 2 (Nat.sqrt N + 1)
  have hexp_eq : Real.exp (σ * Real.log (Q : ℝ)) = (Q : ℝ) ^ σ := by
    rw [Real.rpow_def_of_pos hQ_pos, mul_comm]
  have hN_le : (N : ℝ) ≤ 2 * (Q : ℝ) ^ σ := by
    have h1 : (N : ℝ) < Real.exp (σ * Real.log (Q : ℝ)) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    have h2 : (1 : ℝ) ≤ (Q : ℝ) ^ σ := Real.one_le_rpow hQ_ge1 hσ0.le
    rw [hexp_eq] at h1; linarith
  have hN1_le_Q4 : ((N + 1 : ℕ) : ℝ) ≤ Real.exp 2 * (Q : ℝ) ^ (8 : ℕ) := by
    have h1 : (Q : ℝ) ^ σ ≤ (Q : ℝ) ^ (8 : ℕ) := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num; linarith)
    have h2 : (1 : ℝ) ≤ (Q : ℝ) ^ (8 : ℕ) := one_le_pow₀ hQ_ge1
    have he2 : (3 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (2 : ℝ); linarith
    have h3Q : (3 : ℝ) * (Q : ℝ) ^ (8 : ℕ) ≤ Real.exp 2 * (Q : ℝ) ^ (8 : ℕ) :=
      mul_le_mul_of_nonneg_right he2 (by positivity)
    push_cast; linarith
  have hD₁_le : (D₁ : ℝ) ≤ 20 * (Real.log (Q : ℝ) + 1) := by
    have h := clog_le_linear_log hQ_ge1 (B := 2) (by norm_num) hN1_le_Q4
    linarith [hlog1]
  have hD₂_le : (D₂ : ℝ) ≤ 20 * (Real.log (Q : ℝ) + 1) := by
    have hle : D₂ ≤ D₁ := Nat.clog_mono_right 2 (Nat.add_le_add_right (Nat.sqrt_le_self N) 1)
    exact (by exact_mod_cast hle : (D₂ : ℝ) ≤ (D₁ : ℝ)).trans hD₁_le
  have h2D₁_le : ((2 ^ D₁ : ℕ) : ℝ) ≤ 6 * (Q : ℝ) ^ σ := by
    have hN_pos : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr fun h0 => by
      have hce := Nat.le_ceil (Real.exp (σ * Real.log (Q : ℝ)))
      change Real.exp (σ * Real.log (Q : ℝ)) ≤ (N : ℝ) at hce
      rw [h0, Nat.cast_zero] at hce
      linarith [Real.exp_pos (σ * Real.log (Q : ℝ))]
    have h1D : 1 ≤ D₁ := Nat.clog_pos (by norm_num) (by omega)
    have hlt : 2 ^ (D₁ - 1) < N + 1 := by
      by_contra hle; push Not at hle
      have : D₁ ≤ D₁ - 1 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hle
      omega
    have h2 : 2 ^ D₁ ≤ 2 * (N + 1) := by
      calc 2 ^ D₁ = 2 * 2 ^ (D₁ - 1) := by conv_lhs => rw [← Nat.sub_add_cancel h1D, pow_succ']
        _ ≤ 2 * (N + 1) := Nat.mul_le_mul_left 2 hlt.le
    have h1 : (1 : ℝ) ≤ (Q : ℝ) ^ σ := Real.one_le_rpow hQ_ge1 hσ0.le
    have h2R : ((2 ^ D₁ : ℕ) : ℝ) ≤ 2 * ((N : ℝ) + 1) := by exact_mod_cast h2
    linarith
  have hsqrtN_le : (Nat.sqrt N : ℝ) ≤ 2 * (Q : ℝ) ^ (σ / 2) := by
    have hsq : (Nat.sqrt N : ℝ) ^ 2 ≤ (2 * (Q : ℝ) ^ (σ / 2)) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast ((Q : ℝ) ^ _), ← Real.rpow_mul hQ_pos.le,
        show σ / 2 * (2 : ℕ) = σ by push_cast; ring]
      have hnat : (Nat.sqrt N : ℝ) ^ 2 ≤ (N : ℝ) := by rw [sq]; exact_mod_cast Nat.sqrt_le N
      have hQp : (0 : ℝ) < (Q : ℝ) ^ σ := Real.rpow_pos_of_pos hQ_pos σ
      linarith
    exact le_of_sq_le_sq hsq (by positivity)
  have h2D₂_le : ((2 ^ D₂ : ℕ) : ℝ) ≤ 6 * (Q : ℝ) ^ (σ / 2) := by
    have h2 : 2 ^ D₂ ≤ 2 * (Nat.sqrt N + 1) := by
      by_cases hD0 : D₂ = 0
      · rw [hD0, pow_zero]; omega
      · have h1 : 1 ≤ D₂ := by omega
        have hlt : 2 ^ (D₂ - 1) < Nat.sqrt N + 1 := by
          by_contra hle; push Not at hle
          have : D₂ ≤ D₂ - 1 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hle
          omega
        calc 2 ^ D₂ = 2 * 2 ^ (D₂ - 1) := by conv_lhs => rw [← Nat.sub_add_cancel h1, pow_succ']
          _ ≤ 2 * (Nat.sqrt N + 1) := Nat.mul_le_mul_left 2 hlt.le
    have h1 : (1 : ℝ) ≤ (Q : ℝ) ^ (σ / 2) := Real.one_le_rpow hQ_ge1 (by positivity)
    have h2R : ((2 ^ D₂ : ℕ) : ℝ) ≤ 2 * ((Nat.sqrt N : ℝ) + 1) := by exact_mod_cast h2
    linarith
  have hLlog_le : (((4 * Nat.clog 2 ((2 * Q) ^ 4 * (2 ^ D₁) + 1) + 81 : ℕ) : ℝ)) ≤
      150 * (Real.log (Q : ℝ) + 1) := by
    have harg : (((2 * Q) ^ 4 * (2 ^ D₁) + 1 : ℕ) : ℝ) ≤ Real.exp 5 * (Q : ℝ) ^ (8 : ℕ) := by
      have hQσ : (Q : ℝ) ^ σ ≤ (Q : ℝ) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num; linarith)
      have h1 : (1 : ℝ) ≤ (Q : ℝ) ^ (8 : ℕ) := one_le_pow₀ hQ_ge1
      have he5 : (100 : ℝ) ≤ Real.exp 5 := by
        have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
        have h27 : (27 : ℝ) / 10 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h143 : (143 : ℝ) ≤ Real.exp 5 := by
          rw [h5]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h27 5)
        linarith
      have hmul : (2 * (Q : ℝ)) ^ 4 * ((2 ^ D₁ : ℕ) : ℝ) ≤ 96 * (Q : ℝ) ^ (8 : ℕ) := by
        calc (2 * (Q : ℝ)) ^ 4 * ((2 ^ D₁ : ℕ) : ℝ)
            ≤ (16 * (Q : ℝ) ^ 4) * (6 * (Q : ℝ) ^ σ) := by
              rw [mul_pow, show (2 : ℝ) ^ 4 = 16 by norm_num]
              exact mul_le_mul_of_nonneg_left h2D₁_le (by positivity)
          _ ≤ (16 * (Q : ℝ) ^ 4) * (6 * (Q : ℝ) ^ (4 : ℕ)) := by gcongr
          _ = 96 * (Q : ℝ) ^ (8 : ℕ) := by ring
      have h100 : (100 : ℝ) * (Q : ℝ) ^ (8 : ℕ) ≤ Real.exp 5 * (Q : ℝ) ^ (8 : ℕ) :=
        mul_le_mul_of_nonneg_right he5 (by positivity)
      rw [Nat.cast_pow, Nat.cast_ofNat] at hmul
      push_cast; linarith
    have hc := clog_le_linear_log hQ_ge1 (B := 5) (by norm_num) harg
    push_cast; linarith [hlog1]
  have hLlog0_le : (((4 * Nat.clog 2 ((2 * Q) ^ 4 + 1) + 81 : ℕ) : ℝ)) ≤ 150 * (Real.log (Q : ℝ) + 1) := by
    have h1 : (2 * Q) ^ 4 + 1 ≤ (2 * Q) ^ 4 * (2 ^ D₁) + 1 :=
      Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by positivity)) 1
    have hc := Nat.clog_mono_right 2 h1
    exact (show (((4 * Nat.clog 2 ((2 * Q) ^ 4 + 1) + 81 : ℕ) : ℝ)) ≤
      (((4 * Nat.clog 2 ((2 * Q) ^ 4 * (2 ^ D₁) + 1) + 81 : ℕ) : ℝ)) by exact_mod_cast (by omega)).trans hLlog_le
  -- Bound the 5 terms + Archimedean term by `C_dom * ((log Q + 1)² Q^{α_exp} + (log Q)⁻¹)`.
  have hR_M : (σ * Real.log (Q : ℝ)) * (M_ψ / Real.log (Q : ℝ)) = σ * M_ψ := by
    field_simp [hlog_pos.ne']
  have hQ_rpow1 : (Q : ℝ) ^ ((σ - 3) / 2) ≤ (Q : ℝ) ^ α_exp :=
    Real.rpow_le_rpow_of_exponent_le hQ_ge1 (le_max_left _ _)
  have hQ_rpow2 : (Q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (Q : ℝ) ^ α_exp :=
    Real.rpow_le_rpow_of_exponent_le hQ_ge1 (le_max_right _ _)
  have hQ_rpow3 : (Q : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (Q : ℝ) ^ α_exp :=
    (Real.rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num : -(3 / 2 : ℝ) ≤ -(1 / 2 : ℝ))).trans hQ_rpow2
  have hsq2D₁ : Real.sqrt ((2 ^ D₁ : ℕ) : ℝ) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 3 * (Q : ℝ) ^ α_exp := by
    have h1 : Real.sqrt ((2 ^ D₁ : ℕ) : ℝ) ≤ 3 * (Q : ℝ) ^ (σ / 2) := by
      have hsq : Real.sqrt ((2 ^ D₁ : ℕ) : ℝ) ≤ Real.sqrt (6 * (Q : ℝ) ^ σ) := Real.sqrt_le_sqrt h2D₁_le
      rw [Real.sqrt_mul (by norm_num)] at hsq
      have hsqQ : Real.sqrt ((Q : ℝ) ^ σ) = (Q : ℝ) ^ (σ / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hQ_pos.le, show σ * (1 / 2 : ℝ) = σ / 2 by ring]
      rw [hsqQ] at hsq
      have h6 : Real.sqrt 6 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      exact hsq.trans (mul_le_mul_of_nonneg_right h6 (by positivity))
    calc Real.sqrt ((2 ^ D₁ : ℕ) : ℝ) * (Q : ℝ) ^ (-(3 / 2 : ℝ))
        ≤ (3 * (Q : ℝ) ^ (σ / 2)) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 3 * (Q : ℝ) ^ ((σ - 3) / 2) := by rw [mul_assoc, ← Real.rpow_add hQ_pos]; congr 2; ring
      _ ≤ 3 * (Q : ℝ) ^ α_exp := mul_le_mul_of_nonneg_left hQ_rpow1 (by norm_num)
  have h2D₂_q : (((2 ^ D₂ : ℕ) : ℝ) ^ (1 / 4 : ℝ)) / (Q : ℝ) ≤ 2 * (Q : ℝ) ^ α_exp := by
    have h1 : (((2 ^ D₂ : ℕ) : ℝ) ^ (1 / 4 : ℝ)) ≤ 2 * (Q : ℝ) ^ (σ / 8) := by
      have h := Real.rpow_le_rpow (Nat.cast_nonneg _) h2D₂_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hQ_pos.le] at h
      have h6 : (6 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
        have : ((6 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 ≤ 2 ^ 4 := by
          rw [← Real.rpow_natCast ((6 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]; norm_num
        exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) this
      exact h.trans (by rw [show σ / 2 * (1 / 4 : ℝ) = σ / 8 by ring]; exact mul_le_mul_of_nonneg_right h6 (by positivity))
    calc (((2 ^ D₂ : ℕ) : ℝ) ^ (1 / 4 : ℝ)) / (Q : ℝ)
        ≤ (2 * (Q : ℝ) ^ (σ / 8)) * (Q : ℝ) ^ (-(1 : ℝ)) := by
          rw [div_eq_mul_inv, Real.rpow_neg_one]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 2 * (Q : ℝ) ^ (σ / 8 - 1) := by rw [mul_assoc, ← Real.rpow_add hQ_pos, sub_eq_add_neg]
      _ ≤ 2 * (Q : ℝ) ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hQ_ge1 (by linarith)) (by norm_num)
      _ ≤ 2 * (Q : ℝ) ^ α_exp := mul_le_mul_of_nonneg_left hQ_rpow2 (by norm_num)
  have hsqrtN_q : Real.sqrt ((Nat.sqrt N + 1 : ℕ) : ℝ) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 2 * (Q : ℝ) ^ α_exp := by
    have h1 : ((Nat.sqrt N + 1 : ℕ) : ℝ) ≤ 3 * (Q : ℝ) ^ (σ / 2) := by
      have h1' : (1 : ℝ) ≤ (Q : ℝ) ^ (σ / 2) := Real.one_le_rpow hQ_ge1 (by positivity)
      push_cast; linarith [hsqrtN_le]
    have h2 : Real.sqrt ((Nat.sqrt N + 1 : ℕ) : ℝ) ≤ 2 * (Q : ℝ) ^ (σ / 4) := by
      have h := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_mul (by norm_num)] at h
      have hsqQ : Real.sqrt ((Q : ℝ) ^ (σ / 2)) = (Q : ℝ) ^ (σ / 4) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hQ_pos.le, show σ / 2 * (1 / 2 : ℝ) = σ / 4 by ring]
      rw [hsqQ] at h
      have h3 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      exact h.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
    calc Real.sqrt ((Nat.sqrt N + 1 : ℕ) : ℝ) * (Q : ℝ) ^ (-(3 / 2 : ℝ))
        ≤ (2 * (Q : ℝ) ^ (σ / 4)) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 2 * (Q : ℝ) ^ (σ / 4 - 3 / 2) := by rw [mul_assoc, ← Real.rpow_add hQ_pos, sub_eq_add_neg]
      _ ≤ 2 * (Q : ℝ) ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hQ_ge1 (by linarith)) (by norm_num)
      _ ≤ 2 * (Q : ℝ) ^ α_exp := mul_le_mul_of_nonneg_left hQ_rpow2 (by norm_num)
  have hlog_Q32 : (Real.log (Q : ℝ) + 1) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 := by
    have h1 : Real.log (Q : ℝ) + 1 ≤ 2 * (Q : ℝ) ^ (1 / 2 : ℝ) := by
      have hlt := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt (Q : ℝ) by positivity)
      rw [Real.log_sqrt hQ_pos.le, Real.sqrt_eq_rpow] at hlt
      have h1' : (1 : ℝ) ≤ (Q : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hQ_ge1 (by norm_num)
      linarith
    calc (Real.log (Q : ℝ) + 1) * (Q : ℝ) ^ (-(3 / 2 : ℝ))
        ≤ (2 * (Q : ℝ) ^ (1 / 2 : ℝ)) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 2 * (Q : ℝ) ^ (-(1 : ℝ)) := by rw [mul_assoc, ← Real.rpow_add hQ_pos]; congr 2; norm_num
      _ ≤ 1 := by rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_one hQ_pos]; exact_mod_cast (by omega : 2 ≤ Q)
  have hL1_ge : (1 : ℝ) ≤ Real.log (Q : ℝ) + 1 := by linarith
  have hmass_dom : 2 * C_W + gamma1MassErrConst k * C_W * (((4 * Nat.clog 2 ((2 * Q) ^ 4 + 1) + 81 : ℕ) : ℝ)) *
      (Q : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 2 * C_W + 200 * gamma1MassErrConst k * C_W + 1 := by
    have hC_nn : 0 ≤ gamma1MassErrConst k * C_W := mul_nonneg (gamma1MassErrConst_pos k).le hCW
    have h1 : gamma1MassErrConst k * C_W * (((4 * Nat.clog 2 ((2 * Q) ^ 4 + 1) + 81 : ℕ) : ℝ)) *
        (Q : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 150 * gamma1MassErrConst k * C_W := by
      calc _ ≤ gamma1MassErrConst k * C_W * (150 * (Real.log (Q : ℝ) + 1)) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) := by gcongr
        _ = 150 * (gamma1MassErrConst k * C_W) * ((Real.log (Q : ℝ) + 1) * (Q : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
        _ ≤ 150 * (gamma1MassErrConst k * C_W) * 1 := mul_le_mul_of_nonneg_left hlog_Q32 (by positivity)
        _ = 150 * gamma1MassErrConst k * C_W := by ring
    linarith
  have h1_le_sq : Real.log (Q : ℝ) + 1 ≤ (Real.log (Q : ℝ) + 1) ^ 2 := by
    rw [sq]; exact le_mul_of_one_le_right (by linarith) hL1_ge
  have hC1_nn : 0 ≤ gamma1OffDiagConst k * C_W * (σ * M_ψ) := by have := gamma1OffDiagConst_pos k; positivity
  have hC2_nn : 0 ≤ gamma1MassErrConst k * C_W * (σ * M_ψ) := by have := gamma1MassErrConst_pos k; positivity
  have hT1 : (D₁ : ℝ) * gamma1OffDiagConst k * C_W * (σ * Real.log (Q : ℝ) * (M_ψ / Real.log (Q : ℝ))) *
      (((4 * Nat.clog 2 ((2 * Q) ^ 4 * (2 ^ D₁) + 1) + 81 : ℕ) : ℝ)) *
      Real.sqrt ((2 ^ D₁ : ℕ) : ℝ) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      9000 * gamma1OffDiagConst k * C_W * (σ * M_ψ) * ((Real.log (Q : ℝ) + 1) ^ 2 * (Q : ℝ) ^ α_exp) := by
    rw [hR_M]
    calc _ = (gamma1OffDiagConst k * C_W * (σ * M_ψ)) * ((D₁ : ℝ) *
            (((4 * Nat.clog 2 ((2 * Q) ^ 4 * (2 ^ D₁) + 1) + 81 : ℕ) : ℝ))) *
            (Real.sqrt ((2 ^ D₁ : ℕ) : ℝ) * (Q : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
      _ ≤ (gamma1OffDiagConst k * C_W * (σ * M_ψ)) * ((20 * (Real.log (Q : ℝ) + 1)) * (150 * (Real.log (Q : ℝ) + 1))) *
            (3 * (Q : ℝ) ^ α_exp) := by gcongr
      _ = _ := by ring
  have hT2 : 6000 * C_W * (σ * Real.log (Q : ℝ) / 2 * (M_ψ / Real.log (Q : ℝ))) * (D₂ : ℝ) *
      (((2 ^ D₂ : ℕ) : ℝ) ^ (1 / 4 : ℝ)) / (Q : ℝ) ≤
      600000 * C_W * (σ * M_ψ) * ((Real.log (Q : ℝ) + 1) ^ 2 * (Q : ℝ) ^ α_exp) := by
    have hhalf : σ * Real.log (Q : ℝ) / 2 * (M_ψ / Real.log (Q : ℝ)) = (σ * M_ψ) / 2 := by field_simp [hlog_pos.ne']
    rw [hhalf]
    calc _ = (3000 * C_W * (σ * M_ψ)) * (D₂ : ℝ) * ((((2 ^ D₂ : ℕ) : ℝ) ^ (1 / 4 : ℝ)) / (Q : ℝ)) := by ring
      _ ≤ (3000 * C_W * (σ * M_ψ)) * (20 * (Real.log (Q : ℝ) + 1)) * (2 * (Q : ℝ) ^ α_exp) := by gcongr
      _ ≤ (3000 * C_W * (σ * M_ψ)) * (20 * (Real.log (Q : ℝ) + 1) ^ 2) * (2 * (Q : ℝ) ^ α_exp) := by gcongr
      _ = 120000 * (C_W * (σ * M_ψ) * ((Real.log (Q : ℝ) + 1) ^ 2 * (Q : ℝ) ^ α_exp)) := by ring
      _ ≤ 600000 * C_W * (σ * M_ψ) * ((Real.log (Q : ℝ) + 1) ^ 2 * (Q : ℝ) ^ α_exp) := by
          have : 0 ≤ C_W * (σ * M_ψ) * ((Real.log (Q : ℝ) + 1) ^ 2 * (Q : ℝ) ^ α_exp) := by positivity
          linarith
  have hT3 : gamma1MassErrConst k * C_W * (σ * Real.log (Q : ℝ) / 2 * (M_ψ / Real.log (Q : ℝ))) * (D₂ : ℝ) *
      (((4 * Nat.clog 2 ((2 * Q) ^ 4 + 1) + 81 : ℕ) : ℝ)) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      6000 * gamma1MassErrConst k * C_W * (σ * M_ψ) * ((Real.log (Q : ℝ) + 1) ^ 2 * (Q : ℝ) ^ α_exp) := by
    have hhalf : σ * Real.log (Q : ℝ) / 2 * (M_ψ / Real.log (Q : ℝ)) = (σ * M_ψ) / 2 := by field_simp [hlog_pos.ne']
    rw [hhalf]
    calc _ = (gamma1MassErrConst k * C_W * (σ * M_ψ) / 2) * ((D₂ : ℝ) *
            (((4 * Nat.clog 2 ((2 * Q) ^ 4 + 1) + 81 : ℕ) : ℝ))) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) := by ring
      _ ≤ (gamma1MassErrConst k * C_W * (σ * M_ψ) / 2) * ((20 * (Real.log (Q : ℝ) + 1)) * (150 * (Real.log (Q : ℝ) + 1))) *
            (Q : ℝ) ^ α_exp := by gcongr
      _ = 1500 * (gamma1MassErrConst k * C_W * (σ * M_ψ) * ((Real.log (Q : ℝ) + 1) ^ 2 * (Q : ℝ) ^ α_exp)) := by ring
      _ ≤ 6000 * gamma1MassErrConst k * C_W * (σ * M_ψ) * ((Real.log (Q : ℝ) + 1) ^ 2 * (Q : ℝ) ^ α_exp) := by
          have : 0 ≤ gamma1MassErrConst k * C_W * (σ * M_ψ) * ((Real.log (Q : ℝ) + 1) ^ 2 * (Q : ℝ) ^ α_exp) := by positivity
          linarith
  have hT4 : 2 * (D₁ : ℝ) * Real.sqrt ((Nat.sqrt N + 1 : ℕ) : ℝ) * gamma1OffDiagConst k * C_W *
      (σ * Real.log (Q : ℝ) * (M_ψ / Real.log (Q : ℝ))) *
      (((4 * Nat.clog 2 ((2 * Q) ^ 4 * (2 ^ D₁) + 1) + 81 : ℕ) : ℝ)) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      12000 * gamma1OffDiagConst k * C_W * (σ * M_ψ) * ((Real.log (Q : ℝ) + 1) ^ 2 * (Q : ℝ) ^ α_exp) := by
    rw [hR_M]
    have h2C1_nn : 0 ≤ 2 * gamma1OffDiagConst k * C_W * (σ * M_ψ) := by linarith only [hC1_nn]
    calc _ = (2 * gamma1OffDiagConst k * C_W * (σ * M_ψ)) * ((D₁ : ℝ) *
            (((4 * Nat.clog 2 ((2 * Q) ^ 4 * (2 ^ D₁) + 1) + 81 : ℕ) : ℝ))) *
            (Real.sqrt ((Nat.sqrt N + 1 : ℕ) : ℝ) * (Q : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
      _ ≤ (2 * gamma1OffDiagConst k * C_W * (σ * M_ψ)) * ((20 * (Real.log (Q : ℝ) + 1)) * (150 * (Real.log (Q : ℝ) + 1))) *
            (2 * (Q : ℝ) ^ α_exp) := by gcongr
      _ = _ := by ring
  have hT5 : 2 * ((Real.log 2 * (M_ψ / Real.log (Q : ℝ)) / 2) *
      (2 * C_W + gamma1MassErrConst k * C_W * (((4 * Nat.clog 2 ((2 * Q) ^ 4 + 1) + 81 : ℕ) : ℝ)) *
        (Q : ℝ) ^ (-(3 / 2 : ℝ)))) +
      (C_arch / Real.log (Q : ℝ)) *
        (2 * C_W + gamma1MassErrConst k * C_W * (((4 * Nat.clog 2 ((2 * Q) ^ 4 + 1) + 81 : ℕ) : ℝ)) *
          (Q : ℝ) ^ (-(3 / 2 : ℝ))) ≤
      (Real.log 2 * M_ψ + C_arch) * (2 * C_W + 200 * gamma1MassErrConst k * C_W + 1) * (Real.log (Q : ℝ))⁻¹ := by
    have hfactor : 2 * ((Real.log 2 * (M_ψ / Real.log (Q : ℝ)) / 2) *
          (2 * C_W + gamma1MassErrConst k * C_W * (((4 * Nat.clog 2 ((2 * Q) ^ 4 + 1) + 81 : ℕ) : ℝ)) *
            (Q : ℝ) ^ (-(3 / 2 : ℝ)))) +
        (C_arch / Real.log (Q : ℝ)) *
          (2 * C_W + gamma1MassErrConst k * C_W * (((4 * Nat.clog 2 ((2 * Q) ^ 4 + 1) + 81 : ℕ) : ℝ)) *
            (Q : ℝ) ^ (-(3 / 2 : ℝ))) =
        (Real.log 2 * M_ψ + C_arch) *
          (2 * C_W + gamma1MassErrConst k * C_W * (((4 * Nat.clog 2 ((2 * Q) ^ 4 + 1) + 81 : ℕ) : ℝ)) *
            (Q : ℝ) ^ (-(3 / 2 : ℝ))) * (Real.log (Q : ℝ))⁻¹ := by ring
    rw [hfactor]
    have hnn : 0 ≤ Real.log 2 * M_ψ + C_arch := by have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmass_dom hnn) (by positivity)
  have htri := norm_add_le
    (gamma1FamilySum (B Q) (W Q) 1 (fun q _ χ i =>
      (∑' ρ : Gamma1ZeroCarrier q (by omega) ((B Q).b q χ i).1,
        (analyticOrderNatAt (completedLStdGamma1 q (by omega) ((B Q).b q χ i).1) ρ.1 : ℂ) *
          Zeta23.WeilEF.Hfn (scaledKernel Q ψ) ρ.1) - archTermGamma1 Q (k : ℤ) (scaledKernel Q ψ)))
    (gamma1FamilySum (B Q) (W Q) 1 (fun _ _ _ _ => archTermGamma1 1 (k : ℤ) (scaledKernel Q ψ)))
  have hnonneg_A : 0 ≤ (Real.log (Q : ℝ) + 1) ^ 2 * (Q : ℝ) ^ α_exp := by positivity
  have hnonneg_B : 0 ≤ (Real.log (Q : ℝ))⁻¹ := by positivity
  have hsum_all := htri.trans (add_le_add hmain_bd harch_fam)
  set A_val : ℝ := (Real.log (Q : ℝ) + 1) ^ 2 * (Q : ℝ) ^ α_exp
  set B_val : ℝ := (Real.log (Q : ℝ))⁻¹
  have hcomb_AB :
      2 * (9000 * gamma1OffDiagConst k * C_W * (σ * M_ψ) * A_val +
        600000 * C_W * (σ * M_ψ) * A_val +
        6000 * gamma1MassErrConst k * C_W * (σ * M_ψ) * A_val +
        12000 * gamma1OffDiagConst k * C_W * (σ * M_ψ) * A_val) +
      (Real.log 2 * M_ψ + C_arch) * (2 * C_W + 200 * gamma1MassErrConst k * C_W + 1) * B_val ≤
      C_dom * (A_val + B_val) := by
    have hnn_arch : 0 ≤ (Real.log 2 * M_ψ + C_arch) * (2 * C_W + 200 * gamma1MassErrConst k * C_W + 1) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
      have := gamma1MassErrConst_pos k; positivity
    have hnn_S : 0 ≤ 9000 * gamma1OffDiagConst k * C_W * (σ * M_ψ) +
        600000 * C_W * (σ * M_ψ) + 6000 * gamma1MassErrConst k * C_W * (σ * M_ψ) +
        12000 * gamma1OffDiagConst k * C_W * (σ * M_ψ) := by
      have := gamma1OffDiagConst_pos k; have := gamma1MassErrConst_pos k; positivity
    set S_A : ℝ := 9000 * gamma1OffDiagConst k * C_W * (σ * M_ψ) +
        600000 * C_W * (σ * M_ψ) + 6000 * gamma1MassErrConst k * C_W * (σ * M_ψ) +
        12000 * gamma1OffDiagConst k * C_W * (σ * M_ψ)
    set S_B : ℝ := (Real.log 2 * M_ψ + C_arch) * (2 * C_W + 200 * gamma1MassErrConst k * C_W + 1)
    have hA_le : 2 * S_A * A_val ≤ C_dom * A_val :=
      mul_le_mul_of_nonneg_right (by dsimp only [C_dom, S_A, S_B]; linarith) hnonneg_A
    have hB_le : S_B * B_val ≤ C_dom * B_val :=
      mul_le_mul_of_nonneg_right (by dsimp only [C_dom, S_A, S_B]; linarith) hnonneg_B
    calc 2 * (9000 * gamma1OffDiagConst k * C_W * (σ * M_ψ) * A_val +
            600000 * C_W * (σ * M_ψ) * A_val +
            6000 * gamma1MassErrConst k * C_W * (σ * M_ψ) * A_val +
            12000 * gamma1OffDiagConst k * C_W * (σ * M_ψ) * A_val) +
          (Real.log 2 * M_ψ + C_arch) * (2 * C_W + 200 * gamma1MassErrConst k * C_W + 1) * B_val
        = 2 * S_A * A_val + S_B * B_val := by dsimp only [S_A, S_B]; ring
      _ ≤ C_dom * A_val + C_dom * B_val := add_le_add hA_le hB_le
      _ = C_dom * (A_val + B_val) := by ring
  dsimp only [A_val, B_val] at hcomb_AB
  refine hsum_all.trans ?_
  dsimp only [N, D₁, D₂] at hT1 hT2 hT3 hT4 hT5 ⊢
  linarith only [hT1, hT2, hT3, hT4, hT5, hcomb_AB]

/-- **TRACK 1 NORMALIZED RATIO THEOREM (`Filter.Tendsto ... atTop (𝓝 (ψ 0))`, ALL `k ≥ 2`, `0 < σ < 3`):**
On full dyadic ranges `Qset Q = Finset.Ico Q (2 * Q)` with positive real weights
`c_W / Q² ≤ W Q q ≤ C_W / Q²` (`0 < c_W ≤ C_W`), the family mass denominator is eventually
`≥ c_W / 40 > 0` (`gamma1FamilySum_one_lower_eventually`), and the normalized family 1-level density
converges to the unitary main term `ψ 0` for EVERY `k ≥ 2`, EVERY `0 < σ < 3`, and EVERY even
real-valued `ψ ∈ C_c²(ℝ)` supported in `[-σ, σ]` (**ZERO Deligne**, ZERO external external-hypothesis structs!). -/
theorem gamma1_track1_one_level_density_tendsto_all_k {k : ℕ} (hk : 2 ≤ k) {σ c_W C_W : ℝ}
    (hσ0 : 0 < σ) (hσ3 : σ < 3) (hcW : 0 < c_W) (hcC : c_W ≤ C_W)
    {ψ : ℝ → ℂ} (hψ2 : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ)
    (heven : ∀ u : ℝ, ψ (-u) = ψ u) (hreal : ∀ u : ℝ, conj (ψ u) = ψ u)
    (hsupp : ∀ v : ℝ, σ < |v| → ψ v = 0)
    (W : ℕ → ℕ → ℝ) (hW_bd : ∀ Q : ℕ, 1 ≤ Q → ∀ q ∈ Finset.Ico Q (2 * Q),
      c_W / (Q : ℝ) ^ 2 ≤ W Q q ∧ W Q q ≤ C_W / (Q : ℝ) ^ 2)
    (B : ∀ Q : ℕ, Gamma1CuspBasis k (Finset.Ico Q (2 * Q)))
    (hB_new : ∀ Q : ℕ, 1 ≤ Q → ∀ q ∈ Finset.Ico Q (2 * Q), ∀ [NeZero q], ∀ χ ∈ primParityChars q k,
      ∀ i : (B Q).ι q χ, IsNebentypusHeckeNewform q (k : ℤ) χ ((B Q).b q χ i)) :
    (∃ Q₀ : ℕ, ∀ Q ≥ Q₀, c_W / 40 ≤
      ‖gamma1FamilySum (B Q) (fun q => (W Q q : ℂ)) 1 (fun _ _ _ _ => 1)‖) ∧
    Tendsto (fun Q : ℕ =>
      gamma1FamilySum (B Q) (fun q => (W Q q : ℂ)) 1 (fun q _ χ i =>
        ∑' ρ : Gamma1ZeroCarrier q (by omega) ((B Q).b q χ i).1,
          (analyticOrderNatAt (completedLStdGamma1 q (by omega) ((B Q).b q χ i).1) ρ.1 : ℂ) *
            Zeta23.WeilEF.Hfn (scaledKernel Q ψ) ρ.1) /
      gamma1FamilySum (B Q) (fun q => (W Q q : ℂ)) 1 (fun _ _ _ _ => 1))
      atTop (nhds (ψ 0)) := by
  obtain ⟨Q₀, hQ₀20, hlow⟩ := gamma1FamilySum_one_lower_eventually hk hcW hcC
  have hmass_low : ∀ Q ≥ Q₀, c_W / 40 ≤
      ‖gamma1FamilySum (B Q) (fun q => (W Q q : ℂ)) 1 (fun _ _ _ _ => 1)‖ := fun Q hQ =>
    (hlow Q hQ (W Q) (B Q) (hW_bd Q (by omega))).2
  refine ⟨⟨Q₀, hmass_low⟩, ?_⟩
  have hW_norm : ∀ Q : ℕ, 1 ≤ Q → ∀ q ∈ Finset.Ico Q (2 * Q),
      ‖(W Q q : ℂ)‖ ≤ C_W / (Q : ℝ) ^ 2 := fun Q hQ q hq => by
    have hq_bd := hW_bd Q hQ q hq
    rw [Complex.norm_real, Real.norm_of_nonneg (le_trans (by positivity) hq_bd.1)]
    exact hq_bd.2
  have hcent := gamma1_track1_centered_tendsto_zero_all_k hk hσ0 hσ3 (le_trans hcW.le hcC)
    hψ2 hψc heven hreal hsupp (fun Q => Finset.Ico Q (2 * Q)) (fun _ _ => Finset.Subset.refl _)
    (fun Q q => (W Q q : ℂ)) hW_norm B hB_new
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hcent_norm : Tendsto (fun Q : ℕ =>
      (40 / c_W) * ‖gamma1FamilySum (B Q) (fun q => (W Q q : ℂ)) 1 (fun q _ χ i =>
        (∑' ρ : Gamma1ZeroCarrier q (by omega) ((B Q).b q χ i).1,
          (analyticOrderNatAt (completedLStdGamma1 q (by omega) ((B Q).b q χ i).1) ρ.1 : ℂ) *
            Zeta23.WeilEF.Hfn (scaledKernel Q ψ) ρ.1) - ψ 0)‖)
      atTop (nhds 0) := by
    simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hcent).const_mul (40 / c_W)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hcent_norm
  filter_upwards [Filter.eventually_ge_atTop (max Q₀ 1)] with Q hQ
  have hQ0 : Q₀ ≤ Q := le_trans (le_max_left _ _) hQ
  set D : ℂ := gamma1FamilySum (B Q) (fun q => (W Q q : ℂ)) 1 (fun _ _ _ _ => 1)
  have hD_ge : c_W / 40 ≤ ‖D‖ := hmass_low Q hQ0
  have hD_pos : 0 < ‖D‖ := lt_of_lt_of_le (by positivity) hD_ge
  have hD_ne : D ≠ 0 := norm_ne_zero_iff.mp hD_pos.ne'
  have hnum_eq :
      gamma1FamilySum (B Q) (fun q => (W Q q : ℂ)) 1 (fun q _ χ i =>
        (∑' ρ : Gamma1ZeroCarrier q (by omega) ((B Q).b q χ i).1,
          (analyticOrderNatAt (completedLStdGamma1 q (by omega) ((B Q).b q χ i).1) ρ.1 : ℂ) *
            Zeta23.WeilEF.Hfn (scaledKernel Q ψ) ρ.1) - ψ 0) =
      gamma1FamilySum (B Q) (fun q => (W Q q : ℂ)) 1 (fun q _ χ i =>
        ∑' ρ : Gamma1ZeroCarrier q (by omega) ((B Q).b q χ i).1,
          (analyticOrderNatAt (completedLStdGamma1 q (by omega) ((B Q).b q χ i).1) ρ.1 : ℂ) *
            Zeta23.WeilEF.Hfn (scaledKernel Q ψ) ρ.1) - ψ 0 * D := by
    rw [gamma1FamilySum_sub]
    congr 1
    have hconst : gamma1FamilySum (B Q) (fun q => (W Q q : ℂ)) 1 (fun _ _ _ _ => ψ 0) =
        ψ 0 * D := by
      unfold D gamma1FamilySum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs with hq0
      · simp
      · rw [mul_left_comm]
        refine congrArg (((W Q q : ℂ)) * ·) ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun χ _ => ?_
        rw [mul_left_comm]
        refine congrArg (χ ((1 : ℕ) : ZMod q) * ·) ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
    exact hconst
  have hsub_div :
      gamma1FamilySum (B Q) (fun q => (W Q q : ℂ)) 1 (fun q _ χ i =>
        ∑' ρ : Gamma1ZeroCarrier q (by omega) ((B Q).b q χ i).1,
          (analyticOrderNatAt (completedLStdGamma1 q (by omega) ((B Q).b q χ i).1) ρ.1 : ℂ) *
            Zeta23.WeilEF.Hfn (scaledKernel Q ψ) ρ.1) / D - ψ 0 =
      gamma1FamilySum (B Q) (fun q => (W Q q : ℂ)) 1 (fun q _ χ i =>
        (∑' ρ : Gamma1ZeroCarrier q (by omega) ((B Q).b q χ i).1,
          (analyticOrderNatAt (completedLStdGamma1 q (by omega) ((B Q).b q χ i).1) ρ.1 : ℂ) *
            Zeta23.WeilEF.Hfn (scaledKernel Q ψ) ρ.1) - ψ 0) / D := by
    rw [hnum_eq, sub_div, mul_div_cancel_right₀ _ hD_ne]
  rw [hsub_div, norm_div, div_eq_mul_inv, mul_comm]
  have hinv_le : ‖D‖⁻¹ ≤ 40 / c_W := by
    rw [show (40 : ℝ) / c_W = (c_W / 40)⁻¹ by field_simp [hcW.ne']]
    exact inv_anti₀ (by positivity) hD_ge
  exact mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _)

/-! ## Concrete Non-Vacuity Witness (`k = 2`, `σ = 5/2`, `quinticBump`, non-vacuous `q = 5`) -/

/-- Non-vacuity witness: `gamma1_track1_one_level_density_tendsto_all_k` instantiated at `k = 2`,
`σ = 5 / 2 < 3`, `c_W = C_W = 1`, `W Q q = 1 / Q²`, and `ψ = quinticBump` (with `ψ 0 = 1`),
paired with proved nonemptiness of `primParityChars 5 2` and `primParityChars 5 3`. -/
example (B : ∀ Q : ℕ, Gamma1CuspBasis 2 (Finset.Ico Q (2 * Q)))
    (hB_new : ∀ Q : ℕ, 1 ≤ Q → ∀ q ∈ Finset.Ico Q (2 * Q), ∀ [NeZero q], ∀ χ ∈ primParityChars q 2,
      ∀ i : (B Q).ι q χ, IsNebentypusHeckeNewform q (2 : ℤ) χ ((B Q).b q χ i)) :
    (primParityChars 5 2).Nonempty ∧ (primParityChars 5 3).Nonempty ∧
    quinticBump 0 = 1 ∧
    Tendsto (fun Q : ℕ =>
      gamma1FamilySum (B Q) (fun _ => ((1 / (Q : ℝ) ^ 2 : ℝ) : ℂ)) 1 (fun q _ χ i =>
        ∑' ρ : Gamma1ZeroCarrier q (by omega) ((B Q).b q χ i).1,
          (analyticOrderNatAt (completedLStdGamma1 q (by omega) ((B Q).b q χ i).1) ρ.1 : ℂ) *
            Zeta23.WeilEF.Hfn (scaledKernel Q quinticBump) ρ.1) /
      gamma1FamilySum (B Q) (fun _ => ((1 / (Q : ℝ) ^ 2 : ℝ) : ℂ)) 1 (fun _ _ _ _ => 1))
      atTop (nhds 1) := by
  have hsupp : ∀ v : ℝ, (5 / 2 : ℝ) < |v| → quinticBump v = 0 := fun v hv => by
    rw [lt_abs] at hv
    rcases hv with h | h
    · simp [quinticBump, quinticBumpReal,
        halfSplitCutoff_eq_zero_of_le (by linarith : -v + 1 ≤ -(1 / 2 : ℝ))]
    · simp [quinticBump, quinticBumpReal,
        halfSplitCutoff_eq_zero_of_le (by linarith : v + 1 ≤ -(1 / 2 : ℝ))]
  have ht := (gamma1_track1_one_level_density_tendsto_all_k (k := 2) le_rfl (σ := 5 / 2)
    (c_W := 1) (C_W := 1) (by norm_num) (by norm_num) zero_lt_one le_rfl
    contDiff_quinticBump hasCompactSupport_quinticBump quinticBump_even quinticBump_real hsupp
    (fun Q _ => 1 / (Q : ℝ) ^ 2) (fun _ _ _ _ => ⟨le_rfl, le_rfl⟩) B hB_new).2
  rw [quinticBump_zero] at ht
  exact ⟨primParityChars_prime_nonempty (by decide) (by omega) 2,
    primParityChars_prime_nonempty (by decide) (by omega) 3, quinticBump_zero, ht⟩

end

end Gamma1Density
