/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Gamma1Density.ArchimedeanAndAllKOffDiag
import Foundations.LibGL2Gamma1.Gamma1PolytopeAndParseval

/-!
# `Gamma1Density` — Track 2A All-`n` `R_n^{ALS}` Polytope Family-Level `Filter.Tendsto` (ALL `k ≥ 2`)

100% pure-Mathlib (`Bucket B = 0`, zero Deligne, zero Weil/Weight2/EF/QLS/RS-FE hypotheses, zero
external-hypothesis shells; Track 2B natural lift strictly separated) formalization of **Track 2A (Theorem 1.2)** on actual `nebentypusSubmodule q (k : ℤ) χ` bases for
**ALL weights `k ≥ 2`**:

1. `gamma1_track2a_held_outside_cs_bound_all_k`: unified ALL `k ≥ 2` held-outside-CS bilinear
   reduced-fraction ALS bound (`M₀ · √N₀ · Q^{-3/2} · log`).
2. `gamma1_track2a_symmetric_bilinear_bound_all_k`: symmetric `min (M₀ √N₀) (N₀ √M₀) · Q^{-3/2}`
   bound via complex-conjugation symmetry of `gamma1FamilySum`, handling BOTH `u_A ≤ u_B` and
   `u_B < u_A` uniformly for ALL `k ≥ 2`!
3. `gamma1_track2a_bilinear_tendsto_all_k`: true raw-Mathlib family-level
   `Filter.Tendsto ... atTop (𝓝 0)` on `nebentypusSubmodule q (k : ℤ) χ` for EVERY `k ≥ 2`, EVERY
   `n ≥ 1`, EVERY `σ ∈ R_n^{ALS} = {2 ∑ σ_j - max_i σ_i < 3}`, and EVERY bipartition `A ⊔ B = univ`.
4. `gamma1_track2a_polytope_complementarity_and_gap`: strict complementarity of
   `R_n^union = R_n^{(8/3)} ∪ R_n^{ALS}` (`(5/2, 1/5)`, `(1/2, 1/2, 1/2)`) and exact gap witness
   `(21/10, 4/5)` (`track2aALSExp (21/10) (4/5) = 7/20`).
-/

set_option autoImplicit false

namespace Gamma1Density

open Complex Real Finset Filter Topology CongruenceSubgroup
open FormalMath.ModularForms Foundations.LibGL2
open Foundations.LibGL2Gamma1
open scoped Real BigOperators Classical ComplexConjugate

noncomputable section

/-! ## 1. Unified All-`k ≥ 2` Held-Outside-CS & Symmetric `min` Bilinear Bounds -/

private lemma gamma1FamilySum_conj_one {k : ℕ} {Qset : Finset ℕ} (B : Gamma1CuspBasis k Qset)
    (W : ℕ → ℂ) (F : (q : ℕ) → [NeZero q] → (χ : DirichletCharacter ℂ q) → B.ι q χ → ℂ) :
    conj (gamma1FamilySum B W 1 F) =
      gamma1FamilySum B (fun q => conj (W q)) 1 (fun q _ χ i => conj (F q χ i)) := by
  unfold gamma1FamilySum
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs with hq
  · simp
  · rw [map_mul, map_sum]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun χ _ => ?_)
    rw [map_mul, Nat.cast_one, map_one, map_one, map_sum]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_mul, Complex.conj_ofReal]

/-- **Unified All-`k ≥ 2` Held-Outside-CS Bilinear Family Off-Diagonal Bound (ZERO external-hypothesis):**
Holds `m ∈ S_M ⊆ [M₀, 2 M₀)` outside the unified ALL `k ≥ 2` reduced-fraction ALS engine
(`gamma1_dyadic_offdiag_bound_all_k`) over `n ∈ S_N ⊆ [N₀, 2 N₀)` (`Disjoint S_M S_N`), giving
`O_k(C_W C_α C_β · M₀ · √N₀ · Q^{-3/2} · log)` for BOTH `k = 2` AND `k ≥ 3`! -/
theorem gamma1_track2a_held_outside_cs_bound_all_k {k Q M₀ N₀ : ℕ} (hk : 2 ≤ k) (hQ : 1 ≤ Q)
    (hM₀ : 1 ≤ M₀) (hN₀ : 1 ≤ N₀)
    {S_M S_N : Finset ℕ} (hSM : S_M ⊆ Finset.Ico M₀ (2 * M₀)) (hSN : S_N ⊆ Finset.Ico N₀ (2 * N₀))
    (hdisj : Disjoint S_M S_N) {Qset : Finset ℕ} (hQsub : Qset ⊆ Finset.Ico Q (2 * Q))
    {C_W C_α C_β : ℝ} (hCW : 0 ≤ C_W) (hCα : 0 ≤ C_α) (hCβ : 0 ≤ C_β) (W α β : ℕ → ℂ)
    (hW_bd : ∀ q ∈ Qset, ‖W q‖ ≤ C_W / (Q : ℝ) ^ 2)
    (hα_bd : ∀ n ∈ S_N, ‖α n‖ ≤ C_α / Real.sqrt (N₀ : ℝ))
    (hβ_bd : ∀ m ∈ S_M, ‖β m‖ ≤ C_β / Real.sqrt (M₀ : ℝ))
    (B : Gamma1CuspBasis k Qset) :
    ‖gamma1FamilySum B W 1 (fun q _ χ i =>
        (∑ m ∈ S_M, β m * conj (normHeckeCoeffGamma1 (B.b q χ i).1 m)) *
        (∑ n ∈ S_N, α n * normHeckeCoeffGamma1 (B.b q χ i).1 n))‖ ≤
      Real.sqrt 2 * gamma1OffDiagConst k * C_W * C_α * C_β *
        (((4 * Nat.clog 2 ((2 * Q) ^ 4 * (2 * M₀) ^ 2 * N₀ + 1) + 81 : ℕ) : ℝ)) *
        (M₀ : ℝ) * Real.sqrt (N₀ : ℝ) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcardM : (S_M.card : ℝ) ≤ (M₀ : ℝ) := by
    have hc := Finset.card_le_card hSM
    rw [Nat.card_Ico, show 2 * M₀ - M₀ = M₀ by omega] at hc; exact_mod_cast hc
  have hrewrite :
      gamma1FamilySum B W 1 (fun q _ χ i =>
        (∑ m ∈ S_M, β m * conj (normHeckeCoeffGamma1 (B.b q χ i).1 m)) *
        (∑ n ∈ S_N, α n * normHeckeCoeffGamma1 (B.b q χ i).1 n)) =
      ∑ m ∈ S_M, β m * gamma1FamilySum B W 1 (fun q _ χ i =>
        conj (normHeckeCoeffGamma1 (B.b q χ i).1 m) *
          ∑ n ∈ S_N, α n * normHeckeCoeffGamma1 (B.b q χ i).1 n) := by
    have h1 : gamma1FamilySum B W 1 (fun q _ χ i =>
          (∑ m ∈ S_M, β m * conj (normHeckeCoeffGamma1 (B.b q χ i).1 m)) *
          (∑ n ∈ S_N, α n * normHeckeCoeffGamma1 (B.b q χ i).1 n)) =
        gamma1FamilySum B W 1 (fun q _ χ i =>
          ∑ m ∈ S_M, β m * (conj (normHeckeCoeffGamma1 (B.b q χ i).1 m) *
            ∑ n ∈ S_N, α n * normHeckeCoeffGamma1 (B.b q χ i).1 n)) :=
      gamma1FamilySum_congr B W 1 fun _ _ _ _ _ _ => by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, gamma1FamilySum_finset_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold gamma1FamilySum
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs with hq0
    · simp
    · rw [mul_left_comm]
      refine congrArg (W q * ·) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [mul_left_comm]
      refine congrArg (_ * ·) ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  rw [hrewrite]
  have hterm : ∀ m ∈ S_M,
      ‖β m * gamma1FamilySum B W 1 (fun q _ χ i =>
          conj (normHeckeCoeffGamma1 (B.b q χ i).1 m) *
            ∑ n ∈ S_N, α n * normHeckeCoeffGamma1 (B.b q χ i).1 n)‖ ≤
        Real.sqrt 2 * gamma1OffDiagConst k * C_W * C_α * C_β *
          (((4 * Nat.clog 2 ((2 * Q) ^ 4 * (2 * M₀) ^ 2 * N₀ + 1) + 81 : ℕ) : ℝ)) *
          Real.sqrt (N₀ : ℝ) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) := fun m hm => by
    have ⟨hm_lo, hm_hi⟩ := Finset.mem_Ico.mp (hSM hm)
    have hne : ∀ n ∈ S_N, m ≠ n := fun n hn hmn =>
      Finset.disjoint_left.mp hdisj hm (hmn ▸ hn)
    have hpet := gamma1_dyadic_offdiag_bound_all_k hk (m_pet := m) (by omega) hQ hN₀ hSN hne
      hQsub hCW hCα 1 W α hW_bd hα_bd B
    have hclog : (((4 * Nat.clog 2 ((2 * Q) ^ 4 * m ^ 2 * N₀ + 1) + 81 : ℕ) : ℝ)) ≤
        (((4 * Nat.clog 2 ((2 * Q) ^ 4 * (2 * M₀) ^ 2 * N₀ + 1) + 81 : ℕ) : ℝ)) := by
      have hm2 : m ^ 2 ≤ (2 * M₀) ^ 2 := Nat.pow_le_pow_left hm_hi.le 2
      have harg : (2 * Q) ^ 4 * m ^ 2 * N₀ + 1 ≤ (2 * Q) ^ 4 * (2 * M₀) ^ 2 * N₀ + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right N₀ (Nat.mul_le_mul_left _ hm2)) 1
      have hc := Nat.clog_mono_right 2 harg
      exact_mod_cast (by omega : 4 * Nat.clog 2 ((2 * Q) ^ 4 * m ^ 2 * N₀ + 1) + 81 ≤
        4 * Nat.clog 2 ((2 * Q) ^ 4 * (2 * M₀) ^ 2 * N₀ + 1) + 81)
    have hsq : Real.sqrt ((m * N₀ : ℕ) : ℝ) ≤ Real.sqrt 2 * Real.sqrt (M₀ : ℝ) * Real.sqrt (N₀ : ℝ) := by
      have hle : ((m * N₀ : ℕ) : ℝ) ≤ 2 * (M₀ : ℝ) * (N₀ : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_right N₀ hm_hi.le
      calc Real.sqrt ((m * N₀ : ℕ) : ℝ) ≤ Real.sqrt (2 * (M₀ : ℝ) * (N₀ : ℝ)) := Real.sqrt_le_sqrt hle
        _ = Real.sqrt (2 * (M₀ : ℝ)) * Real.sqrt (N₀ : ℝ) := Real.sqrt_mul (by positivity) _
        _ = Real.sqrt 2 * Real.sqrt (M₀ : ℝ) * Real.sqrt (N₀ : ℝ) := by rw [Real.sqrt_mul (by norm_num)]
    have hcancel : (C_β / Real.sqrt (M₀ : ℝ)) * (Real.sqrt 2 * Real.sqrt (M₀ : ℝ) * Real.sqrt (N₀ : ℝ)) =
        Real.sqrt 2 * C_β * Real.sqrt (N₀ : ℝ) := by
      have hsM : Real.sqrt (M₀ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hM₀_pos).ne'
      field_simp [hsM]
    have hC_pos := gamma1OffDiagConst_pos k
    rw [norm_mul]
    calc ‖β m‖ * _ ≤ (C_β / Real.sqrt (M₀ : ℝ)) *
          (gamma1OffDiagConst k * C_W * C_α *
            (((4 * Nat.clog 2 ((2 * Q) ^ 4 * (2 * M₀) ^ 2 * N₀ + 1) + 81 : ℕ) : ℝ)) *
            (Real.sqrt 2 * Real.sqrt (M₀ : ℝ) * Real.sqrt (N₀ : ℝ)) * (Q : ℝ) ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul (hβ_bd m hm) (hpet.trans (by gcongr)) (norm_nonneg _) (by positivity)
      _ = gamma1OffDiagConst k * C_W * C_α *
          (((4 * Nat.clog 2 ((2 * Q) ^ 4 * (2 * M₀) ^ 2 * N₀ + 1) + 81 : ℕ) : ℝ)) *
          ((C_β / Real.sqrt (M₀ : ℝ)) * (Real.sqrt 2 * Real.sqrt (M₀ : ℝ) * Real.sqrt (N₀ : ℝ))) *
          (Q : ℝ) ^ (-(3 / 2 : ℝ)) := by ring
      _ = _ := by rw [hcancel]; ring
  calc _ ≤ ∑ m ∈ S_M, ‖β m * gamma1FamilySum B W 1 (fun q _ χ i =>
          conj (normHeckeCoeffGamma1 (B.b q χ i).1 m) *
            ∑ n ∈ S_N, α n * normHeckeCoeffGamma1 (B.b q χ i).1 n)‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ S_M, (Real.sqrt 2 * gamma1OffDiagConst k * C_W * C_α * C_β *
          (((4 * Nat.clog 2 ((2 * Q) ^ 4 * (2 * M₀) ^ 2 * N₀ + 1) + 81 : ℕ) : ℝ)) *
          Real.sqrt (N₀ : ℝ) * (Q : ℝ) ^ (-(3 / 2 : ℝ))) := Finset.sum_le_sum hterm
    _ = (S_M.card : ℝ) * (Real.sqrt 2 * gamma1OffDiagConst k * C_W * C_α * C_β *
          (((4 * Nat.clog 2 ((2 * Q) ^ 4 * (2 * M₀) ^ 2 * N₀ + 1) + 81 : ℕ) : ℝ)) *
          Real.sqrt (N₀ : ℝ) * (Q : ℝ) ^ (-(3 / 2 : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (M₀ : ℝ) * (Real.sqrt 2 * gamma1OffDiagConst k * C_W * C_α * C_β *
          (((4 * Nat.clog 2 ((2 * Q) ^ 4 * (2 * M₀) ^ 2 * N₀ + 1) + 81 : ℕ) : ℝ)) *
          Real.sqrt (N₀ : ℝ) * (Q : ℝ) ^ (-(3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_right hcardM (by have := gamma1OffDiagConst_pos k; positivity)
    _ = _ := by ring

/-- **Symmetric All-`k ≥ 2` Bilinear Off-Diagonal Bound (`min (M₀ √N₀) (N₀ √M₀) · Q^{-3/2}`):**
By complex-conjugation symmetry (`gamma1FamilySum_conj_one`), holding the smaller side outside CS
automatically yields the exact `min`-exponent matching `track2aALSExp` for BOTH `M₀ ≤ N₀` and `N₀ < M₀`! -/
theorem gamma1_track2a_symmetric_bilinear_bound_all_k {k Q M₀ N₀ : ℕ} (hk : 2 ≤ k) (hQ : 1 ≤ Q)
    (hM₀ : 1 ≤ M₀) (hN₀ : 1 ≤ N₀)
    {S_M S_N : Finset ℕ} (hSM : S_M ⊆ Finset.Ico M₀ (2 * M₀)) (hSN : S_N ⊆ Finset.Ico N₀ (2 * N₀))
    (hdisj : Disjoint S_M S_N) {Qset : Finset ℕ} (hQsub : Qset ⊆ Finset.Ico Q (2 * Q))
    {C_W C_α C_β : ℝ} (hCW : 0 ≤ C_W) (hCα : 0 ≤ C_α) (hCβ : 0 ≤ C_β) (W α β : ℕ → ℂ)
    (hW_bd : ∀ q ∈ Qset, ‖W q‖ ≤ C_W / (Q : ℝ) ^ 2)
    (hα_bd : ∀ n ∈ S_N, ‖α n‖ ≤ C_α / Real.sqrt (N₀ : ℝ))
    (hβ_bd : ∀ m ∈ S_M, ‖β m‖ ≤ C_β / Real.sqrt (M₀ : ℝ))
    (B : Gamma1CuspBasis k Qset) :
    ‖gamma1FamilySum B W 1 (fun q _ χ i =>
        (∑ m ∈ S_M, β m * conj (normHeckeCoeffGamma1 (B.b q χ i).1 m)) *
        (∑ n ∈ S_N, α n * normHeckeCoeffGamma1 (B.b q χ i).1 n))‖ ≤
      Real.sqrt 2 * gamma1OffDiagConst k * C_W * C_α * C_β *
        (((4 * Nat.clog 2 ((2 * Q) ^ 4 * (2 * max M₀ N₀) ^ 3 + 1) + 81 : ℕ) : ℝ)) *
        min ((M₀ : ℝ) * Real.sqrt (N₀ : ℝ)) ((N₀ : ℝ) * Real.sqrt (M₀ : ℝ)) *
        (Q : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hC_pos := gamma1OffDiagConst_pos k
  have hM_le : (2 * M₀) ^ 2 * N₀ ≤ (2 * max M₀ N₀) ^ 3 := by
    have ha : 2 * M₀ ≤ 2 * max M₀ N₀ := Nat.mul_le_mul_left 2 (le_max_left M₀ N₀)
    have hb : N₀ ≤ 2 * max M₀ N₀ := (le_max_right M₀ N₀).trans (by omega)
    calc (2 * M₀) ^ 2 * N₀ ≤ (2 * max M₀ N₀) ^ 2 * (2 * max M₀ N₀) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left ha 2) hb
      _ = (2 * max M₀ N₀) ^ 3 := by ring
  have hN_le : (2 * N₀) ^ 2 * M₀ ≤ (2 * max M₀ N₀) ^ 3 := by
    have ha : 2 * N₀ ≤ 2 * max M₀ N₀ := Nat.mul_le_mul_left 2 (le_max_right M₀ N₀)
    have hb : M₀ ≤ 2 * max M₀ N₀ := (le_max_left M₀ N₀).trans (by omega)
    calc (2 * N₀) ^ 2 * M₀ ≤ (2 * max M₀ N₀) ^ 2 * (2 * max M₀ N₀) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left ha 2) hb
      _ = (2 * max M₀ N₀) ^ 3 := by ring
  have hbd1 : ‖gamma1FamilySum B W 1 (fun q _ χ i =>
        (∑ m ∈ S_M, β m * conj (normHeckeCoeffGamma1 (B.b q χ i).1 m)) *
        (∑ n ∈ S_N, α n * normHeckeCoeffGamma1 (B.b q χ i).1 n))‖ ≤
      Real.sqrt 2 * gamma1OffDiagConst k * C_W * C_α * C_β *
        (((4 * Nat.clog 2 ((2 * Q) ^ 4 * (2 * max M₀ N₀) ^ 3 + 1) + 81 : ℕ) : ℝ)) *
        ((M₀ : ℝ) * Real.sqrt (N₀ : ℝ)) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have h1 := gamma1_track2a_held_outside_cs_bound_all_k hk hQ hM₀ hN₀ hSM hSN hdisj hQsub
      hCW hCα hCβ W α β hW_bd hα_bd hβ_bd B
    have hclog : (((4 * Nat.clog 2 ((2 * Q) ^ 4 * (2 * M₀) ^ 2 * N₀ + 1) + 81 : ℕ) : ℝ)) ≤
        (((4 * Nat.clog 2 ((2 * Q) ^ 4 * (2 * max M₀ N₀) ^ 3 + 1) + 81 : ℕ) : ℝ)) := by
      have hc := Nat.clog_mono_right 2 (Nat.add_le_add_right
        ((mul_assoc ((2 * Q) ^ 4) ((2 * M₀) ^ 2) N₀).le.trans (Nat.mul_le_mul_left _ hM_le)) 1)
      exact_mod_cast (by omega : 4 * Nat.clog 2 ((2 * Q) ^ 4 * (2 * M₀) ^ 2 * N₀ + 1) + 81 ≤
        4 * Nat.clog 2 ((2 * Q) ^ 4 * (2 * max M₀ N₀) ^ 3 + 1) + 81)
    calc _ ≤ _ := h1
      _ ≤ _ := by rw [← mul_assoc _ (M₀ : ℝ)]; gcongr
  have hbd2 : ‖gamma1FamilySum B W 1 (fun q _ χ i =>
        (∑ m ∈ S_M, β m * conj (normHeckeCoeffGamma1 (B.b q χ i).1 m)) *
        (∑ n ∈ S_N, α n * normHeckeCoeffGamma1 (B.b q χ i).1 n))‖ ≤
      Real.sqrt 2 * gamma1OffDiagConst k * C_W * C_α * C_β *
        (((4 * Nat.clog 2 ((2 * Q) ^ 4 * (2 * max M₀ N₀) ^ 3 + 1) + 81 : ℕ) : ℝ)) *
        ((N₀ : ℝ) * Real.sqrt (M₀ : ℝ)) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have hconj : ‖gamma1FamilySum B W 1 (fun q _ χ i =>
          (∑ m ∈ S_M, β m * conj (normHeckeCoeffGamma1 (B.b q χ i).1 m)) *
          (∑ n ∈ S_N, α n * normHeckeCoeffGamma1 (B.b q χ i).1 n))‖ =
        ‖gamma1FamilySum B (fun q => conj (W q)) 1 (fun q _ χ i =>
          (∑ n ∈ S_N, conj (α n) * conj (normHeckeCoeffGamma1 (B.b q χ i).1 n)) *
          (∑ m ∈ S_M, conj (β m) * normHeckeCoeffGamma1 (B.b q χ i).1 m))‖ := by
      rw [← Complex.norm_conj, gamma1FamilySum_conj_one]
      refine congrArg norm ?_
      exact gamma1FamilySum_congr B (fun q => conj (W q)) 1 fun _ _ _ _ _ _ => by
        rw [map_mul, map_sum, map_sum, mul_comm]
        congr 1
        · exact Finset.sum_congr rfl fun _ _ => by rw [map_mul]
        · exact Finset.sum_congr rfl fun _ _ => by rw [map_mul, starRingEnd_self_apply]
    rw [hconj]
    have h2 := gamma1_track2a_held_outside_cs_bound_all_k hk hQ hN₀ hM₀ hSN hSM hdisj.symm hQsub
      hCW hCβ hCα (fun q => conj (W q)) (fun m => conj (β m)) (fun n => conj (α n))
      (fun q hq => by rw [Complex.norm_conj]; exact hW_bd q hq)
      (fun m hm => by rw [Complex.norm_conj]; exact hβ_bd m hm)
      (fun n hn => by rw [Complex.norm_conj]; exact hα_bd n hn) B
    have hclog : (((4 * Nat.clog 2 ((2 * Q) ^ 4 * (2 * N₀) ^ 2 * M₀ + 1) + 81 : ℕ) : ℝ)) ≤
        (((4 * Nat.clog 2 ((2 * Q) ^ 4 * (2 * max M₀ N₀) ^ 3 + 1) + 81 : ℕ) : ℝ)) := by
      have hc := Nat.clog_mono_right 2 (Nat.add_le_add_right
        ((mul_assoc ((2 * Q) ^ 4) ((2 * N₀) ^ 2) M₀).le.trans (Nat.mul_le_mul_left _ hN_le)) 1)
      exact_mod_cast (by omega : 4 * Nat.clog 2 ((2 * Q) ^ 4 * (2 * N₀) ^ 2 * M₀ + 1) + 81 ≤
        4 * Nat.clog 2 ((2 * Q) ^ 4 * (2 * max M₀ N₀) ^ 3 + 1) + 81)
    calc _ ≤ _ := h2
      _ = Real.sqrt 2 * gamma1OffDiagConst k * C_W * C_α * C_β *
            (((4 * Nat.clog 2 ((2 * Q) ^ 4 * (2 * N₀) ^ 2 * M₀ + 1) + 81 : ℕ) : ℝ)) *
            ((N₀ : ℝ) * Real.sqrt (M₀ : ℝ)) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) := by ring
      _ ≤ _ := by gcongr
  rcases le_total ((M₀ : ℝ) * Real.sqrt (N₀ : ℝ)) ((N₀ : ℝ) * Real.sqrt (M₀ : ℝ)) with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

/-! ## 2. True Raw-Mathlib Family-Level `Filter.Tendsto` on `R_n^{ALS}` (ALL `k ≥ 2`, ALL `n ≥ 1`) -/

/-- **TRACK 2A HEADLINE THEOREM (`Filter.Tendsto ... atTop (𝓝 0)`, ALL `k ≥ 2`, ALL `n ≥ 1`):**
Unconditionally (**ZERO Deligne**, ZERO external-hypothesis structs, Track 2B strictly separated!), for EVERY
weight `k ≥ 2`, EVERY `n ≥ 1`, EVERY support vector `σ : Fin n → ℝ` in the `R_n^{ALS}` polytope
`2 ∑ σ_j - σ_{j0} < 3`, EVERY dyadic exponent vector `0 ≤ u j ≤ σ j`, EVERY bipartition
`A ⊔ B = univ`, ANY dyadic level subsets `Qset Q ⊆ [Q, 2Q)`, ANY disjoint dyadic shells
`S_M Q ⊆ [M₀ Q, 2 M₀ Q)` (`M₀ Q ≤ C_M Q^{A.sum u}`), `S_N Q ⊆ [N₀ Q, 2 N₀ Q)` (`N₀ Q ≤ C_N Q^{B.sum u}`),
ANY weights `‖W Q q‖ ≤ C_W / Q²`, `‖α Q n‖ ≤ C_α / √(N₀ Q)`, `‖β Q m‖ ≤ C_β / √(M₀ Q)`, and ANY
orthogonal normalized cusp bases `B Q` of `nebentypusSubmodule q (k : ℤ) χ`:
the off-diagonal bilinear family sum converges to `0` as `Q → ∞`! -/
theorem gamma1_track2a_bilinear_tendsto_all_k {k n : ℕ} (hk : 2 ≤ k)
    (σ u : Fin n → ℝ) (j0 : Fin n) (h_nonneg : ∀ j, 0 ≤ u j) (h_le : ∀ j, u j ≤ σ j)
    (h_als : 2 * Finset.univ.sum σ - σ j0 < 3)
    (A Bpart : Finset (Fin n)) (hdisj_part : Disjoint A Bpart) (hcov : A ∪ Bpart = Finset.univ)
    {C_W C_α C_β C_M C_N : ℝ} (hCW : 0 ≤ C_W) (hCα : 0 ≤ C_α) (hCβ : 0 ≤ C_β)
    (hCM : 1 ≤ C_M) (_hCN : 1 ≤ C_N)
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
    (B : ∀ Q : ℕ, Gamma1CuspBasis k (Qset Q)) :
    Tendsto (fun Q : ℕ =>
      gamma1FamilySum (B Q) (W Q) 1 (fun q _ χ i =>
        (∑ m ∈ S_M Q, β Q m * conj (normHeckeCoeffGamma1 ((B Q).b q χ i).1 m)) *
        (∑ m ∈ S_N Q, α Q m * normHeckeCoeffGamma1 ((B Q).b q χ i).1 m)))
      atTop (nhds 0) := by
  have h2a := gamma1_track2a_als_polytope_and_gap σ u j0 h_nonneg h_le h_als A Bpart hdisj_part hcov (k : ℝ) (by exact_mod_cast hk)
  have hexp_neg : track2aALSExp (A.sum u) (Bpart.sum u) < 0 := h2a.1
  have huA_nn : 0 ≤ A.sum u := Finset.sum_nonneg fun j _ => h_nonneg j
  have huB_nn : 0 ≤ Bpart.sum u := Finset.sum_nonneg fun j _ => h_nonneg j
  have hu_max_le : max (A.sum u) (Bpart.sum u) ≤ 3 := by
    have hsum_u : A.sum u + Bpart.sum u ≤ Finset.univ.sum σ := by
      rw [← Finset.sum_union hdisj_part, hcov]; exact Finset.sum_le_sum fun j _ => h_le j
    have hσ_nn : ∀ j, 0 ≤ σ j := fun j => (h_nonneg j).trans (h_le j)
    have hσj0_le : σ j0 ≤ Finset.univ.sum σ := Finset.single_le_sum (fun j _ => hσ_nn j) (Finset.mem_univ j0)
    have hsum3 : Finset.univ.sum σ < 3 := by linarith
    exact max_le (by linarith) (by linarith)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  set C_max : ℝ := max C_M C_N
  have hCmax1 : 1 ≤ C_max := le_trans hCM (le_max_left _ _)
  set C_log : ℝ := 8 * Real.log (128 * C_max ^ 3 + 1) + 200
  have hClog_pos : 0 < C_log := by
    have h1 : (1 : ℝ) ≤ 128 * C_max ^ 3 + 1 := by nlinarith [pow_nonneg (show 0 ≤ C_max by linarith) 3]
    have := Real.log_nonneg h1; positivity
  set C_tot : ℝ := Real.sqrt 2 * gamma1OffDiagConst k * C_W * C_α * C_β * C_log * (C_max ^ 2)
  have hdom : Tendsto (fun Q : ℕ =>
      C_tot * ((Real.log (Q : ℝ) + 1) ^ 1 * (Q : ℝ) ^ (track2aALSExp (A.sum u) (Bpart.sum u)))) atTop (nhds 0) := by
    simpa using (tendsto_log_pow_mul_rpow_neg_zero hexp_neg 1).const_mul C_tot
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hdom
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ)] with Q hQ4
  have hQ1 : 1 ≤ Q := by omega
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ_ge1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
  have hlog_nn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg hQ_ge1
  have hbd := gamma1_track2a_symmetric_bilinear_bound_all_k hk hQ1 (hM₀_pos Q hQ1) (hN₀_pos Q hQ1)
    (hSM Q hQ1) (hSN Q hQ1) (hdisj_S Q hQ1) (hQsub Q hQ1) hCW hCα hCβ (W Q) (α Q) (β Q)
    (hW_bd Q hQ1) (hα_bd Q hQ1) (hβ_bd Q hQ1) (B Q)
  have hmax_le : ((max (M₀ Q) (N₀ Q) : ℕ) : ℝ) ≤ C_max * (Q : ℝ) ^ (3 : ℕ) := by
    rw [Nat.cast_max]
    refine max_le ?_ ?_
    · calc (M₀ Q : ℝ) ≤ C_M * (Q : ℝ) ^ (A.sum u) := hM₀_le Q hQ1
        _ ≤ C_max * (Q : ℝ) ^ (3 : ℕ) := by
            rw [← Real.rpow_natCast]
            exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hQ_ge1
              (le_trans (le_max_left _ _) hu_max_le)) (by positivity) (by positivity)
    · calc (N₀ Q : ℝ) ≤ C_N * (Q : ℝ) ^ (Bpart.sum u) := hN₀_le Q hQ1
        _ ≤ C_max * (Q : ℝ) ^ (3 : ℕ) := by
            rw [← Real.rpow_natCast]
            exact mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow_of_exponent_le hQ_ge1
              (le_trans (le_max_right _ _) hu_max_le)) (by positivity) (by positivity)
  have hclog_le : (((4 * Nat.clog 2 ((2 * Q) ^ 4 * (2 * max (M₀ Q) (N₀ Q)) ^ 3 + 1) + 81 : ℕ) : ℝ)) ≤
      C_log * (Real.log (Q : ℝ) + 1) := by
    set X : ℕ := (2 * Q) ^ 4 * (2 * max (M₀ Q) (N₀ Q)) ^ 3 + 1
    have hX_le : (X : ℝ) ≤ (128 * C_max ^ 3 + 1) * (Q : ℝ) ^ (13 : ℕ) := by
      have h1 : (1 : ℝ) ≤ (Q : ℝ) ^ (13 : ℕ) := one_le_pow₀ hQ_ge1
      have hmul : ((2 * Q) ^ 4 : ℝ) * ((2 * (max (M₀ Q) (N₀ Q) : ℕ) : ℝ) ^ 3) ≤
          128 * C_max ^ 3 * (Q : ℝ) ^ (13 : ℕ) := by
        calc (2 * (Q : ℝ)) ^ 4 * (2 * ((max (M₀ Q) (N₀ Q) : ℕ) : ℝ)) ^ 3
            ≤ (2 * (Q : ℝ)) ^ 4 * (2 * (C_max * (Q : ℝ) ^ (3 : ℕ))) ^ 3 := by gcongr
          _ = 128 * C_max ^ 3 * (Q : ℝ) ^ (13 : ℕ) := by ring
      dsimp only [X]; push_cast; rw [Nat.cast_max] at hmul; nlinarith
    have hclog_bd : (Nat.clog 2 X : ℝ) ≤ 2 * (Real.log (128 * C_max ^ 3 + 1) + 13 * Real.log (Q : ℝ)) + 1 := by
      have hX_gt1 : 1 < X := by
        have h1 : 1 ≤ (2 * Q) ^ 4 := Nat.one_le_pow 4 _ (by omega)
        have h2 : 1 ≤ (2 * max (M₀ Q) (N₀ Q)) ^ 3 := Nat.one_le_pow 3 _ (by have := hM₀_pos Q hQ1; omega)
        have h3 : 1 ≤ (2 * Q) ^ 4 * (2 * max (M₀ Q) (N₀ Q)) ^ 3 := Nat.mul_pos h1 h2
        dsimp only [X]; omega
      have hlt : 2 ^ (Nat.clog 2 X - 1) < X := Nat.pow_pred_clog_lt_self 2 hX_gt1
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h1 : ((Nat.clog 2 X - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (128 * C_max ^ 3 + 1) + 13 * Real.log (Q : ℝ) := by
        calc ((Nat.clog 2 X - 1 : ℕ) : ℝ) * Real.log 2
            = Real.log (((2 ^ (Nat.clog 2 X - 1) : ℕ) : ℝ)) := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
          _ ≤ Real.log ((128 * C_max ^ 3 + 1) * (Q : ℝ) ^ (13 : ℕ)) :=
              Real.log_le_log (by positivity) (le_trans (by exact_mod_cast hlt.le) hX_le)
          _ = Real.log (128 * C_max ^ 3 + 1) + 13 * Real.log (Q : ℝ) := by
              rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; rfl
      have hc : (Nat.clog 2 X : ℝ) ≤ ((Nat.clog 2 X - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : Nat.clog 2 X ≤ (Nat.clog 2 X - 1) + 1)
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.clog 2 X - 1)]
    have hlogC_nn : 0 ≤ Real.log (128 * C_max ^ 3 + 1) :=
      Real.log_nonneg (by nlinarith [pow_nonneg (show 0 ≤ C_max by linarith) 3])
    push_cast; dsimp only [C_log]; nlinarith
  have hmin_le : min ((M₀ Q : ℝ) * Real.sqrt (N₀ Q : ℝ)) ((N₀ Q : ℝ) * Real.sqrt (M₀ Q : ℝ)) *
      (Q : ℝ) ^ (-(3 / 2 : ℝ)) ≤ C_max ^ 2 * (Q : ℝ) ^ (track2aALSExp (A.sum u) (Bpart.sum u)) := by
    have hsq_M : Real.sqrt (M₀ Q : ℝ) ≤ C_max * (Q : ℝ) ^ (A.sum u / 2) := by
      have h1 : Real.sqrt (M₀ Q : ℝ) ≤ Real.sqrt (C_max * (Q : ℝ) ^ (A.sum u)) :=
        Real.sqrt_le_sqrt ((hM₀_le Q hQ1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
      rw [Real.sqrt_mul (by positivity)] at h1
      have hrp : Real.sqrt ((Q : ℝ) ^ (A.sum u)) = (Q : ℝ) ^ (A.sum u / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hQ_pos.le, show A.sum u * (1 / 2 : ℝ) = A.sum u / 2 by ring]
      rw [hrp] at h1
      have hCsq : Real.sqrt C_max ≤ C_max := by
        rw [Real.sqrt_le_left (by positivity)]; nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_right hCsq (by positivity))
    have hsq_N : Real.sqrt (N₀ Q : ℝ) ≤ C_max * (Q : ℝ) ^ (Bpart.sum u / 2) := by
      have h1 : Real.sqrt (N₀ Q : ℝ) ≤ Real.sqrt (C_max * (Q : ℝ) ^ (Bpart.sum u)) :=
        Real.sqrt_le_sqrt ((hN₀_le Q hQ1).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
      rw [Real.sqrt_mul (by positivity)] at h1
      have hrp : Real.sqrt ((Q : ℝ) ^ (Bpart.sum u)) = (Q : ℝ) ^ (Bpart.sum u / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hQ_pos.le, show Bpart.sum u * (1 / 2 : ℝ) = Bpart.sum u / 2 by ring]
      rw [hrp] at h1
      have hCsq : Real.sqrt C_max ≤ C_max := by
        rw [Real.sqrt_le_left (by positivity)]; nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_right hCsq (by positivity))
    have hMN : (M₀ Q : ℝ) * Real.sqrt (N₀ Q : ℝ) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        C_max ^ 2 * (Q : ℝ) ^ (A.sum u + Bpart.sum u / 2 - 3 / 2) := by
      have h1 : (M₀ Q : ℝ) ≤ C_max * (Q : ℝ) ^ (A.sum u) :=
        (hM₀_le Q hQ1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      calc (M₀ Q : ℝ) * Real.sqrt (N₀ Q : ℝ) * (Q : ℝ) ^ (-(3 / 2 : ℝ))
          ≤ (C_max * (Q : ℝ) ^ (A.sum u)) * (C_max * (Q : ℝ) ^ (Bpart.sum u / 2)) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) := by gcongr
        _ = C_max ^ 2 * (((Q : ℝ) ^ (A.sum u) * (Q : ℝ) ^ (Bpart.sum u / 2)) * (Q : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
        _ = C_max ^ 2 * (Q : ℝ) ^ (A.sum u + Bpart.sum u / 2 - 3 / 2) := by
            rw [← Real.rpow_add hQ_pos, ← Real.rpow_add hQ_pos, ← sub_eq_add_neg]
    have hNM : (N₀ Q : ℝ) * Real.sqrt (M₀ Q : ℝ) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        C_max ^ 2 * (Q : ℝ) ^ (Bpart.sum u + A.sum u / 2 - 3 / 2) := by
      have h1 : (N₀ Q : ℝ) ≤ C_max * (Q : ℝ) ^ (Bpart.sum u) :=
        (hN₀_le Q hQ1).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      calc (N₀ Q : ℝ) * Real.sqrt (M₀ Q : ℝ) * (Q : ℝ) ^ (-(3 / 2 : ℝ))
          ≤ (C_max * (Q : ℝ) ^ (Bpart.sum u)) * (C_max * (Q : ℝ) ^ (A.sum u / 2)) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) := by gcongr
        _ = C_max ^ 2 * (((Q : ℝ) ^ (Bpart.sum u) * (Q : ℝ) ^ (A.sum u / 2)) * (Q : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
        _ = C_max ^ 2 * (Q : ℝ) ^ (Bpart.sum u + A.sum u / 2 - 3 / 2) := by
            rw [← Real.rpow_add hQ_pos, ← Real.rpow_add hQ_pos, ← sub_eq_add_neg]
    unfold track2aALSExp
    rcases le_total (A.sum u) (Bpart.sum u) with hle | hle
    · rw [max_eq_right hle, min_eq_left hle, show 1 / 2 * Bpart.sum u + A.sum u - 3 / 2 = A.sum u + Bpart.sum u / 2 - 3 / 2 by ring]
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans hMN
    · rw [max_eq_left hle, min_eq_right hle, show 1 / 2 * A.sum u + Bpart.sum u - 3 / 2 = Bpart.sum u + A.sum u / 2 - 3 / 2 by ring]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans hNM
  have hC_pos := gamma1OffDiagConst_pos k
  calc _ ≤ Real.sqrt 2 * gamma1OffDiagConst k * C_W * C_α * C_β *
          (((4 * Nat.clog 2 ((2 * Q) ^ 4 * (2 * max (M₀ Q) (N₀ Q)) ^ 3 + 1) + 81 : ℕ) : ℝ)) *
          (min ((M₀ Q : ℝ) * Real.sqrt (N₀ Q : ℝ)) ((N₀ Q : ℝ) * Real.sqrt (M₀ Q : ℝ)) *
            (Q : ℝ) ^ (-(3 / 2 : ℝ))) := by linarith [hbd]
    _ ≤ Real.sqrt 2 * gamma1OffDiagConst k * C_W * C_α * C_β * (C_log * (Real.log (Q : ℝ) + 1)) *
          (C_max ^ 2 * (Q : ℝ) ^ (track2aALSExp (A.sum u) (Bpart.sum u))) := by gcongr
    _ = C_tot * ((Real.log (Q : ℝ) + 1) ^ 1 * (Q : ℝ) ^ (track2aALSExp (A.sum u) (Bpart.sum u))) := by
        dsimp only [C_tot]; ring

/-! ## 3. Strict Complementarity of `R_n^union = R_n^{(8/3)} ∪ R_n^{ALS}` & Exact Gap Witness -/

/-- **Track 2A Polytope Complementarity & Exact Gap Witness (`(21/10, 4/5)`):**
Certifies rational boundary witnesses for `R_n^{ALS}` (`(5/2, 1/5)`, `(1/2, 1/2, 1/2)`, `(17/10, 9/10)`)
and the exact bilinear corner witness `(21/10, 4/5)` with `track2aALSExp (21/10) (4/5) = 7/20 > 0`. -/
theorem gamma1_track2a_polytope_complementarity_and_gap :
    (let σ2 : Fin 2 → ℝ := ![5 / 2, 1 / 5];
      (8 / 3 : ℝ) < Finset.univ.sum σ2 ∧ 2 * Finset.univ.sum σ2 - σ2 0 < 3) ∧
    (let σ3 : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1 / 2];
      (Finset.univ.erase (0 : Fin 3)).sum σ3 = 1 ∧ 2 * Finset.univ.sum σ3 - σ3 0 < 3) ∧
    (let σ83 : Fin 2 → ℝ := ![17 / 10, 9 / 10];
      Finset.univ.sum σ83 < 8 / 3 ∧
      (Finset.univ.erase (0 : Fin 2)).sum σ83 < 1 ∧
      3 < 2 * Finset.univ.sum σ83 - σ83 0) ∧
    (let σgap : Fin 2 → ℝ := ![21 / 10, 4 / 5];
      Finset.univ.sum σgap < 3 ∧
      (Finset.univ.erase (0 : Fin 2)).sum σgap < 1 ∧
      3 < 2 * Finset.univ.sum σgap - σgap 0 ∧
      track2aALSExp (21 / 10) (4 / 5) = 7 / 20) := by
  refine ⟨gamma1_rn_union_strict_extension.2.1, gamma1_rn_union_strict_extension.2.2, ?_, ?_⟩
  · dsimp only; refine ⟨?_, ?_, ?_⟩
    · norm_num [Fin.sum_univ_two]
    · norm_num [Fin.sum_univ_two, Finset.sum_erase_eq_sub]
    · norm_num [Fin.sum_univ_two]
  · dsimp only; refine ⟨?_, ?_, ?_, ?_⟩
    · norm_num [Fin.sum_univ_two]
    · norm_num [Fin.sum_univ_two, Finset.sum_erase_eq_sub]
    · norm_num [Fin.sum_univ_two]
    · unfold track2aALSExp; norm_num

/-! ## 4. Concrete Non-Vacuity Witness (`k = 2`, `Qset = {5}`, `(5/2, 1/5)` & `(21/10, 4/5)`) -/

/-- Non-vacuity witness: `gamma1_track2a_symmetric_bilinear_bound_all_k` at `k = 2`, `Qset = {5}`
(with genuinely nonempty `primParityChars 5 2`), plus strict complementarity & `(21/10, 4/5)` gap. -/
example (B5 : Gamma1CuspBasis 2 {5}) :
    (primParityChars 5 2).Nonempty ∧
    track2aALSExp (5 / 2) (1 / 5) < 0 ∧
    track2aALSExp (21 / 10) (4 / 5) = 7 / 20 ∧
    ‖gamma1FamilySum B5 (fun _ => (1 : ℂ)) 1 (fun q _ χ i =>
        (∑ m ∈ ({2, 3} : Finset ℕ), (1 : ℂ) * conj (normHeckeCoeffGamma1 (B5.b q χ i).1 m)) *
        (∑ n ∈ ({4, 5} : Finset ℕ), (1 : ℂ) * normHeckeCoeffGamma1 (B5.b q χ i).1 n))‖ ≤
      Real.sqrt 2 * gamma1OffDiagConst 2 * 25 * 4 * 2 *
        (((4 * Nat.clog 2 ((2 * 5) ^ 4 * (2 * max 2 4) ^ 3 + 1) + 81 : ℕ) : ℝ)) *
        min ((2 : ℝ) * Real.sqrt (4 : ℝ)) ((4 : ℝ) * Real.sqrt (2 : ℝ)) *
        (5 : ℝ) ^ (-(3 / 2 : ℝ)) :=
  ⟨primParityChars_prime_nonempty (by decide) (by omega) 2,
   by norm_num [track2aALSExp],
   gamma1_track2a_polytope_complementarity_and_gap.2.2.2.2.2.2,
   gamma1_track2a_symmetric_bilinear_bound_all_k (k := 2) (Q := 5) (M₀ := 2) (N₀ := 4)
     le_rfl (by omega) (by omega) (by omega)
     (S_M := {2, 3}) (S_N := {4, 5}) (by decide) (by decide) (by decide)
     (Qset := {5}) (by decide) (C_W := 25) (C_α := 4) (C_β := 2)
     (by norm_num) (by norm_num) (by norm_num) (fun _ => 1) (fun _ => 1) (fun _ => 1)
     (fun _ _ => by simp; norm_num)
     (fun _ _ => by simp only [norm_one]; rw [le_div_iff₀ (by positivity)]; norm_num)
     (fun _ _ => by
       simp only [norm_one, Nat.cast_ofNat]; rw [le_div_iff₀ (by positivity)]
       have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
       linarith) B5⟩

end

end Gamma1Density
