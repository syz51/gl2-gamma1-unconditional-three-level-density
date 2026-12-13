/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Gamma1Density.PrimParityBounds
import Foundations.LibGL2.Weight2Petersson.Main

/-!
# `Gamma1Density` — Diagonal `(m = n = 1)` Petersson Mass Asymptotic & `M_fam` Bounds (ALL `k ≥ 2`)

100% pure-Mathlib (`Bucket B = 0`, zero Deligne, zero external-hypothesis hypotheses) family-mass bounds for
**ALL `k ≥ 2`** :
- `petersson_diag_one_nebentypus`: exact diagonal `m = n = 1` harmonic trace on `nebentypusSubmodule`.
- `gamma1_diag_mass_error_bound`: uniform `O_k(C_W (log Q + 1) Q^{-3/2})` error bound for ALL `k ≥ 2` and ANY `m_chi`.
- `gamma1FamilyAbsMass_le_unconditional`: uniform `O_k(C_W)` upper bound on `gamma1FamilyAbsMass B W`.
- `gamma1FamilySum_one_lower_eventually`: positive `Θ(1)` lower bound on `(gamma1FamilySum B W 1 (fun _ _ _ _ => 1)).re`.
-/

set_option autoImplicit false

namespace Gamma1Density

open Complex Real Finset Filter Topology CongruenceSubgroup
open FormalMath.ModularForms Foundations.LibGL2
open Foundations.LibGL2Gamma1
open Foundations.LibGL2.Weight2Petersson
open scoped Real BigOperators Classical ComplexConjugate InnerProductSpace

/-! ## 2. Diagonal `(m = n = 1)` Petersson Trace & `M_fam` Bounds (ALL `k ≥ 2`) -/

/-- Exact diagonal `(m = n = 1)` Petersson trace formula on `nebentypusSubmodule q (k : ℤ) χ`
for **ALL** weights `k ≥ 2` (`k = 2` via `Weight2Petersson`, `k ≥ 3` via `ReducedFractionPetersson`). -/
theorem petersson_diag_one_nebentypus (q : ℕ) [NeZero q] {k : ℕ} (hk : 2 ≤ k)
    {χ : DirichletCharacter ℂ q} (hχ : χ (-1) = (-1 : ℂ) ^ k)
    {ι : Type*} [Fintype ι] (b : ι → nebentypusSubmodule q (k : ℤ) χ)
    (hne : ∀ i, b i ≠ 0) (h1 : ∀ i, RamanujanPeterssonNebentypus.coeff (b i).1 1 = 1)
    (horth : Pairwise fun i j => ⟪b i, b j⟫_ℂ = 0) (hspan : Submodule.span ℂ (Set.range b) = ⊤) :
    ∑ i : ι, (harmonicWeightNebentypus q k χ (b i) : ℂ) =
      1 + 2 * π * Complex.I ^ (-(k : ℤ)) *
        ∑' c : PosMult q,
          (kloostermanSumChi q χ 1 1 c.1 / (c.1 : ℂ)) *
            Complex.besselJ ((k - 1 : ℕ) : ℂ) ((4 * π / (c.1 : ℝ) : ℝ) : ℂ) := by
  by_cases hk2 : k = 2
  · subst hk2
    have hχ1 : χ (-1) = 1 := by simpa using hχ
    have htr := petersson_trace_weight2_nebentypus_orthogonal q hχ1 (m := 1) (n := 1) le_rfl le_rfl b hne horth hspan
    simp only [↓reduceIte, mul_one, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one] at htr
    simp only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_one]
    rw [← htr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [harmonicWeightNebentypus, h1 i, map_one, one_mul, Nat.reduceSub, pow_one]
    push_cast; ring
  · have hk3 : 3 ≤ k := by omega
    have htr := petersson_trace_nebentypus_orthogonal q hk3 hχ (m := 1) (n := 1) le_rfl le_rfl b hne horth hspan
    simp only [↓reduceIte, mul_one, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one] at htr
    rw [← htr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [harmonicWeightNebentypus, h1 i, map_one, one_mul]
    push_cast; ring

/-- Explicit unconditional `m = n = 1` mass-error constant for ALL `k ≥ 2`. -/
noncomputable def gamma1MassErrConst (k : ℕ) : ℝ :=
  if k = 2 then gamma1OffDiagConst 2 else 8 * π * Real.exp (2 * π)

lemma gamma1MassErrConst_pos (k : ℕ) : 0 < gamma1MassErrConst k := by
  unfold gamma1MassErrConst; split_ifs
  · exact gamma1OffDiagConst_pos 2
  · positivity

private lemma gamma1_diag_mass_tail_const_le_C2 {Qmax : ℕ} :
    let N₀ : ℕ := Qmax ^ 4 + 1
    let K₀ : ℕ := 4 * Nat.clog 2 N₀ + 80
    (32 * π ^ 2 * 729 * Real.sqrt 2) * ((Qmax : ℝ) ^ 4 * (((2 ^ K₀ : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)))) ≤
      gamma1OffDiagConst 2 := by
  dsimp only
  let N₀ : ℕ := Qmax ^ 4 + 1
  let K₀ : ℕ := 4 * Nat.clog 2 N₀ + 80
  have h1 : (2 ^ 20 * N₀ : ℕ) ^ 4 ≤ 2 ^ K₀ := by
    have ha : (2 ^ 20 * N₀ : ℕ) ^ 4 ≤ (2 ^ 20 * 2 ^ (Nat.clog 2 N₀)) ^ 4 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.le_pow_clog (by norm_num) N₀)) 4
    have hb : (2 ^ 20 * 2 ^ (Nat.clog 2 N₀)) ^ 4 = 2 ^ K₀ := by
      dsimp only [K₀]; rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
    exact ha.trans_eq hb
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr (by dsimp only [N₀]; omega)
  have hrp : (((2 ^ K₀ : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) ≤ ((2 ^ 20 * N₀ : ℕ) : ℝ)⁻¹ := by
    have ha : (((2 ^ K₀ : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) ≤ ((((2 ^ 20 * N₀ : ℕ) ^ 4 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast h1) (by norm_num)
    have hb : ((((2 ^ 20 * N₀ : ℕ) ^ 4 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) = ((2 ^ 20 * N₀ : ℕ) : ℝ)⁻¹ := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((4 : ℕ) : ℝ) * -(1 / 4 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    exact ha.trans_eq hb
  have hratio : (Qmax : ℝ) ^ 4 * (((2 ^ K₀ : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) ≤ ((2 : ℝ) ^ 20)⁻¹ := by
    calc _ ≤ (N₀ : ℝ) * ((2 ^ 20 * N₀ : ℕ) : ℝ)⁻¹ :=
          mul_le_mul (by exact_mod_cast (by dsimp only [N₀]; omega : Qmax ^ 4 ≤ N₀)) hrp (by positivity) hN₀_pos.le
      _ = (N₀ : ℝ) * ((N₀ : ℝ)⁻¹ * ((2 : ℝ) ^ 20)⁻¹) := by
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_inv, mul_comm ((2 : ℝ) ^ 20)⁻¹]
      _ = ((2 : ℝ) ^ 20)⁻¹ := by rw [← mul_assoc, mul_inv_cancel₀ hN₀_pos.ne', one_mul]
  have h32 : (32 * π ^ 2 * 729 * Real.sqrt 2) * ((2 : ℝ) ^ 20)⁻¹ ≤ 1 := by
    have hpi2 : π ^ 2 ≤ 16 := by
      have h := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le 2
      norm_num at h; exact h
    have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hprod : 32 * π ^ 2 * 729 * Real.sqrt 2 ≤ 32 * 16 * 729 * 2 :=
      mul_le_mul (by linarith) hsq2 (Real.sqrt_nonneg 2) (by norm_num)
    exact (mul_le_mul_of_nonneg_right hprod (by positivity)).trans (by norm_num)
  have h1_le_C2 : (1 : ℝ) ≤ gamma1OffDiagConst 2 := by
    unfold gamma1OffDiagConst besselRegion2Const
    have h1' : 0 < besselMellinL1Const 2 := besselMellinL1Const_pos 2
    have h2' : (1 : ℝ) ≤ Real.sqrt 117 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have h3' : (1 : ℝ) ≤ Real.exp (8 * π ^ 2) := Real.one_le_exp (by positivity)
    have h4' : (2 : ℝ) ≤ π := Real.two_le_pi
    have h5' : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    simp only [Nat.reduceSub, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    have h2pi : (4 : ℝ) ≤ 2 * π * Real.sqrt 2 := by
      have h1 : (4 : ℝ) ≤ 2 * π := by linarith
      exact le_trans h1 (le_mul_of_one_le_right (by positivity) h5')
    have hB : (1 : ℝ) ≤ Real.sqrt 117 * (2 * π * Real.sqrt 2) * Real.exp (8 * π ^ 2) := by
      have hm1 : (4 : ℝ) ≤ Real.sqrt 117 * (2 * π * Real.sqrt 2) := by
        calc (4 : ℝ) = 1 * 4 := (one_mul 4).symm
          _ ≤ Real.sqrt 117 * (2 * π * Real.sqrt 2) := mul_le_mul h2' h2pi (by norm_num) (by positivity)
      exact le_trans (by linarith) (le_mul_of_one_le_right (by linarith) h3')
    have hposA : 0 ≤ besselMellinL1Const 2 * Real.sqrt 234 := by positivity
    have h2sqrt2 : (1 : ℝ) ≤ 2 * Real.sqrt 2 := by linarith
    have h2pi_ge : (1 : ℝ) ≤ 2 * π := by linarith
    have htermB : (1 : ℝ) ≤ 2 * Real.sqrt 2 * (Real.sqrt 117 * (2 * π * Real.sqrt 2) * Real.exp (8 * π ^ 2)) :=
      le_trans (by norm_num) (mul_le_mul h2sqrt2 hB (by norm_num) (by positivity))
    calc (1 : ℝ) ≤ 1 * (besselMellinL1Const 2 * Real.sqrt 234 +
            2 * Real.sqrt 2 * (Real.sqrt 117 * (2 * π * Real.sqrt 2) * Real.exp (8 * π ^ 2))) := by linarith
      _ ≤ (2 * π) * (besselMellinL1Const 2 * Real.sqrt 234 +
            2 * Real.sqrt 2 * (Real.sqrt 117 * (2 * π * Real.sqrt 2) * Real.exp (8 * π ^ 2))) :=
          mul_le_mul_of_nonneg_right h2pi_ge (by linarith)
  exact ((mul_le_mul_of_nonneg_left hratio (by positivity)).trans h32).trans h1_le_C2

private lemma gamma1_diag_mass_error_k2 {Q : ℕ} (hQ : 1 ≤ Q)
    {Qset : Finset ℕ} (hQsub : Qset ⊆ Finset.Ico Q (2 * Q))
    {C_W : ℝ} (hCW : 0 ≤ C_W) (m_chi : ℕ) (W : ℕ → ℂ)
    (hW_bd : ∀ q ∈ Qset, ‖W q‖ ≤ C_W / (Q : ℝ) ^ 2) :
    ‖2 * π * Complex.I ^ (-(2 : ℤ)) *
      ∑ q ∈ Qset, W q * ∑ χ ∈ primParityChars q 2, χ (m_chi : ZMod q) *
        ∑' c : PosMult q, (kloostermanSumChi q χ 1 1 c.1 / (c.1 : ℂ)) *
          Complex.besselJ ((1 : ℕ) : ℂ) ((4 * π / (c.1 : ℝ) : ℝ) : ℂ)‖ ≤
      gamma1OffDiagConst 2 * C_W * (((4 * Nat.clog 2 ((2 * Q) ^ 4 + 1) + 81 : ℕ) : ℝ)) *
        (Q : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hQset : ∀ q ∈ Qset, 1 ≤ q := fun q hq => by have := (Finset.mem_Ico.mp (hQsub hq)).1; omega
  let Jker : ℕ → ℕ → ℂ := fun q' p =>
    Complex.besselJ ((1 : ℕ) : ℂ) ((4 * π * Real.sqrt ((1 * p : ℕ) : ℝ) / (q' : ℝ) : ℝ) : ℂ)
  let T2 : ℕ → ℂ := fun K =>
    2 * π * Complex.I ^ (-(2 : ℤ)) *
      ∑ q ∈ Qset, W q * ∑ χ ∈ primParityChars q 2, χ (m_chi : ZMod q) *
        ∑ q' ∈ (Finset.Ico 1 (2 ^ K)).filter (fun q' => q ∣ q'),
          ∑ p ∈ ({1} : Finset ℕ), (1 : ℂ) * (kloostermanSumChi q χ (1 : ℤ) (p : ℤ) q' / (q' : ℂ)) * Jker q' p
  have hT2_tend : Tendsto T2 atTop (nhds (2 * π * Complex.I ^ (-(2 : ℤ)) *
      ∑ q ∈ Qset, W q * ∑ χ ∈ primParityChars q 2, χ (m_chi : ZMod q) *
        ∑' c : PosMult q, (kloostermanSumChi q χ 1 1 c.1 / (c.1 : ℂ)) *
          Complex.besselJ ((1 : ℕ) : ℂ) ((4 * π / (c.1 : ℝ) : ℝ) : ℂ))) := by
    refine tendsto_const_nhds.mul (tendsto_sum_finset_gamma1 Qset _ _ fun q hq => tendsto_const_nhds.mul ?_)
    let _ : NeZero q := ⟨by have := hQset q hq; omega⟩
    refine tendsto_sum_finset_gamma1 (primParityChars q 2) _ _ fun χ _ => tendsto_const_nhds.mul ?_
    have hsumm := summable_kloostermanChi_besselJ1 (q := q) χ (m := 1) le_rfl 1
    have hcut := tendsto_posMult_dyadic_cutoff (q := q)
      (f := fun c : ℕ => (kloostermanSumChi q χ (1 : ℤ) (1 : ℤ) c / (c : ℂ)) *
        Complex.besselJ ((1 : ℕ) : ℂ) ((4 * π * Real.sqrt ((1 * 1 : ℕ) : ℝ) / (c : ℝ) : ℝ) : ℂ)) hsumm
    simpa only [Nat.cast_one, mul_one, Real.sqrt_one] using
      hcut.congr' (Filter.Eventually.of_forall fun K => Finset.sum_congr rfl fun q' _ => by simp [Jker])
  let cW : (q' : ℕ) → [NeZero q'] → (ZMod q')ˣ → ℂ := fun _ _ y => reducedFractionCoeff Qset 2 1 m_chi W y
  have hmass_bd : ∀ Q' : ℕ, 1 ≤ Q' → dyadicCoeffMass Q' cW ≤ 2 * ∑ q ∈ Qset, ‖W q‖ ^ 2 := fun Q' hQ' =>
    (le_of_eq (Finset.sum_congr rfl fun _ _ => rfl)).trans (gamma1_dyadic_shell_l2_bound hQ' hQset 2 1 m_chi W)
  have hT2_cut : ∀ K : ℕ, ‖T2 K‖ ≤
      gamma1OffDiagConst 2 * (K : ℝ) * Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2) := fun K => by
    have hreg := gamma1_petersson_reduced_fraction_regroup_finset Qset (Finset.Ico 1 (2 ^ K)) ({1} : Finset ℕ)
      (fun q' hq' => by have := (Finset.mem_Ico.mp hq').1; omega) 2 1 m_chi W (fun _ => 1) Jker
    simp only [Nat.cast_one] at hreg
    dsimp only [T2]
    rw [hreg, sum_Ico_one_pow_two_eq_dyadic K, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, norm_zpow, Complex.norm_I, one_zpow, mul_one]
    have hshell : ∀ d ∈ Finset.range K, ‖dyadicBilinearSum (2 ^ d) ({1} : Finset ℕ) cW (fun _ => 1) Jker‖ ≤
        (besselMellinL1Const 2 * Real.sqrt 234 + 2 * Real.sqrt 2 * besselRegion2Const 2) *
          Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2) := fun d _ => by
      have h1d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      have hm := Real.sqrt_le_sqrt (hmass_bd (2 ^ d) h1d); rw [Real.sqrt_mul (by norm_num)] at hm
      have hS1 : ({1} : Finset ℕ) ⊆ Finset.Ico 1 (2 * 1) := by decide
      have hb := bessel_region2_series_als_bound (k := 2) (m := 1) (P := 1) (Q' := 2 ^ d)
        le_rfl le_rfl le_rfl h1d (by nlinarith) hS1 cW (fun _ => 1)
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.cast_one, Real.sqrt_one, Finset.sum_singleton,
        norm_one, one_pow] at hb
      have hnnA : 0 ≤ besselMellinL1Const 2 * Real.sqrt 234 * Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2) := by
        have := besselMellinL1Const_pos 2; positivity
      have hnnB : 0 ≤ Real.sqrt 2 * besselRegion2Const 2 * Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2) := by
        have := besselRegion2Const_pos 2; positivity
      calc _ ≤ besselRegion2Const 2 * (Real.sqrt 2 * Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2)) :=
            hb.trans (mul_le_mul_of_nonneg_left hm (besselRegion2Const_pos 2).le)
        _ ≤ _ := by linarith
    have hsum_le : ‖∑ d ∈ Finset.range K, dyadicBilinearSum (2 ^ d) ({1} : Finset ℕ) cW (fun _ => 1) Jker‖ ≤
        (K : ℝ) * ((besselMellinL1Const 2 * Real.sqrt 234 + 2 * Real.sqrt 2 * besselRegion2Const 2) *
          Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2)) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum hshell).trans_eq (by simp))
    calc 2 * π * _ ≤ 2 * π * _ := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = _ := by unfold gamma1OffDiagConst; ring
  let Qmax : ℕ := Qset.sup id
  let N₀ : ℕ := Qmax ^ 4 + 1
  let K₀ : ℕ := 4 * Nat.clog 2 N₀ + 80
  have hK₀_ge1 : 1 ≤ K₀ := by omega
  have htail_const := gamma1_diag_mass_tail_const_le_C2 (Qmax := Qmax)
  have hT_ev : ∀ᶠ K : ℕ in atTop,
      ‖T2 K‖ ≤ gamma1OffDiagConst 2 * ((K₀ + 1 : ℕ) : ℝ) * Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2) := by
    filter_upwards [Filter.eventually_ge_atTop K₀] with K hK
    have h1 := hT2_cut K₀
    have h2 := gamma1_weight2_region3_tail_bound (m_pet := 1) (P := 1) le_rfl le_rfl
      (S := {1}) (by decide) hQset m_chi W (fun _ => 1) hK₀_ge1 hK
    dsimp only at h2
    have h2' : ‖T2 K - T2 K₀‖ ≤ gamma1OffDiagConst 2 * Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2) := by
      have h2_eq : ‖T2 K - T2 K₀‖ ≤
          (32 * π ^ 2 * 729 * Real.sqrt 2) *
            (((Qmax : ℝ) ^ 4 * (1 : ℝ) ^ 2 * (1 : ℝ)) * (((2 ^ K₀ : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)))) *
            Real.sqrt ((1 * 1 : ℕ) : ℝ) * Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2) *
            Real.sqrt (∑ _p ∈ ({1} : Finset ℕ), ‖(1 : ℂ)‖ ^ 2) := by
        simpa only [T2, Jker, Qmax, Nat.cast_one] using h2
      calc ‖T2 K - T2 K₀‖ ≤ _ := h2_eq
        _ = ((32 * π ^ 2 * 729 * Real.sqrt 2) * ((Qmax : ℝ) ^ 4 * (((2 ^ K₀ : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))))) *
              Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2) := by
            simp only [mul_one, Nat.cast_one, one_pow, Real.sqrt_one, Finset.sum_singleton, norm_one]
        _ ≤ gamma1OffDiagConst 2 * Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2) :=
              mul_le_mul_of_nonneg_right htail_const (Real.sqrt_nonneg _)
    have htri : ‖T2 K‖ ≤ ‖T2 K₀‖ + ‖T2 K - T2 K₀‖ := by simpa using norm_add_le (T2 K₀) (T2 K - T2 K₀)
    calc ‖T2 K‖ ≤ ‖T2 K₀‖ + ‖T2 K - T2 K₀‖ := htri
      _ ≤ _ := add_le_add h1 h2'
      _ = _ := by push_cast; ring
  have hlim := le_of_tendsto hT2_tend.norm hT_ev
  have hW_l2 := sqrt_sum_weight_le hQ hQsub hCW W hW_bd
  have hQmax_le : Qmax ≤ 2 * Q := Finset.sup_le fun q hq => (Finset.mem_Ico.mp (hQsub hq)).2.le
  have hK_le : ((K₀ + 1 : ℕ) : ℝ) ≤ ((4 * Nat.clog 2 ((2 * Q) ^ 4 + 1) + 81 : ℕ) : ℝ) := by
    have hc := Nat.clog_mono_right 2 (Nat.add_le_add_right (Nat.pow_le_pow_left hQmax_le 4) 1)
    exact_mod_cast (by dsimp only [K₀, N₀]; omega : K₀ + 1 ≤ 4 * Nat.clog 2 ((2 * Q) ^ 4 + 1) + 81)
  have hC2_pos := gamma1OffDiagConst_pos 2
  calc _ ≤ gamma1OffDiagConst 2 * ((K₀ + 1 : ℕ) : ℝ) * Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2) := hlim
    _ ≤ gamma1OffDiagConst 2 * (((4 * Nat.clog 2 ((2 * Q) ^ 4 + 1) + 81 : ℕ) : ℝ)) *
          (C_W * (Q : ℝ) ^ (-(3 / 2 : ℝ))) := by gcongr
    _ = _ := by ring

private lemma gamma1_diag_mass_error_k3 {k Q : ℕ} (hk3 : 3 ≤ k) (hQ : 1 ≤ Q)
    {Qset : Finset ℕ} (hQsub : Qset ⊆ Finset.Ico Q (2 * Q))
    {C_W : ℝ} (hCW : 0 ≤ C_W) (m_chi : ℕ) (W : ℕ → ℂ)
    (hW_bd : ∀ q ∈ Qset, ‖W q‖ ≤ C_W / (Q : ℝ) ^ 2) :
    ‖2 * π * Complex.I ^ (-(k : ℤ)) *
      ∑ q ∈ Qset, W q * ∑ χ ∈ primParityChars q k, χ (m_chi : ZMod q) *
        ∑' c : PosMult q, (kloostermanSumChi q χ 1 1 c.1 / (c.1 : ℂ)) *
          Complex.besselJ ((k - 1 : ℕ) : ℂ) ((4 * π / (c.1 : ℝ) : ℝ) : ℂ)‖ ≤
      (8 * π * Real.exp (2 * π)) * C_W * (((4 * Nat.clog 2 ((2 * Q) ^ 4 + 1) + 81 : ℕ) : ℝ)) *
        (Q : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hQset : ∀ q ∈ Qset, 1 ≤ q := fun q hq => by have := (Finset.mem_Ico.mp (hQsub hq)).1; omega
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpt_tsum : ∀ q ∈ Qset, ∀ [NeZero q], ∀ χ : DirichletCharacter ℂ q,
      ‖∑' c : PosMult q, (kloostermanSumChi q χ 1 1 c.1 / (c.1 : ℂ)) *
          Complex.besselJ ((k - 1 : ℕ) : ℂ) ((4 * π / (c.1 : ℝ) : ℝ) : ℂ)‖ ≤
        2 * Real.exp (2 * π) / (q : ℝ) ^ 2 := fun q hq _ χ => by
    have hq1 : 1 ≤ q := hQset q hq
    have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfac_le : (2 * π) ^ (k - 1) / ((k - 1).factorial : ℝ) ≤ Real.exp (2 * π) :=
      Real.pow_div_factorial_le_exp (2 * π) (by positivity) (k - 1)
    have htsum_r_le : ∑' r : ℕ, (((r + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 2 := by
      have hsum_pos : Summable (fun r : ℕ => (((r + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
        ((Real.summable_nat_pow_inv (p := 2)).mpr (by omega)).comp_injective
          (fun _ _ h => Nat.add_right_cancel h)
      refine hsum_pos.tsum_le_of_sum_le (fun s => ?_)
      let M := s.sup id + 2
      have hsub : s.image (fun r => r + 1) ⊆ Finset.Ico 1 M := fun x hx => by
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_Ico.mpr ⟨by omega, by have := Finset.le_sup (f := id) hr; dsimp [M, id] at *; omega⟩
      have hinj : Set.InjOn (fun r : ℕ => r + 1) (s : Set ℕ) := fun _ _ _ _ h => Nat.add_right_cancel h
      calc ∑ r ∈ s, (((r + 1 : ℕ) : ℝ) ^ 2)⁻¹ = ∑ x ∈ s.image (fun r : ℕ => r + 1), ((x : ℝ) ^ 2)⁻¹ :=
            (Finset.sum_image (f := fun x : ℕ => ((x : ℝ) ^ 2)⁻¹) hinj).symm
        _ ≤ ∑ x ∈ Finset.Ico 1 M, ((x : ℝ) ^ 2)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ 2 := sum_inv_sq_Ico_le_two M
    have hterm_bd : ∀ c : PosMult q,
        ‖(kloostermanSumChi q χ 1 1 c.1 / (c.1 : ℂ)) *
            Complex.besselJ ((k - 1 : ℕ) : ℂ) ((4 * π / (c.1 : ℝ) : ℝ) : ℂ)‖ ≤
          (Real.exp (2 * π) / (q : ℝ) ^ 2) * ((((c.1 / q : ℕ) : ℝ) ^ 2)⁻¹) := fun c => by
      have hc_pos : 0 < c.1 := c.2.1; let _ : NeZero c.1 := ⟨hc_pos.ne'⟩
      have hcR_pos : (0 : ℝ) < (c.1 : ℝ) := Nat.cast_pos.mpr hc_pos
      have hK : ‖kloostermanSumChi q χ 1 1 c.1 / (c.1 : ℂ)‖ ≤ 1 := by
        rw [norm_div, Complex.norm_natCast, div_le_one hcR_pos]; exact norm_kloostermanSumChi_le_nat q χ 1 1 c.1
      have hJ := norm_besselJ_ofReal_le_pow (k - 1) (4 * π / (c.1 : ℝ))
      have harg : |4 * π / (c.1 : ℝ)| / 2 = 2 * π / (c.1 : ℝ) := by rw [abs_of_nonneg (by positivity)]; ring
      rw [harg, div_pow] at hJ
      have hinv : ((c.1 : ℝ) ^ (k - 1))⁻¹ ≤ ((c.1 : ℝ) ^ 2)⁻¹ :=
        inv_anti₀ (pow_pos hcR_pos 2) (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ c.1)) (by omega))
      have hceq : (c.1 : ℝ) = (q : ℝ) * ((c.1 / q : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' c.2.2).symm
      rw [norm_mul]
      calc _ ≤ 1 * ((2 * π) ^ (k - 1) / (c.1 : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ)) :=
            mul_le_mul hK hJ (norm_nonneg _) zero_le_one
        _ = ((2 * π) ^ (k - 1) / ((k - 1).factorial : ℝ)) * ((c.1 : ℝ) ^ (k - 1))⁻¹ := by ring
        _ ≤ Real.exp (2 * π) * ((c.1 : ℝ) ^ 2)⁻¹ := mul_le_mul hfac_le hinv (by positivity) (by positivity)
        _ = _ := by rw [hceq, mul_pow, mul_inv]; ring
    let e : ℕ ≃ PosMult q :=
      { toFun := fun r => ⟨q * (r + 1), Nat.mul_pos (by omega) (Nat.succ_pos r), dvd_mul_right q _⟩
        invFun := fun c => c.1 / q - 1
        left_inv := fun r => by simp [Nat.mul_div_cancel_left _ (by omega : 0 < q)]
        right_inv := fun c => by
          apply Subtype.ext
          have hd : 1 ≤ c.1 / q := Nat.div_pos (Nat.le_of_dvd c.2.1 c.2.2) (by omega)
          dsimp only; rw [Nat.sub_add_cancel hd, Nat.mul_div_cancel' c.2.2] }
    have hsumm_pm := gamma1_petersson_offdiag_summable q hk3 χ 1 1
    have hsumm_pm' : Summable (fun c : PosMult q => (kloostermanSumChi q χ 1 1 c.1 / (c.1 : ℂ)) *
        Complex.besselJ ((k - 1 : ℕ) : ℂ) ((4 * π / (c.1 : ℝ) : ℝ) : ℂ)) := by simpa using hsumm_pm
    have hsumm_rhs : Summable (fun c : PosMult q => (Real.exp (2 * π) / (q : ℝ) ^ 2) * ((((c.1 / q : ℕ) : ℝ) ^ 2)⁻¹)) := by
      rw [← Equiv.summable_iff e]
      have hsum_pos : Summable (fun r : ℕ => (((r + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
        ((Real.summable_nat_pow_inv (p := 2)).mpr (by omega)).comp_injective
          (fun _ _ h => Nat.add_right_cancel h)
      refine (hsum_pos.mul_left (Real.exp (2 * π) / (q : ℝ) ^ 2)).congr fun r => ?_
      simp [e, Nat.mul_div_cancel_left _ (by omega : 0 < q)]
    calc _ ≤ ∑' c : PosMult q, ‖(kloostermanSumChi q χ 1 1 c.1 / (c.1 : ℂ)) *
              Complex.besselJ ((k - 1 : ℕ) : ℂ) ((4 * π / (c.1 : ℝ) : ℝ) : ℂ)‖ := norm_tsum_le_tsum_norm hsumm_pm'.norm
      _ ≤ ∑' c : PosMult q, (Real.exp (2 * π) / (q : ℝ) ^ 2) * ((((c.1 / q : ℕ) : ℝ) ^ 2)⁻¹) :=
            Summable.tsum_le_tsum hterm_bd hsumm_pm'.norm hsumm_rhs
      _ = ∑' r : ℕ, (Real.exp (2 * π) / (q : ℝ) ^ 2) * ((((r + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
            rw [← Equiv.tsum_eq e]; refine tsum_congr fun r => by simp [e, Nat.mul_div_cancel_left _ (by omega : 0 < q)]
      _ = (Real.exp (2 * π) / (q : ℝ) ^ 2) * ∑' r : ℕ, (((r + 1 : ℕ) : ℝ) ^ 2)⁻¹ := tsum_mul_left
      _ ≤ (Real.exp (2 * π) / (q : ℝ) ^ 2) * 2 := mul_le_mul_of_nonneg_left htsum_r_le (by positivity)
      _ = 2 * Real.exp (2 * π) / (q : ℝ) ^ 2 := by ring
  have hcardQ : (Qset.card : ℝ) ≤ (Q : ℝ) := by
    have hc := (Finset.card_le_card hQsub).trans_eq (Nat.card_Ico Q (2 * Q))
    exact_mod_cast (by omega : Qset.card ≤ Q)
  have hsum_bd : ‖∑ q ∈ Qset, W q * ∑ χ ∈ primParityChars q k, χ (m_chi : ZMod q) *
        ∑' c : PosMult q, (kloostermanSumChi q χ 1 1 c.1 / (c.1 : ℂ)) *
          Complex.besselJ ((k - 1 : ℕ) : ℂ) ((4 * π / (c.1 : ℝ) : ℝ) : ℂ)‖ ≤
      4 * Real.exp (2 * π) * C_W / (Q : ℝ) ^ 2 := by
    refine (norm_sum_le _ _).trans ?_
    have hq_bd : ∀ q ∈ Qset, ‖W q * ∑ χ ∈ primParityChars q k, χ (m_chi : ZMod q) *
          ∑' c : PosMult q, (kloostermanSumChi q χ 1 1 c.1 / (c.1 : ℂ)) *
            Complex.besselJ ((k - 1 : ℕ) : ℂ) ((4 * π / (c.1 : ℝ) : ℝ) : ℂ)‖ ≤
        4 * Real.exp (2 * π) * C_W / (Q : ℝ) ^ 3 := fun q hq => by
      have hqI := Finset.mem_Ico.mp (hQsub hq); let _ : NeZero q := ⟨by omega⟩
      have hχcard : ((primParityChars q k).card : ℝ) ≤ 2 * (Q : ℝ) := by
        have hc : (primParityChars q k).card ≤ 2 * Q :=
          ((primParityCount_le_totient q k).trans (Nat.totient_le q)).trans hqI.2.le
        exact_mod_cast hc
      have hq_ge : (Q : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 := pow_le_pow_left₀ hQ_pos.le (by exact_mod_cast hqI.1) 2
      rw [norm_mul]
      have hinner : ‖∑ χ ∈ primParityChars q k, χ (m_chi : ZMod q) *
            ∑' c : PosMult q, (kloostermanSumChi q χ 1 1 c.1 / (c.1 : ℂ)) *
              Complex.besselJ ((k - 1 : ℕ) : ℂ) ((4 * π / (c.1 : ℝ) : ℝ) : ℂ)‖ ≤
          (2 * (Q : ℝ)) * (2 * Real.exp (2 * π) / (Q : ℝ) ^ 2) := by
        calc _ ≤ ∑ χ ∈ primParityChars q k, ‖χ (m_chi : ZMod q)‖ *
              ‖∑' c : PosMult q, (kloostermanSumChi q χ 1 1 c.1 / (c.1 : ℂ)) *
                Complex.besselJ ((k - 1 : ℕ) : ℂ) ((4 * π / (c.1 : ℝ) : ℝ) : ℂ)‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_mul _ _).le)
          _ ≤ ∑ _χ ∈ primParityChars q k, (2 * Real.exp (2 * π) / (Q : ℝ) ^ 2) := Finset.sum_le_sum fun χ _ => by
              calc _ ≤ 1 * (2 * Real.exp (2 * π) / (q : ℝ) ^ 2) :=
                    mul_le_mul (χ.norm_le_one _) (hpt_tsum q hq χ) (norm_nonneg _) zero_le_one
                _ ≤ 2 * Real.exp (2 * π) / (Q : ℝ) ^ 2 := by rw [one_mul]; gcongr
          _ = ((primParityChars q k).card : ℝ) * (2 * Real.exp (2 * π) / (Q : ℝ) ^ 2) := by simp
          _ ≤ _ := mul_le_mul_of_nonneg_right hχcard (by positivity)
      calc ‖W q‖ * _ ≤ (C_W / (Q : ℝ) ^ 2) * ((2 * (Q : ℝ)) * (2 * Real.exp (2 * π) / (Q : ℝ) ^ 2)) :=
            mul_le_mul (hW_bd q hq) hinner (norm_nonneg _) (by positivity)
        _ = 4 * Real.exp (2 * π) * C_W / (Q : ℝ) ^ 3 := by field_simp [hQ_pos.ne']; ring
    calc _ ≤ ∑ _q ∈ Qset, (4 * Real.exp (2 * π) * C_W / (Q : ℝ) ^ 3) := Finset.sum_le_sum hq_bd
      _ = (Qset.card : ℝ) * (4 * Real.exp (2 * π) * C_W / (Q : ℝ) ^ 3) := by simp
      _ ≤ (Q : ℝ) * (4 * Real.exp (2 * π) * C_W / (Q : ℝ) ^ 3) := mul_le_mul_of_nonneg_right hcardQ (by positivity)
      _ = 4 * Real.exp (2 * π) * C_W / (Q : ℝ) ^ 2 := by field_simp [hQ_pos.ne']
  have hQ2_le : ((Q : ℝ) ^ 2)⁻¹ ≤ (Q : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hQ_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hQ) (by norm_num)
  have h1_le_log : (1 : ℝ) ≤ (((4 * Nat.clog 2 ((2 * Q) ^ 4 + 1) + 81 : ℕ) : ℝ)) := by exact_mod_cast (by omega)
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, norm_zpow, Complex.norm_I, one_zpow, mul_one]
  calc 2 * π * _ ≤ 2 * π * (4 * Real.exp (2 * π) * C_W / (Q : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_bd (by positivity)
    _ = (8 * π * Real.exp (2 * π)) * C_W * 1 * ((Q : ℝ) ^ 2)⁻¹ := by ring
    _ ≤ (8 * π * Real.exp (2 * π)) * C_W * (((4 * Nat.clog 2 ((2 * Q) ^ 4 + 1) + 81 : ℕ) : ℝ)) *
          (Q : ℝ) ^ (-(3 / 2 : ℝ)) := by gcongr

/-- **Uniform Diagonal-Mass Petersson Error Bound (`ALL k ≥ 2`, ANY `m_chi : ℕ`):**
Controls the difference between `gamma1FamilySum B W m_chi (fun _ _ _ _ => 1)` and the main
character sum `∑_{q ∈ Qset} W(q) ∑_{χ ∈ primParityChars q k} χ(m_chi)` with saving `Q^{-3/2}`
(in fact `Q^{-2}` for `k ≥ 3`), UNIFORMLY in `m_chi : ℕ`! -/
theorem gamma1_diag_mass_error_bound {k Q : ℕ} (hk : 2 ≤ k) (hQ : 1 ≤ Q)
    {Qset : Finset ℕ} (hQsub : Qset ⊆ Finset.Ico Q (2 * Q))
    {C_W : ℝ} (hCW : 0 ≤ C_W) (m_chi : ℕ) (W : ℕ → ℂ)
    (hW_bd : ∀ q ∈ Qset, ‖W q‖ ≤ C_W / (Q : ℝ) ^ 2)
    (B : Gamma1CuspBasis k Qset) :
    ‖gamma1FamilySum B W m_chi (fun _ _ _ _ => 1) -
      ∑ q ∈ Qset, W q * ∑ χ ∈ primParityChars q k, χ (m_chi : ZMod q)‖ ≤
      gamma1MassErrConst k * C_W * (((4 * Nat.clog 2 ((2 * Q) ^ 4 + 1) + 81 : ℕ) : ℝ)) *
        (Q : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hQset : ∀ q ∈ Qset, 1 ≤ q := fun q hq => by have := (Finset.mem_Ico.mp (hQsub hq)).1; omega
  have hdiff_eq :
      gamma1FamilySum B W m_chi (fun _ _ _ _ => 1) -
        ∑ q ∈ Qset, W q * ∑ χ ∈ primParityChars q k, χ (m_chi : ZMod q) =
      2 * π * Complex.I ^ (-(k : ℤ)) *
        ∑ q ∈ Qset, W q * ∑ χ ∈ primParityChars q k, χ (m_chi : ZMod q) *
          ∑' c : PosMult q, (kloostermanSumChi q χ 1 1 c.1 / (c.1 : ℂ)) *
            Complex.besselJ ((k - 1 : ℕ) : ℂ) ((4 * π / (c.1 : ℝ) : ℝ) : ℂ) := by
    unfold gamma1FamilySum
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq_ne : q ≠ 0 := by have := hQset q hq; omega
    rw [dite_eq_right hq_ne, ← mul_sub, mul_left_comm (2 * π * Complex.I ^ (-(k : ℤ)))]
    congr 1
    let _ : NeZero q := ⟨hq_ne⟩
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ hχ => ?_
    have hχ_par : χ (-1) = (-1 : ℂ) ^ k := (Finset.mem_filter.mp hχ).2.2
    have htr := petersson_diag_one_nebentypus q hk hχ_par (B.b q χ) (B.hne q hq χ hχ)
      (B.h1 q hq χ hχ) (B.horth q hq χ hχ) (B.hspan q hq χ hχ)
    simp only [mul_one, htr]; ring
  rw [hdiff_eq]
  by_cases hk2 : k = 2
  · subst hk2
    simpa only [gamma1MassErrConst, ↓reduceIte, Nat.reduceSub, Nat.cast_ofNat] using
      gamma1_diag_mass_error_k2 hQ hQsub hCW m_chi W hW_bd
  · simpa only [gamma1MassErrConst, hk2, ↓reduceIte] using
      gamma1_diag_mass_error_k3 (by omega) hQ hQsub hCW m_chi W hW_bd

/-- **Unconditional Uniform Upper Bound on `gamma1FamilyAbsMass B W` (`ALL k ≥ 2`):**
Shows `gamma1FamilyAbsMass B W ≤ 2 C_W + gamma1MassErrConst k · C_W · (4 clog₂((2Q)⁴+1) + 81) · Q^{-3/2}`! -/
theorem gamma1FamilyAbsMass_le_unconditional {k Q : ℕ} (hk : 2 ≤ k) (hQ : 1 ≤ Q)
    {Qset : Finset ℕ} (hQsub : Qset ⊆ Finset.Ico Q (2 * Q))
    {C_W : ℝ} (hCW : 0 ≤ C_W) (W : ℕ → ℂ)
    (hW_bd : ∀ q ∈ Qset, ‖W q‖ ≤ C_W / (Q : ℝ) ^ 2)
    (B : Gamma1CuspBasis k Qset) :
    gamma1FamilyAbsMass B W ≤
      2 * C_W + gamma1MassErrConst k * C_W * (((4 * Nat.clog 2 ((2 * Q) ^ 4 + 1) + 81 : ℕ) : ℝ)) *
        (Q : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hQset : ∀ q ∈ Qset, 1 ≤ q := fun q hq => by have := (Finset.mem_Ico.mp (hQsub hq)).1; omega
  let Wabs : ℕ → ℂ := fun q => (‖W q‖ : ℂ)
  have hWabs_bd : ∀ q ∈ Qset, ‖Wabs q‖ ≤ C_W / (Q : ℝ) ^ 2 := fun q hq => by
    simpa [Wabs] using hW_bd q hq
  have hmass_eq : (gamma1FamilyAbsMass B W : ℂ) = gamma1FamilySum B Wabs 1 (fun _ _ _ _ => 1) := by
    unfold gamma1FamilyAbsMass gamma1FamilySum
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq_ne : q ≠ 0 := by have := hQset q hq; omega
    rw [dite_eq_right hq_ne, dite_eq_right hq_ne, Complex.ofReal_mul]
    let _ : NeZero q := ⟨hq_ne⟩
    congr 1
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun χ hχ => ?_
    simp only [Nat.cast_one, map_one, one_mul, mul_one, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [abs_of_pos (harmonicWeightNebentypus_pos k (B.hne q hq χ hχ i))]
  have hmain_le : ∑ q ∈ Qset, ‖W q‖ * (primParityCount q k : ℝ) ≤ 2 * C_W := by
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcardQ : (Qset.card : ℝ) ≤ (Q : ℝ) := by
      have hc := (Finset.card_le_card hQsub).trans_eq (Nat.card_Ico Q (2 * Q))
      exact_mod_cast (by omega : Qset.card ≤ Q)
    calc ∑ q ∈ Qset, ‖W q‖ * (primParityCount q k : ℝ)
        ≤ ∑ _q ∈ Qset, (C_W / (Q : ℝ) ^ 2) * (2 * (Q : ℝ)) := Finset.sum_le_sum fun q hq => by
            have hqI := Finset.mem_Ico.mp (hQsub hq); let _ : NeZero q := ⟨by omega⟩
            have hχ : (primParityCount q k : ℝ) ≤ 2 * (Q : ℝ) := by
              exact_mod_cast ((primParityCount_le_totient q k).trans (Nat.totient_le q)).trans hqI.2.le
            exact mul_le_mul (hW_bd q hq) hχ (Nat.cast_nonneg _) (by positivity)
      _ = (Qset.card : ℝ) * ((C_W / (Q : ℝ) ^ 2) * (2 * (Q : ℝ))) := by simp
      _ ≤ (Q : ℝ) * ((C_W / (Q : ℝ) ^ 2) * (2 * (Q : ℝ))) := mul_le_mul_of_nonneg_right hcardQ (by positivity)
      _ = 2 * C_W := by field_simp [hQ_pos.ne']
  have herr := gamma1_diag_mass_error_bound hk hQ hQsub hCW 1 Wabs hWabs_bd B
  have hmain_eq : ∑ q ∈ Qset, Wabs q * ∑ χ ∈ primParityChars q k, χ ((1 : ℕ) : ZMod q) =
      ((∑ q ∈ Qset, ‖W q‖ * (primParityCount q k : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun q _ => ?_
    simp [Wabs, primParityCount]
  rw [← hmass_eq, hmain_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at herr
  linarith [(abs_le.mp herr).2]

/-- **Unconditional Positive Lower Bound on Normalized Family Mass (`ALL k ≥ 2`):**
For nonnegative real weights `c_W / Q² ≤ W(q) ≤ C_W / Q²` on `Finset.Ico Q (2 * Q)`, the total
harmonic family mass `N_k^h(Q; W) = gamma1FamilySum B W 1 (fun _ _ _ _ => 1)` is genuinely real
and bounded below by `(c_W / 40)` for all sufficiently large `Q`! -/
theorem gamma1FamilySum_one_lower_eventually {k : ℕ} (hk : 2 ≤ k) {c_W C_W : ℝ}
    (hcW : 0 < c_W) (hCW : c_W ≤ C_W) :
    ∃ Q₀ : ℕ, 20000 ≤ Q₀ ∧ ∀ Q : ℕ, Q₀ ≤ Q →
      ∀ (W : ℕ → ℝ) (B : Gamma1CuspBasis k (Finset.Ico Q (2 * Q))),
        (∀ q ∈ Finset.Ico Q (2 * Q), c_W / (Q : ℝ) ^ 2 ≤ W q ∧ W q ≤ C_W / (Q : ℝ) ^ 2) →
        c_W / 40 ≤ (gamma1FamilySum B (fun q => (W q : ℂ)) 1 (fun _ _ _ _ => 1)).re ∧
          c_W / 40 ≤ ‖gamma1FamilySum B (fun q => (W q : ℂ)) 1 (fun _ _ _ _ => 1)‖ := by
  have hCW_pos : 0 < C_W := lt_of_lt_of_le hcW hCW
  have hdecay : Tendsto (fun Q : ℕ =>
      gamma1MassErrConst k * C_W * (((4 * Nat.clog 2 ((2 * Q) ^ 4 + 1) + 81 : ℕ) : ℝ)) *
        (Q : ℝ) ^ (-(3 / 2 : ℝ))) atTop (nhds 0) := by
    have hlog_dom : Tendsto (fun Q : ℕ =>
        (gamma1MassErrConst k * C_W * 160) * ((Real.log (Q : ℝ) + 1) ^ 1 * (Q : ℝ) ^ (-(3 / 2 : ℝ))))
        atTop (nhds 0) := by
      simpa using (tendsto_log_pow_mul_rpow_neg_zero (α := -(3 / 2 : ℝ)) (by norm_num) 1).const_mul
        (gamma1MassErrConst k * C_W * 160)
    refine squeeze_zero' ?_ ?_ hlog_dom
    · exact Filter.Eventually.of_forall fun Q => by have := gamma1MassErrConst_pos k; positivity
    · filter_upwards [Filter.eventually_ge_atTop (4 : ℕ)] with Q hQ4
      have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
      have hclog_le : (Nat.clog 2 ((2 * Q) ^ 4 + 1) : ℝ) ≤ 16 * Real.log (Q : ℝ) + 1 := by
        have hlt : 2 ^ (Nat.clog 2 ((2 * Q) ^ 4 + 1) - 1) < (2 * Q) ^ 4 + 1 :=
          Nat.pow_pred_clog_lt_self 2 (by
            have : 1 ≤ (2 * Q) ^ 4 := Nat.one_le_pow 4 (2 * Q) (by omega); omega)
        have h2 : ((2 ^ (Nat.clog 2 ((2 * Q) ^ 4 + 1) - 1) : ℕ) : ℝ) ≤ (4 * (Q : ℝ)) ^ 4 := by
          have h1 : 1 ≤ Q ^ 4 := Nat.one_le_pow 4 Q (by omega)
          have : (2 * Q) ^ 4 + 1 ≤ (4 * Q) ^ 4 := by
            have ha : (2 * Q) ^ 4 = 16 * Q ^ 4 := by ring
            have hb : (4 * Q) ^ 4 = 256 * Q ^ 4 := by ring
            omega
          exact_mod_cast hlt.le.trans this
        have hlog2 : Real.log 2 > 1 / 2 := by linarith [Real.log_two_gt_d9]
        have hlog_ineq : ((Nat.clog 2 ((2 * Q) ^ 4 + 1) - 1 : ℕ) : ℝ) * Real.log 2 ≤ 4 * Real.log (4 * (Q : ℝ)) := by
          calc _ = Real.log (((2 ^ (Nat.clog 2 ((2 * Q) ^ 4 + 1) - 1) : ℕ) : ℝ)) := by
                rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
            _ ≤ Real.log ((4 * (Q : ℝ)) ^ 4) := Real.log_le_log (by positivity) h2
            _ = 4 * Real.log (4 * (Q : ℝ)) := by rw [Real.log_pow]; push_cast; rfl
        have h4Q : Real.log (4 * (Q : ℝ)) ≤ 2 * Real.log (Q : ℝ) := by
          rw [Real.log_mul (by norm_num) hQ_pos.ne']
          have : Real.log 4 ≤ Real.log (Q : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hQ4)
          linarith
        have hc_cast : (Nat.clog 2 ((2 * Q) ^ 4 + 1) : ℝ) ≤ ((Nat.clog 2 ((2 * Q) ^ 4 + 1) - 1 : ℕ) : ℝ) + 1 := by
          have : Nat.clog 2 ((2 * Q) ^ 4 + 1) ≤ (Nat.clog 2 ((2 * Q) ^ 4 + 1) - 1) + 1 := by omega
          exact_mod_cast this
        nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.clog 2 ((2 * Q) ^ 4 + 1) - 1)]
      have hcomb : (((4 * Nat.clog 2 ((2 * Q) ^ 4 + 1) + 81 : ℕ) : ℝ)) ≤ 160 * (Real.log (Q : ℝ) + 1) := by
        push_cast; nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ (Q : ℝ) by exact_mod_cast (by omega : 1 ≤ Q))]
      have hC_nn : 0 ≤ gamma1MassErrConst k * C_W := mul_nonneg (gamma1MassErrConst_pos k).le (by linarith)
      calc _ ≤ gamma1MassErrConst k * C_W * (160 * (Real.log (Q : ℝ) + 1)) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) := by gcongr
        _ = (gamma1MassErrConst k * C_W * 160) * ((Real.log (Q : ℝ) + 1) ^ 1 * (Q : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
  obtain ⟨Q₁, hQ₁⟩ := (Metric.tendsto_atTop.mp hdecay) (c_W / 40) (by positivity)
  refine ⟨max Q₁ 20000, le_max_right _ _, fun Q hQ W B hW => ?_⟩
  have hQ20 : 20000 ≤ Q := le_trans (le_max_right _ _) hQ
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hW_bd : ∀ q ∈ Finset.Ico Q (2 * Q), ‖(W q : ℂ)‖ ≤ C_W / (Q : ℝ) ^ 2 := fun q hq => by
    rw [Complex.norm_real, Real.norm_of_nonneg (le_trans (by positivity) (hW q hq).1)]
    exact (hW q hq).2
  have herr := gamma1_diag_mass_error_bound hk (by omega) (Finset.Subset.refl _) (by linarith) 1 (fun q => (W q : ℂ)) hW_bd B
  have herr_small : gamma1MassErrConst k * C_W * (((4 * Nat.clog 2 ((2 * Q) ^ 4 + 1) + 81 : ℕ) : ℝ)) *
      (Q : ℝ) ^ (-(3 / 2 : ℝ)) < c_W / 40 := by
    have h := hQ₁ Q (le_trans (le_max_left _ _) hQ)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by have := gamma1MassErrConst_pos k; positivity)] at h
    exact h
  have hmain_eq : (∑ q ∈ Finset.Ico Q (2 * Q), (W q : ℂ) * ∑ χ ∈ primParityChars q k, χ ((1 : ℕ) : ZMod q)).re =
      ∑ q ∈ Finset.Ico Q (2 * Q), W q * (primParityCount q k : ℝ) := by
    rw [Complex.re_sum]; refine Finset.sum_congr rfl fun q _ => by
      simp [primParityCount]
  have hmain_ge : c_W / 20 ≤ ∑ q ∈ Finset.Ico Q (2 * Q), W q * (primParityCount q k : ℝ) := by
    calc c_W / 20 = (c_W / (Q : ℝ) ^ 2) * ((1 / 20 : ℝ) * (Q : ℝ) ^ 2) := by field_simp [hQ_pos.ne']
      _ ≤ (c_W / (Q : ℝ) ^ 2) * ∑ q ∈ Finset.Ico Q (2 * Q), (primParityCount q k : ℝ) :=
            mul_le_mul_of_nonneg_left (sum_primParityCount_dyadic_lower hQ20 k) (by positivity)
      _ = ∑ q ∈ Finset.Ico Q (2 * Q), (c_W / (Q : ℝ) ^ 2) * (primParityCount q k : ℝ) := Finset.mul_sum ..
      _ ≤ ∑ q ∈ Finset.Ico Q (2 * Q), W q * (primParityCount q k : ℝ) :=
            Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_right (hW q hq).1 (Nat.cast_nonneg _)
  have hre_diff : |(gamma1FamilySum B (fun q => (W q : ℂ)) 1 (fun _ _ _ _ => 1)).re -
      ∑ q ∈ Finset.Ico Q (2 * Q), W q * (primParityCount q k : ℝ)| ≤ c_W / 40 := by
    rw [← hmain_eq, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (herr.trans herr_small.le)
  have hre_ge : c_W / 40 ≤ (gamma1FamilySum B (fun q => (W q : ℂ)) 1 (fun _ _ _ _ => 1)).re := by
    linarith [(abs_le.mp hre_diff).1]
  exact ⟨hre_ge, hre_ge.trans (Complex.re_le_norm _)⟩


/-! ## Concrete Non-Vacuity Witness (`Qset = {5}`, `k = 2`) -/

/-- Non-vacuity witness: uniform `M_fam` bound and positive `gamma1MassErrConst` at `Qset = {5}`, `k = 2`. -/
example (B5 : Gamma1CuspBasis 2 {5}) :
    0 < gamma1MassErrConst 2 ∧
    gamma1FamilyAbsMass B5 (fun _ => (1 : ℂ)) ≤
      2 * 25 + gamma1MassErrConst 2 * 25 * (((4 * Nat.clog 2 ((2 * 5) ^ 4 + 1) + 81 : ℕ) : ℝ)) *
        (5 : ℝ) ^ (-(3 / 2 : ℝ)) :=
  ⟨gamma1MassErrConst_pos 2,
   gamma1FamilyAbsMass_le_unconditional (k := 2) (Q := 5) le_rfl (by omega)
     (Qset := {5}) (by decide) (C_W := 25) (by norm_num) (fun _ => 1)
     (fun _ _ => by simp; norm_num) B5⟩

end Gamma1Density
