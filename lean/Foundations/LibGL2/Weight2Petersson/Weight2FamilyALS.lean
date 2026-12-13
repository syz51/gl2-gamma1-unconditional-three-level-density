/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Foundations.LibGL2.StepanovWeil.DischargeCore
import Foundations.LibGL2Gamma1.BesselThreeRegionSeparation
import Foundations.LibGL2.Weight2Petersson.Weight2TraceFormula

/-!
# Unconditional Weight `k = 2` Family Off-Diagonal ALS Bound & Region III Weil Tail

Wires the unconditional weight-`2` Petersson discharge (`weight2Gamma1PeterssonInput_unconditional`)
into `LibGL2Gamma1.gamma1_weight2_cutoff_als_bound` together with the unconditional Region III
Weil Kloosterman bounds (`bessel_region3_coprime_weil_bound weilKloostermanPrimeInput_unconditional`,
`region3_r_tail_convergent_all_k`, and `weil_kloostermanChi_bound_unconditional`) to obtain the
unconditional `k = 2` family off-diagonal ALS engine with ZERO `Weight2Gamma1PeterssonInput` and
ZERO `WeilKloostermanPrimeInput` hypotheses:

* `gamma1_weight2_cutoff_als_bound_unconditional`: Regions I–II dyadic cutoff ALS bound + exact
  convergence to `gamma1FamilySum` for `k = 2`, ZERO `Weight2Gamma1PeterssonInput`.
* `bessel_region3_weight2_coprime_weil_and_tail_unconditional`:
  unconditional Region III coprime CRT Weil + `r^{-3/2}` tail convergence at `k = 2`.
* `gamma1_weight2_region3_tail_bound`: explicit `O((2^{K₀})^{-1/4})` Region III tail bound for
  `‖T2 K - T2 K₀‖` (`K ≥ K₀ ≥ 1`).
* `gamma1_weight2_family_offdiag_als_bound_unconditional`: full unconditional `k = 2` family
  off-diagonal ALS bound matching `gamma1_family_offdiag_als_bound` (ZERO residual hypotheses!).
* `gamma1_weight2_dyadic_prime_offdiag_bound_unconditional`: unconditional `Q^{-3/2} √(m_pet P) · O(log(Q m_pet P))`
  dyadic prime bound at `k = 2`.
-/

set_option autoImplicit false

namespace Foundations.LibGL2.Weight2Petersson

open Complex Real Finset Filter Topology CongruenceSubgroup
open FormalMath.ModularForms Foundations.LibGL2
open Foundations.LibGL2Gamma1
open scoped Real BigOperators Classical ComplexConjugate

/-! ## 1. Unconditional `k = 2` Cutoff ALS Bound & Region III Coprime Weil Tail -/

/-- **Unconditional Weight `k = 2` Dyadic Cutoff ALS Bound & Convergence (ZERO `Weight2Gamma1PeterssonInput`):**
Plugs `weight2Gamma1PeterssonInput_unconditional` directly into `LibGL2Gamma1.gamma1_weight2_cutoff_als_bound`. -/
theorem gamma1_weight2_cutoff_als_bound_unconditional {m_pet P : ℕ} (hm_pet : 1 ≤ m_pet) (hP : 1 ≤ P)
    {S : Finset ℕ} (hS : S ⊆ Finset.Ico P (2 * P)) (hS_ne : ∀ p ∈ S, m_pet ≠ p)
    {Qset : Finset ℕ} (hQset : ∀ q ∈ Qset, 1 ≤ q) (m_chi : ℕ) (W α : ℕ → ℂ)
    (B : Gamma1CuspBasis 2 Qset) :
    let Jker : ℕ → ℕ → ℂ := fun q' p =>
      Complex.besselJ ((1 : ℕ) : ℂ) ((4 * π * Real.sqrt ((m_pet * p : ℕ) : ℝ) / (q' : ℝ) : ℝ) : ℂ)
    let T2 : ℕ → ℂ := fun K =>
      2 * π * Complex.I ^ (-(2 : ℤ)) *
        ∑ q ∈ Qset, W q * ∑ χ ∈ primParityChars q 2, χ (m_chi : ZMod q) *
          ∑ q' ∈ (Finset.Ico 1 (2 ^ K)).filter (fun q' => q ∣ q'),
            ∑ p ∈ S, α p * (kloostermanSumChi q χ (m_pet : ℤ) (p : ℤ) q' / (q' : ℂ)) * Jker q' p
    Tendsto T2 atTop (nhds (gamma1FamilySum B W m_chi (fun q _ χ i =>
        conj (normHeckeCoeffGamma1 (B.b q χ i).1 m_pet) *
          ∑ p ∈ S, α p * normHeckeCoeffGamma1 (B.b q χ i).1 p))) ∧
    ∀ K : ℕ, ‖T2 K‖ ≤
      gamma1OffDiagConst 2 * (K : ℝ) * Real.sqrt ((m_pet * P : ℕ) : ℝ) *
        Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2) * Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2) :=
  gamma1_weight2_cutoff_als_bound hm_pet hP hS hS_ne hQset m_chi W α B
    (weight2Gamma1PeterssonInput_unconditional Qset hQset B)

/-- **Unconditional Weight `k = 2` Region III Coprime CRT Weil + Convergent `r^{-3/2}` Tail**
(ZERO `WeilKloostermanPrimeInput`): combines `bessel_region3_coprime_weil_bound weilKloostermanPrimeInput_unconditional`
with `region3_r_tail_convergent_all_k` at `k = 2`. -/
theorem bessel_region3_weight2_coprime_weil_and_tail_unconditional
    {p c m R₁ : ℕ} (hc : 1 ≤ c) (hm : 1 ≤ m) (hcop : Nat.Coprime c m) (hR₁ : 1 ≤ R₁) (N : ℕ) :
    ‖(congruenceKloosterman p c m / ((c * m : ℕ) : ℂ)) *
        Complex.besselJ ((1 : ℕ) : ℂ) ((4 * π * Real.sqrt (p : ℝ) / ((c * m : ℕ) : ℝ) : ℝ) : ℂ)‖ ≤
      (((Nat.divisors c).card : ℝ) / (Real.sqrt (c : ℝ) * (m : ℝ))) *
        (2 * π * Real.sqrt (p : ℝ) / ((c * m : ℕ) : ℝ)) ∧
    ∑ r ∈ Finset.Ioc R₁ N, ((r : ℝ) ^ (-(3 / 2 : ℝ))) ≤ 4 * ((R₁ : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have h1 := bessel_region3_coprime_weil_bound weilKloostermanPrimeInput_unconditional (k := 2) (p := p) hc hm hcop
  have h2 := region3_r_tail_convergent_all_k (k := 2) (R₁ := R₁) le_rfl hR₁ N
  rw [show (-(((2 : ℕ) : ℝ) - 1 / 2)) = -(3 / 2 : ℝ) by norm_num,
    show (-(((2 : ℕ) : ℝ) - 3 / 2)) = -(1 / 2 : ℝ) by norm_num] at h2
  exact ⟨by simpa using h1, h2⟩

/-! ## 2. Elementary `c^{-5/4}` Tail Telescope & Explicit `k = 2` Region III Weil Tail -/

private lemma rpow_neg_five_quarters_le_four_diff {r : ℕ} (hr : 2 ≤ r) :
    (r : ℝ) ^ (-(5 / 4 : ℝ)) ≤
      4 * (((r - 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) - (r : ℝ) ^ (-(1 / 4 : ℝ))) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrm1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let a : ℝ := ((r - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)
  let b : ℝ := (r : ℝ) ^ (1 / 4 : ℝ)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hrm1_pos _
  have hb_pos : 0 < b := Real.rpow_pos_of_pos hr_pos _
  have hab : a ≤ b := Real.rpow_le_rpow hrm1_pos.le (by exact_mod_cast Nat.sub_le r 1) (by norm_num)
  have ha4 : a ^ 4 = ((r - 1 : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hrm1_pos.le]; norm_num
  have hb4 : b ^ 4 = (r : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]; norm_num
  have hdiff4 : b ^ 4 - a ^ 4 = 1 := by
    rw [hb4, ha4, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]; ring
  have hfactor : b ^ 4 - a ^ 4 = (b - a) * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) := by ring
  have hpoly : b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3 ≤ 4 * b ^ 3 := by
    have h1 : b ^ 2 * a ≤ b ^ 3 := by nlinarith [sq_nonneg b]
    have h2 : b * a ^ 2 ≤ b ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left hab ha_pos.le]
    have h3 : a ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ ha_pos.le hab 3
    linarith
  have h1_le : 1 ≤ 4 * b ^ 3 * (b - a) := by
    rw [← hdiff4, hfactor]
    calc (b - a) * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3)
        ≤ (b - a) * (4 * b ^ 3) := mul_le_mul_of_nonneg_left hpoly (sub_nonneg.mpr hab)
      _ = 4 * b ^ 3 * (b - a) := by ring
  have hr54 : (r : ℝ) ^ (-(5 / 4 : ℝ)) = (b * b ^ 4)⁻¹ := by
    rw [hb4, Real.rpow_neg hr_pos.le]
    congr 1
    rw [mul_comm b, ← Real.rpow_one_add' hr_pos.le (by norm_num)]
    congr 1; norm_num
  have hinv_diff : ((r - 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) - (r : ℝ) ^ (-(1 / 4 : ℝ)) =
      (b - a) / (a * b) := by
    rw [Real.rpow_neg hrm1_pos.le, Real.rpow_neg hr_pos.le]
    change a⁻¹ - b⁻¹ = (b - a) / (a * b)
    field_simp [ha_pos.ne', hb_pos.ne']
  rw [hr54, hinv_diff]
  calc (b * b ^ 4)⁻¹ ≤ (a * b ^ 4)⁻¹ := inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right hab (by positivity))
    _ = 1 / (a * b ^ 4) := (one_div _).symm
    _ ≤ (4 * b ^ 3 * (b - a)) / (a * b ^ 4) := div_le_div_of_nonneg_right h1_le (by positivity)
    _ = 4 * ((b - a) / (a * b)) := by field_simp [ha_pos.ne', hb_pos.ne']

/-- Explicit elementary telescope bound `∑_{c ∈ Ico (2^{K₀}) (2^K)} c^{-5/4} ≤ 8 · (2^{K₀})^{-1/4}`
for all `1 ≤ K₀ ≤ K`. -/
lemma sum_Ico_rpow_neg_five_quarters_le {K₀ K : ℕ} (hK₀ : 1 ≤ K₀) (hK : K₀ ≤ K) :
    ∑ c ∈ Finset.Ico (2 ^ K₀ : ℕ) (2 ^ K : ℕ), ((c : ℝ) ^ (-(5 / 4 : ℝ))) ≤
      8 * (((2 ^ K₀ : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) := by
  have h2K₀_ge2 : 2 ≤ 2 ^ K₀ := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hK₀)
  have h2K_ge : 2 ^ K₀ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
  have hpt : ∀ c ∈ Finset.Ico (2 ^ K₀ : ℕ) (2 ^ K : ℕ),
      (c : ℝ) ^ (-(5 / 4 : ℝ)) ≤
        4 * (((c - 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) - (c : ℝ) ^ (-(1 / 4 : ℝ))) := fun c hc =>
    rpow_neg_five_quarters_le_four_diff (by have := (Finset.mem_Ico.mp hc).1; omega)
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.mul_sum]
  have hbij : ∑ c ∈ Finset.Ico (2 ^ K₀ : ℕ) (2 ^ K : ℕ),
        (((c - 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) - (c : ℝ) ^ (-(1 / 4 : ℝ))) =
      ∑ j ∈ Finset.range (2 ^ K - 2 ^ K₀),
        (((2 ^ K₀ - 1 + j : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) -
          ((2 ^ K₀ - 1 + (j + 1) : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) := by
    symm
    refine Finset.sum_bij (fun j _ => 2 ^ K₀ + j)
      (fun j hj => Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
      (fun _ _ _ _ h => by omega)
      (fun c hc => ⟨c - 2 ^ K₀, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hc; omega),
        by have := Finset.mem_Ico.mp hc; omega⟩)
      (fun j _ => by
        rw [show 2 ^ K₀ + j - 1 = 2 ^ K₀ - 1 + j by omega,
          show 2 ^ K₀ + j = 2 ^ K₀ - 1 + (j + 1) by omega])
  rw [hbij, Finset.sum_range_sub' (fun j => ((2 ^ K₀ - 1 + j : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))), add_zero]
  have hlast_nn : 0 ≤ ((2 ^ K₀ - 1 + (2 ^ K - 2 ^ K₀) : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hhalf_nat : 2 ^ (K₀ - 1) ≤ 2 ^ K₀ - 1 := by
    have hsplit : 2 ^ K₀ = 2 * 2 ^ (K₀ - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hK₀, pow_succ']
    have h1 : 1 ≤ 2 ^ (K₀ - 1) := Nat.one_le_two_pow
    omega
  have hhalf_pos : (0 : ℝ) < ((2 ^ (K₀ - 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
  have hstep : ((2 ^ K₀ - 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 2 * (((2 ^ K₀ : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) := by
    have h1 : ((2 ^ K₀ - 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) ≤ ((2 ^ (K₀ - 1) : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hhalf_pos (by exact_mod_cast hhalf_nat) (by norm_num)
    have h2 : ((2 ^ K₀ : ℕ) : ℝ) = 2 * ((2 ^ (K₀ - 1) : ℕ) : ℝ) := by
      have hsplit : 2 ^ K₀ = 2 * 2 ^ (K₀ - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hK₀, pow_succ']
      exact_mod_cast hsplit
    have h2rpow : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have hmul : ((2 ^ (K₀ - 1) : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) =
        (2 : ℝ) ^ (1 / 4 : ℝ) * (((2 ^ K₀ : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) := by
      rw [h2, Real.mul_rpow (by norm_num) hhalf_pos.le, ← mul_assoc, ← Real.rpow_add (by norm_num)]
      norm_num
    calc ((2 ^ K₀ - 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))
        ≤ ((2 ^ (K₀ - 1) : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := h1
      _ = (2 : ℝ) ^ (1 / 4 : ℝ) * (((2 ^ K₀ : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) := hmul
      _ ≤ 2 * (((2 ^ K₀ : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_right h2rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  linarith

private lemma sum_norm_le_sqrt_card_mul_l2 {α : Type*} (s : Finset α) (f : α → ℂ) :
    ∑ x ∈ s, ‖f x‖ ≤ Real.sqrt (s.card : ℝ) * Real.sqrt (∑ x ∈ s, ‖f x‖ ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun x => ‖f x‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_sq (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  exact Real.sqrt_le_sqrt hcs

/-- **Explicit Weight `k = 2` Region III Twisted-Weil Tail Bound:**
For every `1 ≤ K₀ ≤ K`, the dyadic tail `T2 K - T2 K₀` over `c ∈ [2^{K₀}, 2^K)` satisfies an
explicit `O((2^{K₀})^{-1/4})` unconditional Weil Kloosterman bound (ZERO residual hypotheses). -/
theorem gamma1_weight2_region3_tail_bound {m_pet P : ℕ} (hm_pet : 1 ≤ m_pet) (hP : 1 ≤ P)
    {S : Finset ℕ} (hS : S ⊆ Finset.Ico P (2 * P))
    {Qset : Finset ℕ} (hQset : ∀ q ∈ Qset, 1 ≤ q) (m_chi : ℕ) (W α : ℕ → ℂ)
    {K₀ K : ℕ} (hK₀ : 1 ≤ K₀) (hK : K₀ ≤ K) :
    let Jker : ℕ → ℕ → ℂ := fun q' p =>
      Complex.besselJ ((1 : ℕ) : ℂ) ((4 * π * Real.sqrt ((m_pet * p : ℕ) : ℝ) / (q' : ℝ) : ℝ) : ℂ)
    let T2 : ℕ → ℂ := fun N =>
      2 * π * Complex.I ^ (-(2 : ℤ)) *
        ∑ q ∈ Qset, W q * ∑ χ ∈ primParityChars q 2, χ (m_chi : ZMod q) *
          ∑ q' ∈ (Finset.Ico 1 (2 ^ N)).filter (fun q' => q ∣ q'),
            ∑ p ∈ S, α p * (kloostermanSumChi q χ (m_pet : ℤ) (p : ℤ) q' / (q' : ℂ)) * Jker q' p
    let Qmax : ℕ := Qset.sup id
    ‖T2 K - T2 K₀‖ ≤
      (32 * π ^ 2 * 729 * Real.sqrt 2) *
        (((Qmax : ℝ) ^ 4 * (m_pet : ℝ) ^ 2 * (P : ℝ)) * (((2 ^ K₀ : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)))) *
        Real.sqrt ((m_pet * P : ℕ) : ℝ) *
        Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2) * Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2) := by
  dsimp only
  set Qmax : ℕ := Qset.sup id
  let Jker : ℕ → ℕ → ℂ := fun q' p =>
    Complex.besselJ ((1 : ℕ) : ℂ) ((4 * π * Real.sqrt ((m_pet * p : ℕ) : ℝ) / (q' : ℝ) : ℝ) : ℂ)
  have h2K_le : 2 ^ K₀ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
  have h1_le : 1 ≤ 2 ^ K₀ := Nat.one_le_two_pow
  have hsub_ico : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q),
      (∑ q' ∈ (Finset.Ico 1 (2 ^ K)).filter (fun q' => q ∣ q'),
          ∑ p ∈ S, α p * (kloostermanSumChi q χ (m_pet : ℤ) (p : ℤ) q' / (q' : ℂ)) * Jker q' p) -
        (∑ q' ∈ (Finset.Ico 1 (2 ^ K₀)).filter (fun q' => q ∣ q'),
          ∑ p ∈ S, α p * (kloostermanSumChi q χ (m_pet : ℤ) (p : ℤ) q' / (q' : ℂ)) * Jker q' p) =
      ∑ q' ∈ (Finset.Ico (2 ^ K₀) (2 ^ K)).filter (fun q' => q ∣ q'),
        ∑ p ∈ S, α p * (kloostermanSumChi q χ (m_pet : ℤ) (p : ℤ) q' / (q' : ℂ)) * Jker q' p := by
    intro q χ
    have hunion : (Finset.Ico 1 (2 ^ K)).filter (fun q' => q ∣ q') =
        (Finset.Ico 1 (2 ^ K₀)).filter (fun q' => q ∣ q') ∪
        (Finset.Ico (2 ^ K₀) (2 ^ K)).filter (fun q' => q ∣ q') := by
      ext c; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint ((Finset.Ico 1 (2 ^ K₀)).filter (fun q' => q ∣ q'))
        ((Finset.Ico (2 ^ K₀) (2 ^ K)).filter (fun q' => q ∣ q')) :=
      Finset.disjoint_left.mpr fun c hc1 hc2 => by
        have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hc1).1
        have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp hc2).1
        omega
    rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
  have hdiff :
      2 * π * Complex.I ^ (-(2 : ℤ)) *
        (∑ q ∈ Qset, W q * ∑ χ ∈ primParityChars q 2, χ (m_chi : ZMod q) *
          ∑ q' ∈ (Finset.Ico 1 (2 ^ K)).filter (fun q' => q ∣ q'),
            ∑ p ∈ S, α p * (kloostermanSumChi q χ (m_pet : ℤ) (p : ℤ) q' / (q' : ℂ)) * Jker q' p) -
      2 * π * Complex.I ^ (-(2 : ℤ)) *
        (∑ q ∈ Qset, W q * ∑ χ ∈ primParityChars q 2, χ (m_chi : ZMod q) *
          ∑ q' ∈ (Finset.Ico 1 (2 ^ K₀)).filter (fun q' => q ∣ q'),
            ∑ p ∈ S, α p * (kloostermanSumChi q χ (m_pet : ℤ) (p : ℤ) q' / (q' : ℂ)) * Jker q' p) =
      2 * π * Complex.I ^ (-(2 : ℤ)) *
        ∑ q ∈ Qset, W q * ∑ χ ∈ primParityChars q 2, χ (m_chi : ZMod q) *
          ∑ q' ∈ (Finset.Ico (2 ^ K₀) (2 ^ K)).filter (fun q' => q ∣ q'),
            ∑ p ∈ S, α p * (kloostermanSumChi q χ (m_pet : ℤ) (p : ℤ) q' / (q' : ℂ)) * Jker q' p := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun q _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun χ _ => ?_
    rw [← mul_sub, hsub_ico]
  rw [hdiff, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, norm_zpow, Complex.norm_I, one_zpow, mul_one]
  -- Pointwise Weil + divisor + small-arg Bessel bound on each `(q, χ, q', p)` term.
  have hterm_bd : ∀ q ∈ Qset, ∀ (χ : DirichletCharacter ℂ q), ∀ q' ∈ (Finset.Ico (2 ^ K₀) (2 ^ K)).filter (fun c => q ∣ c),
      ∀ p ∈ S,
        ‖α p * (kloostermanSumChi q χ (m_pet : ℤ) (p : ℤ) q' / (q' : ℂ)) * Jker q' p‖ ≤
          (2 * π * 729 * Real.sqrt 2 * ((Qmax : ℝ) ^ 2 * (m_pet : ℝ) ^ 2 * Real.sqrt ((m_pet * P : ℕ) : ℝ))) *
            (‖α p‖ * ((q' : ℝ) ^ (-(5 / 4 : ℝ)))) := fun q hq χ q' hq' p hp => by
    have hq1 : 1 ≤ q := hQset q hq
    have hq_le : q ≤ Qmax := Finset.le_sup (f := id) hq
    let _ : NeZero q := ⟨by omega⟩
    have hq'_mem := Finset.mem_filter.mp hq'
    have hq'_pos : 0 < q' := by have := (Finset.mem_Ico.mp hq'_mem.1).1; omega
    have hq'R_pos : (0 : ℝ) < (q' : ℝ) := Nat.cast_pos.mpr hq'_pos
    have hW := weil_kloostermanChi_bound_unconditional χ (m := m_pet) hm_pet (p : ℤ) hq'_pos.ne' hq'_mem.2
    have htau := card_divisors_le_rpow_quarter hq'_pos.ne'
    have hS_bd : ‖kloostermanSumChi q χ (m_pet : ℤ) (p : ℤ) q' / (q' : ℂ)‖ ≤
        729 * (Qmax : ℝ) ^ 2 * (m_pet : ℝ) ^ 2 * (q' : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [norm_div, Complex.norm_natCast]
      have hqR_le : (q : ℝ) ^ 2 ≤ (Qmax : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hq_le) 2
      have hrpow_q' : (q' : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (q' : ℝ) / (q' : ℝ) = (q' : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hq'R_pos,
          ← Real.rpow_add hq'R_pos]
        congr 1; norm_num
      calc ‖kloostermanSumChi q χ (m_pet : ℤ) (p : ℤ) q'‖ / (q' : ℝ)
          ≤ ((q : ℝ) ^ 2 * (m_pet : ℝ) ^ 2 * ((Nat.divisors q').card : ℝ) * Real.sqrt (q' : ℝ)) / (q' : ℝ) :=
            div_le_div_of_nonneg_right hW hq'R_pos.le
        _ ≤ ((Qmax : ℝ) ^ 2 * (m_pet : ℝ) ^ 2 * (729 * (q' : ℝ) ^ (1 / 4 : ℝ)) * Real.sqrt (q' : ℝ)) / (q' : ℝ) := by
            gcongr
        _ = 729 * (Qmax : ℝ) ^ 2 * (m_pet : ℝ) ^ 2 * ((q' : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (q' : ℝ) / (q' : ℝ)) := by ring
        _ = _ := by rw [hrpow_q']
    have hJ_bd : ‖Jker q' p‖ ≤ 2 * π * Real.sqrt 2 * Real.sqrt ((m_pet * P : ℕ) : ℝ) * (q' : ℝ)⁻¹ := by
      have hJ := norm_besselJ_ofReal_le_pow 1 (4 * π * Real.sqrt ((m_pet * p : ℕ) : ℝ) / (q' : ℝ))
      simp only [abs_of_nonneg (by positivity : 0 ≤ 4 * π * Real.sqrt ((m_pet * p : ℕ) : ℝ) / (q' : ℝ)),
        Nat.factorial_one, Nat.cast_one, pow_one, div_one] at hJ
      have hp_le : p ≤ 2 * P := (Finset.mem_Ico.mp (hS hp)).2.le
      have hsq_le : Real.sqrt ((m_pet * p : ℕ) : ℝ) ≤ Real.sqrt 2 * Real.sqrt ((m_pet * P : ℕ) : ℝ) := by
        rw [← Real.sqrt_mul (by norm_num)]
        exact Real.sqrt_le_sqrt (by exact_mod_cast (by nlinarith : m_pet * p ≤ 2 * (m_pet * P)))
      calc ‖Jker q' p‖
          ≤ 4 * π * Real.sqrt ((m_pet * p : ℕ) : ℝ) / (q' : ℝ) / 2 := by simpa [Jker] using hJ
        _ = 2 * π * Real.sqrt ((m_pet * p : ℕ) : ℝ) * (q' : ℝ)⁻¹ := by ring
        _ ≤ 2 * π * (Real.sqrt 2 * Real.sqrt ((m_pet * P : ℕ) : ℝ)) * (q' : ℝ)⁻¹ := by gcongr
        _ = _ := by ring
    have hrpow54 : (q' : ℝ) ^ (-(1 / 4 : ℝ)) * (q' : ℝ)⁻¹ = (q' : ℝ) ^ (-(5 / 4 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hq'R_pos]; congr 1; norm_num
    rw [norm_mul, norm_mul]
    calc ‖α p‖ * ‖kloostermanSumChi q χ (m_pet : ℤ) (p : ℤ) q' / (q' : ℂ)‖ * ‖Jker q' p‖
        ≤ ‖α p‖ * (729 * (Qmax : ℝ) ^ 2 * (m_pet : ℝ) ^ 2 * (q' : ℝ) ^ (-(1 / 4 : ℝ))) *
            (2 * π * Real.sqrt 2 * Real.sqrt ((m_pet * P : ℕ) : ℝ) * (q' : ℝ)⁻¹) := by
          gcongr
      _ = (2 * π * 729 * Real.sqrt 2 * ((Qmax : ℝ) ^ 2 * (m_pet : ℝ) ^ 2 * Real.sqrt ((m_pet * P : ℕ) : ℝ))) *
            (‖α p‖ * ((q' : ℝ) ^ (-(1 / 4 : ℝ)) * (q' : ℝ)⁻¹)) := by ring
      _ = _ := by rw [hrpow54]
  -- Sum over `p ∈ S`, `q' ∈ Ico (2^K₀) (2^K)`, `χ ∈ primParityChars q 2`, and `q ∈ Qset`.
  have hQcard : (Qset.card : ℝ) ≤ (Qmax : ℝ) := by
    have hsub : Qset ⊆ Finset.Icc 1 Qmax := fun q hq =>
      Finset.mem_Icc.mpr ⟨hQset q hq, Finset.le_sup (f := id) hq⟩
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Icc, show Qmax + 1 - 1 = Qmax by omega] at hc
    exact_mod_cast hc
  have hScard : (S.card : ℝ) ≤ (P : ℝ) := by
    have hc := Finset.card_le_card hS
    rw [Nat.card_Ico, show 2 * P - P = P by omega] at hc
    exact_mod_cast hc
  have hsum_alpha : ∑ p ∈ S, ‖α p‖ ≤ Real.sqrt (P : ℝ) * Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2) :=
    (sum_norm_le_sqrt_card_mul_l2 S α).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hScard) (Real.sqrt_nonneg _))
  have hsum_W : ∑ q ∈ Qset, ‖W q‖ ≤ Real.sqrt (Qmax : ℝ) * Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2) :=
    (sum_norm_le_sqrt_card_mul_l2 Qset W).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hQcard) (Real.sqrt_nonneg _))
  have htail_q' := sum_Ico_rpow_neg_five_quarters_le hK₀ hK
  have hinner_bd : ∀ q ∈ Qset,
      ‖W q * ∑ χ ∈ primParityChars q 2, χ (m_chi : ZMod q) *
          ∑ q' ∈ (Finset.Ico (2 ^ K₀) (2 ^ K)).filter (fun q' => q ∣ q'),
            ∑ p ∈ S, α p * (kloostermanSumChi q χ (m_pet : ℤ) (p : ℤ) q' / (q' : ℂ)) * Jker q' p‖ ≤
        ‖W q‖ * (Qmax : ℝ) *
          ((2 * π * 729 * Real.sqrt 2 * ((Qmax : ℝ) ^ 2 * (m_pet : ℝ) ^ 2 * Real.sqrt ((m_pet * P : ℕ) : ℝ))) *
            ((Real.sqrt (P : ℝ) * Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2)) *
              (8 * (((2 ^ K₀ : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)))))) := fun q hq => by
    have hq1 : 1 ≤ q := hQset q hq
    have hq_le : q ≤ Qmax := Finset.le_sup (f := id) hq
    let _ : NeZero q := ⟨by omega⟩
    have hχcard : ((primParityChars q 2).card : ℝ) ≤ (Qmax : ℝ) := by
      have hc : (primParityChars q 2).card ≤ q := (primParityCount_le_totient q 2).trans (Nat.totient_le q)
      exact_mod_cast hc.trans hq_le
    rw [norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_sum_le _ _).trans ?_
    have hχ_term : ∀ χ ∈ primParityChars q 2,
        ‖χ (m_chi : ZMod q) *
            ∑ q' ∈ (Finset.Ico (2 ^ K₀) (2 ^ K)).filter (fun q' => q ∣ q'),
              ∑ p ∈ S, α p * (kloostermanSumChi q χ (m_pet : ℤ) (p : ℤ) q' / (q' : ℂ)) * Jker q' p‖ ≤
          (2 * π * 729 * Real.sqrt 2 * ((Qmax : ℝ) ^ 2 * (m_pet : ℝ) ^ 2 * Real.sqrt ((m_pet * P : ℕ) : ℝ))) *
            ((Real.sqrt (P : ℝ) * Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2)) *
              (8 * (((2 ^ K₀ : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))))) := fun χ _ => by
      rw [norm_mul]
      calc ‖χ (m_chi : ZMod q)‖ * ‖∑ q' ∈ (Finset.Ico (2 ^ K₀) (2 ^ K)).filter (fun q' => q ∣ q'), _‖
          ≤ 1 * ∑ q' ∈ (Finset.Ico (2 ^ K₀) (2 ^ K)).filter (fun q' => q ∣ q'),
              ∑ p ∈ S, ‖α p * (kloostermanSumChi q χ (m_pet : ℤ) (p : ℤ) q' / (q' : ℂ)) * Jker q' p‖ :=
            mul_le_mul (χ.norm_le_one _)
              ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _))
              (norm_nonneg _) zero_le_one
        _ ≤ ∑ q' ∈ (Finset.Ico (2 ^ K₀) (2 ^ K)).filter (fun q' => q ∣ q'),
              ∑ p ∈ S, (2 * π * 729 * Real.sqrt 2 * ((Qmax : ℝ) ^ 2 * (m_pet : ℝ) ^ 2 * Real.sqrt ((m_pet * P : ℕ) : ℝ))) *
                (‖α p‖ * ((q' : ℝ) ^ (-(5 / 4 : ℝ)))) := by
            rw [one_mul]
            exact Finset.sum_le_sum fun q' hq' => Finset.sum_le_sum fun p hp => hterm_bd q hq χ q' hq' p hp
        _ = (2 * π * 729 * Real.sqrt 2 * ((Qmax : ℝ) ^ 2 * (m_pet : ℝ) ^ 2 * Real.sqrt ((m_pet * P : ℕ) : ℝ))) *
              ((∑ p ∈ S, ‖α p‖) * ∑ q' ∈ (Finset.Ico (2 ^ K₀) (2 ^ K)).filter (fun q' => q ∣ q'),
                ((q' : ℝ) ^ (-(5 / 4 : ℝ)))) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.mul_sum]
        _ ≤ (2 * π * 729 * Real.sqrt 2 * ((Qmax : ℝ) ^ 2 * (m_pet : ℝ) ^ 2 * Real.sqrt ((m_pet * P : ℕ) : ℝ))) *
              ((Real.sqrt (P : ℝ) * Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2)) *
                (8 * (((2 ^ K₀ : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))))) := by
            have hsub_q' : ∑ q' ∈ (Finset.Ico (2 ^ K₀ : ℕ) (2 ^ K : ℕ)).filter (fun q' => q ∣ q'),
                  ((q' : ℝ) ^ (-(5 / 4 : ℝ))) ≤
                ∑ q' ∈ Finset.Ico (2 ^ K₀ : ℕ) (2 ^ K : ℕ), ((q' : ℝ) ^ (-(5 / 4 : ℝ))) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
            have hq'_bd := hsub_q'.trans htail_q'
            gcongr
    calc ∑ χ ∈ primParityChars q 2, _ ≤ ∑ _χ ∈ primParityChars q 2, _ := Finset.sum_le_sum hχ_term
      _ = ((primParityChars q 2).card : ℝ) * _ := by simp
      _ ≤ (Qmax : ℝ) * _ := mul_le_mul_of_nonneg_right hχcard (by positivity)
  have hQ_pow : Real.sqrt (Qmax : ℝ) * (Qmax : ℝ) ^ 3 ≤ (Qmax : ℝ) ^ 4 := by
    by_cases hQ0 : Qmax = 0
    · simp [hQ0]
    · have hQ1 : (1 : ℝ) ≤ (Qmax : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hQ0)
      have hsq : Real.sqrt (Qmax : ℝ) ≤ (Qmax : ℝ) := by
        rw [Real.sqrt_le_left (by linarith)]; nlinarith
      nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ (Qmax : ℝ)) 3]
  have hP_sq : Real.sqrt (P : ℝ) ≤ (P : ℝ) := by
    have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hsum_all :
      ‖∑ q ∈ Qset, W q * ∑ χ ∈ primParityChars q 2, χ (m_chi : ZMod q) *
          ∑ q' ∈ (Finset.Ico (2 ^ K₀) (2 ^ K)).filter (fun q' => q ∣ q'),
            ∑ p ∈ S, α p * (kloostermanSumChi q χ (m_pet : ℤ) (p : ℤ) q' / (q' : ℂ)) * Jker q' p‖ ≤
        (16 * π * 729 * Real.sqrt 2) *
          (((Qmax : ℝ) ^ 4 * (m_pet : ℝ) ^ 2 * (P : ℝ)) * (((2 ^ K₀ : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)))) *
          Real.sqrt ((m_pet * P : ℕ) : ℝ) *
          Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2) * Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2) := by
    calc _ ≤ ∑ q ∈ Qset, _ := (norm_sum_le _ _).trans (Finset.sum_le_sum hinner_bd)
      _ = (∑ q ∈ Qset, ‖W q‖) * ((Qmax : ℝ) *
            ((2 * π * 729 * Real.sqrt 2 * ((Qmax : ℝ) ^ 2 * (m_pet : ℝ) ^ 2 * Real.sqrt ((m_pet * P : ℕ) : ℝ))) *
              ((Real.sqrt (P : ℝ) * Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2)) *
                (8 * (((2 ^ K₀ : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))))))) := by
          simp_rw [mul_assoc]; rw [← Finset.sum_mul]
      _ ≤ (Real.sqrt (Qmax : ℝ) * Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2)) * ((Qmax : ℝ) *
            ((2 * π * 729 * Real.sqrt 2 * ((Qmax : ℝ) ^ 2 * (m_pet : ℝ) ^ 2 * Real.sqrt ((m_pet * P : ℕ) : ℝ))) *
              ((Real.sqrt (P : ℝ) * Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2)) *
                (8 * (((2 ^ K₀ : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))))))) := by
          exact mul_le_mul_of_nonneg_right hsum_W (by positivity)
      _ = (16 * π * 729 * Real.sqrt 2) *
            (((Real.sqrt (Qmax : ℝ) * (Qmax : ℝ) ^ 3) * (m_pet : ℝ) ^ 2 * Real.sqrt (P : ℝ)) *
              (((2 ^ K₀ : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)))) *
            Real.sqrt ((m_pet * P : ℕ) : ℝ) *
            Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2) * Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2) := by ring
      _ ≤ _ := by gcongr
  calc 2 * π * _ ≤ 2 * π * _ := mul_le_mul_of_nonneg_left hsum_all (by positivity)
    _ = _ := by ring

/-! ## 3. Master Unconditional Weight `k = 2` Family Off-Diagonal ALS Bound (Zero Hypotheses!) -/

private lemma one_le_gamma1OffDiagConst_two : (1 : ℝ) ≤ gamma1OffDiagConst 2 := by
  unfold gamma1OffDiagConst besselRegion2Const
  have h1 : 0 < besselMellinL1Const 2 := besselMellinL1Const_pos 2
  have h2 : (1 : ℝ) ≤ Real.sqrt 117 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h3 : (1 : ℝ) ≤ Real.exp (8 * π ^ 2) := Real.one_le_exp (by positivity)
  have h4 : (2 : ℝ) ≤ π := Real.two_le_pi
  have h5 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hB : (1 : ℝ) ≤ Real.sqrt 117 * ((2 * π * Real.sqrt 2) ^ (2 - 1) / ((2 - 1).factorial : ℝ)) *
      Real.exp (8 * π ^ 2) := by
    simp only [Nat.reduceSub, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    have h2pi : (4 : ℝ) ≤ 2 * π * Real.sqrt 2 := by nlinarith
    nlinarith [mul_le_mul h2 h2pi (by norm_num) (by positivity)]
  have hposA : 0 ≤ besselMellinL1Const 2 * Real.sqrt 234 := by positivity
  have h2B : (2 : ℝ) ≤ 2 * Real.sqrt 2 *
      (Real.sqrt 117 * ((2 * π * Real.sqrt 2) ^ (2 - 1) / ((2 - 1).factorial : ℝ)) * Real.exp (8 * π ^ 2)) := by
    nlinarith
  have hsum : (2 : ℝ) ≤ besselMellinL1Const 2 * Real.sqrt 234 +
      2 * Real.sqrt 2 *
        (Real.sqrt 117 * ((2 * π * Real.sqrt 2) ^ (2 - 1) / ((2 - 1).factorial : ℝ)) * Real.exp (8 * π ^ 2)) := by
    linarith
  nlinarith

private lemma region3_const_le_one :
    (32 * π ^ 2 * 729 * Real.sqrt 2) * ((2 : ℝ) ^ 20)⁻¹ ≤ 1 := by
  have hpi_le : π < 4 := Real.pi_lt_four
  have hsq2_le : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hpi2 : π ^ 2 ≤ 16 := by nlinarith [Real.pi_pos]
  have hprod : 32 * π ^ 2 * 729 * Real.sqrt 2 ≤ 32 * 16 * 729 * 2 := by
    have h1 : 32 * π ^ 2 * 729 ≤ 32 * 16 * 729 := by linarith
    nlinarith [Real.sqrt_nonneg 2]
  have hconst : (32 * 16 * 729 * 2 : ℝ) * ((2 : ℝ) ^ 20)⁻¹ ≤ 1 := by norm_num
  exact (mul_le_mul_of_nonneg_right hprod (by positivity)).trans hconst

/-- **MASTER UNCONDITIONAL WEIGHT `k = 2` FAMILY OFF-DIAGONAL ALS BOUND (ZERO `Weight2Gamma1PeterssonInput`,
ZERO `WeilKloostermanPrimeInput`):**
Matches `LibGL2Gamma1.gamma1_family_offdiag_als_bound` at `k = 2` by balancing Regions I–II
(`gamma1_weight2_cutoff_als_bound_unconditional`) at cutoff `K₀ = 4 · clog₂(Q_max⁴ m_pet² P + 1) + 80`
against the unconditional Region III Weil tail (`gamma1_weight2_region3_tail_bound`)! -/
theorem gamma1_weight2_family_offdiag_als_bound_unconditional {m_pet P : ℕ} (hm_pet : 1 ≤ m_pet)
    (hP : 1 ≤ P) {S : Finset ℕ} (hS : S ⊆ Finset.Ico P (2 * P)) (hS_ne : ∀ p ∈ S, m_pet ≠ p)
    {Qset : Finset ℕ} (hQset : ∀ q ∈ Qset, 1 ≤ q) (m_chi : ℕ) (W α : ℕ → ℂ)
    (B : Gamma1CuspBasis 2 Qset) :
    ‖gamma1FamilySum B W m_chi (fun q _ χ i =>
        conj (normHeckeCoeffGamma1 (B.b q χ i).1 m_pet) *
          ∑ p ∈ S, α p * normHeckeCoeffGamma1 (B.b q χ i).1 p)‖ ≤
      gamma1OffDiagConst 2 *
        (((4 * Nat.clog 2 ((Qset.sup id) ^ 4 * m_pet ^ 2 * P + 1) + 81 : ℕ) : ℝ)) *
        Real.sqrt ((m_pet * P : ℕ) : ℝ) *
        Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2) * Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2) := by
  let Qmax : ℕ := Qset.sup id
  let N₀ : ℕ := Qmax ^ 4 * m_pet ^ 2 * P + 1
  let K₀ : ℕ := 4 * Nat.clog 2 N₀ + 80
  have hK₀_ge1 : 1 ≤ K₀ := by omega
  have hcut := gamma1_weight2_cutoff_als_bound_unconditional hm_pet hP hS hS_ne hQset m_chi W α B
  set T2 : ℕ → ℂ := fun K =>
    2 * π * Complex.I ^ (-(2 : ℤ)) *
      ∑ q ∈ Qset, W q * ∑ χ ∈ primParityChars q 2, χ (m_chi : ZMod q) *
        ∑ q' ∈ (Finset.Ico 1 (2 ^ K)).filter (fun q' => q ∣ q'),
          ∑ p ∈ S, α p * (kloostermanSumChi q χ (m_pet : ℤ) (p : ℤ) q' / (q' : ℂ)) *
            Complex.besselJ ((1 : ℕ) : ℂ) ((4 * π * Real.sqrt ((m_pet * p : ℕ) : ℝ) / (q' : ℝ) : ℝ) : ℂ)
  -- At cutoff `K₀`, the Region III tail factor is `≤ 1 ≤ gamma1OffDiagConst 2`.
  have htail_const :
      (32 * π ^ 2 * 729 * Real.sqrt 2) *
        (((Qmax : ℝ) ^ 4 * (m_pet : ℝ) ^ 2 * (P : ℝ)) * (((2 ^ K₀ : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)))) ≤
      gamma1OffDiagConst 2 := by
    have hN₀_le : N₀ ≤ 2 ^ (Nat.clog 2 N₀) := Nat.le_pow_clog (by norm_num : 1 < 2) N₀
    have h2K₀_ge : (2 ^ 20 * N₀ : ℕ) ^ 4 ≤ 2 ^ K₀ := by
      have h1 : (2 ^ 20 * N₀ : ℕ) ^ 4 ≤ (2 ^ 20 * 2 ^ (Nat.clog 2 N₀)) ^ 4 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hN₀_le) 4
      have h2 : (2 ^ 20 * 2 ^ (Nat.clog 2 N₀)) ^ 4 = 2 ^ K₀ := by
        dsimp only [K₀]; rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
      exact h1.trans_eq h2
    have hN₀_pos : (0 : ℝ) < (2 ^ 20 * N₀ : ℕ) := Nat.cast_pos.mpr (by positivity)
    have hrpow_le : (((2 ^ K₀ : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) ≤ ((2 ^ 20 * N₀ : ℕ) : ℝ)⁻¹ := by
      have h1 : (((2 ^ K₀ : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) ≤ ((((2 ^ 20 * N₀ : ℕ) ^ 4 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast h2K₀_ge) (by norm_num)
      have h2 : ((((2 ^ 20 * N₀ : ℕ) ^ 4 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) = ((2 ^ 20 * N₀ : ℕ) : ℝ)⁻¹ := by
        rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hN₀_pos.le,
          show ((4 : ℕ) : ℝ) * -(1 / 4 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
      exact h1.trans_eq h2
    have hQ_le_N₀ : (Qmax : ℝ) ^ 4 * (m_pet : ℝ) ^ 2 * (P : ℝ) ≤ (N₀ : ℝ) := by
      have : Qmax ^ 4 * m_pet ^ 2 * P ≤ N₀ := by dsimp only [N₀]; omega
      exact_mod_cast this
    have hN₀R_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr (by dsimp only [N₀]; omega)
    have hratio : ((Qmax : ℝ) ^ 4 * (m_pet : ℝ) ^ 2 * (P : ℝ)) * (((2 ^ K₀ : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) ≤
        ((2 : ℝ) ^ 20)⁻¹ := by
      calc _ ≤ (N₀ : ℝ) * ((2 ^ 20 * N₀ : ℕ) : ℝ)⁻¹ :=
            mul_le_mul hQ_le_N₀ hrpow_le (Real.rpow_nonneg (Nat.cast_nonneg _) _) hN₀R_pos.le
        _ = (N₀ : ℝ) * ((N₀ : ℝ)⁻¹ * ((2 : ℝ) ^ 20)⁻¹) := by
            rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_inv, mul_comm ((2 : ℝ) ^ 20)⁻¹]
        _ = ((2 : ℝ) ^ 20)⁻¹ := by rw [← mul_assoc, mul_inv_cancel₀ hN₀R_pos.ne', one_mul]
    exact ((mul_le_mul_of_nonneg_left hratio (by positivity)).trans region3_const_le_one).trans
      one_le_gamma1OffDiagConst_two
  have hT_ev : ∀ᶠ K : ℕ in atTop,
      ‖T2 K‖ ≤ gamma1OffDiagConst 2 * ((K₀ + 1 : ℕ) : ℝ) * Real.sqrt ((m_pet * P : ℕ) : ℝ) *
        Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2) * Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2) := by
    filter_upwards [Filter.eventually_ge_atTop K₀] with K hK
    have h1 := hcut.2 K₀
    have h2 := gamma1_weight2_region3_tail_bound hm_pet hP hS hQset m_chi W α hK₀_ge1 hK
    have h2' : ‖T2 K - T2 K₀‖ ≤ gamma1OffDiagConst 2 * Real.sqrt ((m_pet * P : ℕ) : ℝ) *
        Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2) * Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2) := by
      have h := mul_le_mul_of_nonneg_right htail_const
        (show 0 ≤ Real.sqrt ((m_pet * P : ℕ) : ℝ) * Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2) *
          Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2) by positivity)
      calc ‖T2 K - T2 K₀‖ ≤ _ := h2
        _ = ((32 * π ^ 2 * 729 * Real.sqrt 2) *
              (((Qmax : ℝ) ^ 4 * (m_pet : ℝ) ^ 2 * (P : ℝ)) * (((2 ^ K₀ : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))))) *
            (Real.sqrt ((m_pet * P : ℕ) : ℝ) * Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2) *
              Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2)) := by ring
        _ ≤ _ := h
        _ = _ := by ring
    have htri : ‖T2 K‖ ≤ ‖T2 K₀‖ + ‖T2 K - T2 K₀‖ := by
      have := norm_add_le (T2 K₀) (T2 K - T2 K₀); simpa using this
    calc ‖T2 K‖ ≤ ‖T2 K₀‖ + ‖T2 K - T2 K₀‖ := htri
      _ ≤ gamma1OffDiagConst 2 * (K₀ : ℝ) * Real.sqrt ((m_pet * P : ℕ) : ℝ) *
            Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2) * Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2) +
          gamma1OffDiagConst 2 * Real.sqrt ((m_pet * P : ℕ) : ℝ) *
            Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2) * Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2) := add_le_add h1 h2'
      _ = _ := by push_cast; ring
  have hlim := le_of_tendsto hcut.1.norm hT_ev
  simpa only [K₀, N₀, Qmax, show 4 * Nat.clog 2 ((Qset.sup id) ^ 4 * m_pet ^ 2 * P + 1) + 80 + 1 =
    4 * Nat.clog 2 ((Qset.sup id) ^ 4 * m_pet ^ 2 * P + 1) + 81 by omega] using hlim

/-- **Unconditional Weight `k = 2` Dyadic Prime Off-Diagonal Decay (ZERO `Weight2Gamma1PeterssonInput`,
ZERO `WeilKloostermanPrimeInput`):**
Direct `k = 2` analogue of `LibGL2Gamma1.gamma1_dyadic_prime_offdiag_bound` with exact
`Q^{-3/2} √(m_pet P) · O(log(Q m_pet P))` saving! -/
theorem gamma1_weight2_dyadic_prime_offdiag_bound_unconditional {m_pet Q P : ℕ} (hm_pet : 1 ≤ m_pet)
    (hQ : 1 ≤ Q) (hP : 1 ≤ P) {S : Finset ℕ} (hS : S ⊆ Finset.Ico P (2 * P))
    (hS_ne : ∀ p ∈ S, m_pet ≠ p) {Qset : Finset ℕ} (hQsub : Qset ⊆ Finset.Ico Q (2 * Q))
    {C_W C_α : ℝ} (hCW : 0 ≤ C_W) (hCα : 0 ≤ C_α) (m_chi : ℕ) (W α : ℕ → ℂ)
    (hW_bd : ∀ q ∈ Qset, ‖W q‖ ≤ C_W / (Q : ℝ) ^ 2)
    (hα_bd : ∀ p ∈ S, ‖α p‖ ≤ C_α / Real.sqrt (P : ℝ))
    (B : Gamma1CuspBasis 2 Qset) :
    ‖gamma1FamilySum B W m_chi (fun q _ χ i =>
        conj (normHeckeCoeffGamma1 (B.b q χ i).1 m_pet) *
          ∑ p ∈ S, α p * normHeckeCoeffGamma1 (B.b q χ i).1 p)‖ ≤
      gamma1OffDiagConst 2 * C_W * C_α *
        (((4 * Nat.clog 2 ((2 * Q) ^ 4 * m_pet ^ 2 * P + 1) + 81 : ℕ) : ℝ)) *
        Real.sqrt ((m_pet * P : ℕ) : ℝ) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hQset : ∀ q ∈ Qset, 1 ≤ q := fun q hq => by have := (Finset.mem_Ico.mp (hQsub hq)).1; omega
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by omega)
  have hScard : (S.card : ℝ) ≤ (P : ℝ) := by
    have hc := Finset.card_le_card hS
    rw [Nat.card_Ico, show 2 * P - P = P by omega] at hc; exact_mod_cast hc
  have hW_l2 := sqrt_sum_weight_le hQ hQsub hCW W hW_bd
  have hα_l2 : Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2) ≤ C_α := by
    have hsum : ∑ p ∈ S, ‖α p‖ ^ 2 ≤ C_α ^ 2 := by
      calc ∑ p ∈ S, ‖α p‖ ^ 2 ≤ ∑ _p ∈ S, (C_α / Real.sqrt (P : ℝ)) ^ 2 :=
            Finset.sum_le_sum fun p hp => pow_le_pow_left₀ (norm_nonneg _) (hα_bd p hp) 2
        _ = (S.card : ℝ) * (C_α ^ 2 / (P : ℝ)) := by
            simp only [Finset.sum_const, nsmul_eq_mul, div_pow, Real.sq_sqrt hP_pos.le]
        _ ≤ (P : ℝ) * (C_α ^ 2 / (P : ℝ)) := mul_le_mul_of_nonneg_right hScard (by positivity)
        _ = C_α ^ 2 := mul_div_cancel₀ _ hP_pos.ne'
    exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq hCα)
  have hQmax_le : Qset.sup id ≤ 2 * Q := Finset.sup_le fun q hq => (Finset.mem_Ico.mp (hQsub hq)).2.le
  have hclog_le : Nat.clog 2 ((Qset.sup id) ^ 4 * m_pet ^ 2 * P + 1) ≤
      Nat.clog 2 ((2 * Q) ^ 4 * m_pet ^ 2 * P + 1) :=
    Nat.clog_mono_right 2 (Nat.add_le_add_right
      (Nat.mul_le_mul_right P (Nat.mul_le_mul_right (m_pet ^ 2) (Nat.pow_le_pow_left hQmax_le 4))) 1)
  have hlogR : (((4 * Nat.clog 2 ((Qset.sup id) ^ 4 * m_pet ^ 2 * P + 1) + 81 : ℕ) : ℝ)) ≤
      (((4 * Nat.clog 2 ((2 * Q) ^ 4 * m_pet ^ 2 * P + 1) + 81 : ℕ) : ℝ)) := by
    exact_mod_cast (by omega : 4 * Nat.clog 2 ((Qset.sup id) ^ 4 * m_pet ^ 2 * P + 1) + 81 ≤
      4 * Nat.clog 2 ((2 * Q) ^ 4 * m_pet ^ 2 * P + 1) + 81)
  have hals := gamma1_weight2_family_offdiag_als_bound_unconditional hm_pet hP hS hS_ne hQset m_chi W α B
  have hposC : 0 < gamma1OffDiagConst 2 := gamma1OffDiagConst_pos 2
  calc _ ≤ gamma1OffDiagConst 2 *
          (((4 * Nat.clog 2 ((Qset.sup id) ^ 4 * m_pet ^ 2 * P + 1) + 81 : ℕ) : ℝ)) *
          Real.sqrt ((m_pet * P : ℕ) : ℝ) *
          Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2) * Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2) := hals
    _ ≤ gamma1OffDiagConst 2 *
          (((4 * Nat.clog 2 ((2 * Q) ^ 4 * m_pet ^ 2 * P + 1) + 81 : ℕ) : ℝ)) *
          Real.sqrt ((m_pet * P : ℕ) : ℝ) *
          (C_W * (Q : ℝ) ^ (-(3 / 2 : ℝ))) * C_α := by gcongr
    _ = _ := by ring

/-! ## 4. Concrete Non-Vacuity Witness (`Qset = {5}` with `legendreChar5 ∈ primParityChars 5 2`) -/

/-- Concrete non-vacuity witness (`non-vacuity witness check`): unconditional weight-`2`
family off-diagonal ALS bound + Region III coprime Weil + `r^{-3/2}` tail on genuinely nonempty
`Qset = {5}` (`legendreChar5 ∈ primParityChars 5 2`), with ZERO `Weight2Gamma1PeterssonInput`
and ZERO `WeilKloostermanPrimeInput` hypotheses! -/
example (B5 : Gamma1CuspBasis 2 {5}) :
    legendreChar5 ∈ primParityChars 5 2 ∧
    ‖gamma1FamilySum B5 (fun _ => (1 : ℂ)) 1 (fun q _ χ i =>
        conj (normHeckeCoeffGamma1 (B5.b q χ i).1 1) *
          ∑ p ∈ ({2, 3} : Finset ℕ), (1 : ℂ) * normHeckeCoeffGamma1 (B5.b q χ i).1 p)‖ ≤
      gamma1OffDiagConst 2 *
        (((4 * Nat.clog 2 (({5} : Finset ℕ).sup id ^ 4 * 1 ^ 2 * 2 + 1) + 81 : ℕ) : ℝ)) *
        Real.sqrt ((1 * 2 : ℕ) : ℝ) *
        Real.sqrt (∑ _q ∈ ({5} : Finset ℕ), ‖(1 : ℂ)‖ ^ 2) *
        Real.sqrt (∑ _p ∈ ({2, 3} : Finset ℕ), ‖(1 : ℂ)‖ ^ 2) ∧
    (∑ r ∈ Finset.Ioc (4 : ℕ) 10, ((r : ℝ) ^ (-(3 / 2 : ℝ))) ≤ 4 * ((4 : ℝ) ^ (-(1 / 2 : ℝ)))) :=
  ⟨legendreChar5_mem_primParityChars,
   gamma1_weight2_family_offdiag_als_bound_unconditional (m_pet := 1) (P := 2) le_rfl (by omega)
     (S := {2, 3}) (by decide) (by decide) (Qset := {5}) (by decide) 1 (fun _ => 1) (fun _ => 1) B5,
   (bessel_region3_weight2_coprime_weil_and_tail_unconditional (p := 3) (c := 5) (m := 4) (R₁ := 4)
     (by omega) (by omega) (by decide) (by omega) 10).2⟩

end Foundations.LibGL2.Weight2Petersson
