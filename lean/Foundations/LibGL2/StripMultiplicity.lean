/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-GL2` :
Exact incomplete Gamma tail identity and lower bounds (`k ≥ 2` universal `e⁻¹` bound & `k ≥ 9`
Chebyshev `1/2` bound), horocycle strip multiplicity bound on `S_Y = [0, 1) × (Y, ∞) → Γ₀(q) \ ℍ`,
and unfolded hyperbolic strip-to-fundamental-domain `lintegral` inequality.
-/
import Foundations.LibGL2.PoincareUnfolding
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.NumberTheory.Harmonic.Defs

set_option autoImplicit false

namespace Foundations.LibGL2

open MeasureTheory Complex UpperHalfPlane ModularForm ModularGroup CongruenceSubgroup
open Matrix.SpecialLinearGroup Filter Set FormalMath.ModularForms
open scoped MatrixGroups Modular ModularForm Topology ENNReal NNReal Real ComplexConjugate
open scoped BigOperators Pointwise

/-! ## 1. Exact Incomplete Gamma Tail Identity & Lower Bounds -/

/-- Exact closed-form incomplete Gamma tail integral for every `m : ℕ` and `u : ℝ`:
`∫ t in Ioi u, t ^ m * Real.exp (-t) = m! * Real.exp (-u) * ∑ j ∈ range (m + 1), u ^ j / j!`. -/
theorem integral_Ioi_pow_mul_exp_neg_real (m : ℕ) (u : ℝ) :
    ∫ t in Ioi u, t ^ m * Real.exp (-t) =
      (m.factorial : ℝ) * Real.exp (-u) * ∑ j ∈ Finset.range (m + 1), u ^ j / (j.factorial : ℝ) := by
  let P : ℝ → ℝ := fun t => ∑ j ∈ Finset.range (m + 1), t ^ j / (j.factorial : ℝ)
  let F : ℝ → ℝ := fun t => -((m.factorial : ℝ) * Real.exp (-t) * P t)
  have hP_deriv : ∀ t : ℝ, HasDerivAt P (∑ j ∈ Finset.range m, t ^ j / (j.factorial : ℝ)) t := by
    intro t
    have hterm : ∀ j ∈ Finset.range (m + 1),
        HasDerivAt (fun x : ℝ => x ^ j / (j.factorial : ℝ))
          (if j = 0 then 0 else t ^ (j - 1) / ((j - 1).factorial : ℝ)) t := by
      intro j _
      cases j with
      | zero => simpa using hasDerivAt_const t (1 : ℝ)
      | succ j =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have h := ((hasDerivAt_pow (j + 1) t).div_const (((j + 1).factorial : ℝ)))
        refine h.congr_deriv ?_
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
        have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hfj : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
        field_simp [hj1, hfj]
    have hsum := HasDerivAt.fun_sum hterm
    refine hsum.congr_deriv ?_
    rw [Finset.sum_range_succ']
    simp
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (t ^ m * Real.exp (-t)) t := by
    intro t
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have hmul := ((hexp.const_mul (m.factorial : ℝ)).mul (hP_deriv t)).neg
    refine hmul.congr_deriv ?_
    have hsub : P t - ∑ j ∈ Finset.range m, t ^ j / (j.factorial : ℝ) =
        t ^ m / (m.factorial : ℝ) := by
      simp only [P, Finset.sum_range_succ, add_sub_cancel_left]
    have hfm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    calc -((m.factorial : ℝ) * -Real.exp (-t) * P t +
            (m.factorial : ℝ) * Real.exp (-t) * ∑ j ∈ Finset.range m, t ^ j / (j.factorial : ℝ))
        = (m.factorial : ℝ) * Real.exp (-t) *
            (P t - ∑ j ∈ Finset.range m, t ^ j / (j.factorial : ℝ)) := by ring
      _ = (m.factorial : ℝ) * Real.exp (-t) * (t ^ m / (m.factorial : ℝ)) := by rw [hsub]
      _ = t ^ m * Real.exp (-t) := by field_simp [hfm]
  have hF_tendsto : Tendsto F atTop (𝓝 0) := by
    have hterm : ∀ j : ℕ, Tendsto (fun t : ℝ => Real.exp (-t) * (t ^ j / (j.factorial : ℝ))) atTop (𝓝 0) := by
      intro j
      have h1 : Tendsto (fun t : ℝ => t ^ j * Real.exp (-t)) atTop (𝓝 0) :=
        Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j
      have h2 := h1.div_const (j.factorial : ℝ)
      simp only [zero_div] at h2
      refine h2.congr fun t => by ring
    have hsum : ∀ s : Finset ℕ, Tendsto (fun t : ℝ => ∑ j ∈ s,
        Real.exp (-t) * (t ^ j / (j.factorial : ℝ))) atTop (𝓝 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have h := (hterm a).add ih
        simp only [add_zero] at h
        exact h.congr fun t => (Finset.sum_insert ha).symm
    have hF' := ((hsum (Finset.range (m + 1))).const_mul (m.factorial : ℝ)).neg
    simp only [mul_zero, neg_zero] at hF'
    refine hF'.congr fun t => by simp only [F, P, Finset.mul_sum]; ring_nf
  have hint : IntegrableOn (fun t : ℝ => t ^ m * Real.exp (-t)) (Ioi u) volume := by
    have hG := Real.GammaIntegral_convergent (s := (m : ℝ) + 1) (by positivity)
    have hcont : Continuous (fun t : ℝ => t ^ m * Real.exp (-t)) := by fun_prop
    have hIoi0 : IntegrableOn (fun t : ℝ => t ^ m * Real.exp (-t)) (Ioi (0 : ℝ)) volume := by
      refine hG.congr_fun (fun t _ => ?_) measurableSet_Ioi
      simp only [add_sub_cancel_right, Real.rpow_natCast, mul_comm]
    by_cases hu : 0 ≤ u
    · exact hIoi0.mono_set (Ioi_subset_Ioi hu)
    · have hu_lt : u < 0 := not_le.mp hu
      rw [(Set.Ioc_union_Ioi_eq_Ioi hu_lt.le).symm]
      exact (hcont.integrableOn_Ioc).union hIoi0
  have hmain := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ => hF_deriv t) hint hF_tendsto
  simpa [F, P] using hmain

/-- Universal incomplete Gamma tail lower bound (valid for ALL `m : ℕ`, hence ALL weights `k ≥ 2`):
for `0 ≤ u ≤ 1`, `Real.exp (-1) * m! ≤ ∫ t in Ioi u, t ^ m * Real.exp (-t)`. -/
theorem incompleteGamma_tail_ge_exp_neg_one (m : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp (-1) * (m.factorial : ℝ) ≤ ∫ t in Ioi u, t ^ m * Real.exp (-t) := by
  rw [integral_Ioi_pow_mul_exp_neg_real]
  have hsum_ge : (1 : ℝ) ≤ ∑ j ∈ Finset.range (m + 1), u ^ j / (j.factorial : ℝ) := by
    have h0 : (0 : ℕ) ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.succ_pos m)
    have hle := Finset.single_le_sum (f := fun j => u ^ j / (j.factorial : ℝ))
      (fun j _ => div_nonneg (pow_nonneg hu0 j) (Nat.cast_nonneg _)) h0
    simpa using hle
  have hexp_ge : Real.exp (-1) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith)
  calc Real.exp (-1) * (m.factorial : ℝ)
      = (m.factorial : ℝ) * Real.exp (-1) * 1 := by ring
    _ ≤ (m.factorial : ℝ) * Real.exp (-u) * ∑ j ∈ Finset.range (m + 1), u ^ j / (j.factorial : ℝ) := by
        gcongr

/-- Chebyshev incomplete Gamma tail lower bound (giving the exact `1/k` saving for `k ≥ 9`):
for `m ≥ 7` and `0 ≤ u ≤ (m + 1) / 2`, `(1 / 2) * m! ≤ ∫ t in Ioi u, t ^ m * Real.exp (-t)`. -/
theorem incompleteGamma_tail_ge_half_of_large {m : ℕ} (hm : 7 ≤ m) {u : ℝ}
    (hu0 : 0 ≤ u) (hu : u ≤ ((m + 1 : ℕ) : ℝ) / 2) :
    (1 / 2 : ℝ) * (m.factorial : ℝ) ≤ ∫ t in Ioi u, t ^ m * Real.exp (-t) := by
  have hint_all : ∀ r : ℕ, IntegrableOn (fun t : ℝ => t ^ r * Real.exp (-t)) (Ioi (0 : ℝ)) volume := by
    intro r
    have hG := Real.GammaIntegral_convergent (s := (r : ℝ) + 1) (by positivity)
    refine hG.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [add_sub_cancel_right, Real.rpow_natCast, mul_comm]
  have h0 : ∫ t in Ioi (0 : ℝ), t ^ m * Real.exp (-t) = (m.factorial : ℝ) := by
    rw [integral_Ioi_pow_mul_exp_neg_real, neg_zero, Real.exp_zero, mul_one,
      Finset.sum_eq_single 0 (fun j _ hj => by simp [zero_pow hj]) (by simp)]; simp
  have h1 : ∫ t in Ioi (0 : ℝ), t ^ (m + 1) * Real.exp (-t) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
    rw [integral_Ioi_pow_mul_exp_neg_real, neg_zero, Real.exp_zero, mul_one,
      Finset.sum_eq_single 0 (fun j _ hj => by simp [zero_pow hj]) (by simp),
      Nat.factorial_succ, Nat.cast_mul]; simp
  have h2 : ∫ t in Ioi (0 : ℝ), t ^ (m + 2) * Real.exp (-t) =
      ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
    rw [integral_Ioi_pow_mul_exp_neg_real, neg_zero, Real.exp_zero, mul_one,
      Finset.sum_eq_single 0 (fun j _ hj => by simp [zero_pow hj]) (by simp),
      show (m + 2).factorial = (m + 2) * ((m + 1) * m.factorial) by
        rw [Nat.factorial_succ, Nat.factorial_succ]]
    push_cast; simp [mul_assoc]
  set μ : ℝ := ((m + 1 : ℕ) : ℝ)
  have hμ_pos : 0 < μ := by positivity
  have hvar : ∫ t in Ioi (0 : ℝ), (t - μ) ^ 2 * (t ^ m * Real.exp (-t)) = μ * (m.factorial : ℝ) := by
    have heq : ∀ t : ℝ, (t - μ) ^ 2 * (t ^ m * Real.exp (-t)) =
        (t ^ (m + 2) * Real.exp (-t) - (2 * μ) * (t ^ (m + 1) * Real.exp (-t))) +
          μ ^ 2 * (t ^ m * Real.exp (-t)) := fun t => by rw [pow_add, pow_add]; ring
    simp_rw [heq]
    have hadd := MeasureTheory.integral_add
      (f := fun t : ℝ => t ^ (m + 2) * Real.exp (-t) - (2 * μ) * (t ^ (m + 1) * Real.exp (-t)))
      (g := fun t : ℝ => μ ^ 2 * (t ^ m * Real.exp (-t)))
      ((hint_all (m + 2)).sub ((hint_all (m + 1)).const_mul _)) ((hint_all m).const_mul _)
    have hsub := MeasureTheory.integral_sub
      (f := fun t : ℝ => t ^ (m + 2) * Real.exp (-t))
      (g := fun t : ℝ => (2 * μ) * (t ^ (m + 1) * Real.exp (-t)))
      (hint_all (m + 2)) ((hint_all (m + 1)).const_mul _)
    rw [hadd, hsub, integral_const_mul, integral_const_mul, h2, h1, h0]
    simp only [μ]; push_cast; ring
  have hcheb_int : IntegrableOn (fun t : ℝ => (t - μ) ^ 2 * (t ^ m * Real.exp (-t))) (Ioi (0 : ℝ)) volume := by
    have heq : (fun t : ℝ => (t - μ) ^ 2 * (t ^ m * Real.exp (-t))) =
        fun t => (t ^ (m + 2) * Real.exp (-t) - (2 * μ) * (t ^ (m + 1) * Real.exp (-t))) +
          μ ^ 2 * (t ^ m * Real.exp (-t)) := by ext t; rw [pow_add, pow_add]; ring
    rw [heq]
    exact ((hint_all (m + 2)).sub ((hint_all (m + 1)).const_mul _)).add ((hint_all m).const_mul _)
  have hleft_le : ∫ t in Ioc 0 (μ / 2), t ^ m * Real.exp (-t) ≤ (4 / μ) * (m.factorial : ℝ) := by
    have hpt : ∀ t ∈ Ioc (0 : ℝ) (μ / 2),
        (μ / 2) ^ 2 * (t ^ m * Real.exp (-t)) ≤ (t - μ) ^ 2 * (t ^ m * Real.exp (-t)) := fun t ht =>
      mul_le_mul_of_nonneg_right (by nlinarith [ht.1, ht.2])
        (mul_nonneg (pow_nonneg ht.1.le m) (Real.exp_pos _).le)
    have hIoc_sub : Ioc (0 : ℝ) (μ / 2) ⊆ Ioi (0 : ℝ) := fun _ ht => ht.1
    have hmul_le : (μ / 2) ^ 2 * ∫ t in Ioc 0 (μ / 2), t ^ m * Real.exp (-t) ≤ μ * (m.factorial : ℝ) := by
      calc (μ / 2) ^ 2 * ∫ t in Ioc 0 (μ / 2), t ^ m * Real.exp (-t)
          = ∫ t in Ioc 0 (μ / 2), (μ / 2) ^ 2 * (t ^ m * Real.exp (-t)) := (integral_const_mul _ _).symm
        _ ≤ ∫ t in Ioc 0 (μ / 2), (t - μ) ^ 2 * (t ^ m * Real.exp (-t)) :=
            setIntegral_mono_on (((hint_all m).mono_set hIoc_sub).const_mul _)
              (hcheb_int.mono_set hIoc_sub) measurableSet_Ioc hpt
        _ ≤ ∫ t in Ioi (0 : ℝ), (t - μ) ^ 2 * (t ^ m * Real.exp (-t)) :=
            setIntegral_mono_set hcheb_int
              (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
                mul_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg ht.le m) (Real.exp_pos _).le))
              (Eventually.of_forall hIoc_sub)
        _ = μ * (m.factorial : ℝ) := hvar
    have hsq_pos : 0 < (μ / 2) ^ 2 := by positivity
    calc ∫ t in Ioc 0 (μ / 2), t ^ m * Real.exp (-t)
        ≤ (μ * (m.factorial : ℝ)) / (μ / 2) ^ 2 := (le_div_iff₀' hsq_pos).mpr hmul_le
      _ = (4 / μ) * (m.factorial : ℝ) := by field_simp [hμ_pos.ne']; ring
  have hsplit : ∫ t in Ioi (0 : ℝ), t ^ m * Real.exp (-t) =
      (∫ t in Ioc 0 (μ / 2), t ^ m * Real.exp (-t)) + ∫ t in Ioi (μ / 2), t ^ m * Real.exp (-t) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (by positivity : (0 : ℝ) ≤ μ / 2)]
    exact setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((hint_all m).mono_set fun _ ht => ht.1) ((hint_all m).mono_set (Ioi_subset_Ioi (by positivity)))
  have hmono_u : ∫ t in Ioi (μ / 2), t ^ m * Real.exp (-t) ≤ ∫ t in Ioi u, t ^ m * Real.exp (-t) :=
    setIntegral_mono_set ((hint_all m).mono_set (Ioi_subset_Ioi hu0))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
        mul_nonneg (pow_nonneg (le_trans hu0 ht.le) m) (Real.exp_pos _).le)
      (Eventually.of_forall (Ioi_subset_Ioi hu))
  have h4μ : 4 / μ ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hμ_pos two_pos]
    have h8 : (8 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 8 ≤ m + 1 by omega)
    linarith
  have hfac_nn : (0 : ℝ) ≤ (m.factorial : ℝ) := Nat.cast_nonneg _
  nlinarith

/-! ## 2. Horocycle Strip Multiplicity Bound on `S_Y = [0, 1) × (Y, ∞)` -/

/-- The truncated horocycle strip `S_Y = {z ∈ ℍ | 0 ≤ Re z < 1 ∧ Y < Im z}`. -/
def stripY (Y : ℝ) : Set ℍ := {z : ℍ | z ∈ stripInf ∧ Y < z.im}

lemma measurableSet_stripY (Y : ℝ) : MeasurableSet (stripY Y) :=
  measurableSet_stripInf.inter (measurableSet_Ioi.preimage UpperHalfPlane.continuous_im.measurable)

/-- Explicit upper bound on the covering multiplicity of `S_Y → Γ₀(q) \ ℍ`:
`1 + ⌊1 / (q * Y)⌋₊ + H_{⌊1 / (q * Y)⌋₊} / (q * Y)`. -/
noncomputable def stripMultBound (q : ℕ) (Y : ℝ) : ℝ :=
  1 + (⌊1 / ((q : ℝ) * Y)⌋₊ : ℝ) + (harmonic ⌊1 / ((q : ℝ) * Y)⌋₊ : ℝ) / ((q : ℝ) * Y)

lemma one_le_stripMultBound (q : ℕ) {Y : ℝ} (hY : 0 < Y) : 1 ≤ stripMultBound q Y := by
  unfold stripMultBound
  have h1 : (0 : ℝ) ≤ (⌊1 / ((q : ℝ) * Y)⌋₊ : ℝ) := Nat.cast_nonneg _
  have hharm_nn : (0 : ℝ) ≤ (harmonic ⌊1 / ((q : ℝ) * Y)⌋₊ : ℝ) := by
    rw [harmonic, Rat.cast_sum]
    exact Finset.sum_nonneg fun _ _ => by positivity
  have h2 : (0 : ℝ) ≤ (harmonic ⌊1 / ((q : ℝ) * Y)⌋₊ : ℝ) / ((q : ℝ) * Y) :=
    div_nonneg hharm_nn (by positivity)
  linarith

/-- For any `w ∈ ℍ` with `Y < w.im`, the set of bottom-row cosets `r ∈ Γ̄_∞ \ Γ̄₀(q)` satisfying
`Y < Im(γ_r • w)` is finite and has cardinality at most `stripMultBound q Y`. -/
private lemma poincare_bottomRow_multiplicity_of_im_gt {q : ℕ} [NeZero q] {Y : ℝ} (hY : 0 < Y)
    {w : ℍ} (hw : Y < w.im) :
    let S : Set (PoincareBottomRow q) := {r | Y < (toPSL2Z (poincareRep r) • w).im}
    S.Finite ∧ (S.ncard : ℝ) ≤ stripMultBound q Y := by
  classical
  set M : ℕ := ⌊1 / ((q : ℝ) * Y)⌋₊
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  let dSet (m : ℕ) : Finset ℤ :=
    let cR : ℝ := ((q * m : ℕ) : ℝ)
    Finset.Ioc ⌊-(cR * w.re) - 1 / (2 * cR * Y)⌋ ⌊-(cR * w.re) + 1 / (2 * cR * Y)⌋
  let pairFinset : Finset (ℤ × ℤ) :=
    insert (0, 1) ((Finset.Icc 1 M).biUnion fun m => (dSet m).image fun d => (((q * m : ℕ) : ℤ), d))
  have hsub : {r : PoincareBottomRow q | Y < (toPSL2Z (poincareRep r) • w).im} ⊆
      (Subtype.val : PoincareBottomRow q → ℤ × ℤ) ⁻¹' (pairFinset : Set (ℤ × ℤ)) := by
    intro r hr
    show r.1 ∈ (pairFinset : Set (ℤ × ℤ))
    rw [Finset.mem_coe]
    rcases r.2.2.2 with hcpos | ⟨hc0, hd1⟩
    · have hq_dvd_nat : q ∣ r.1.1.natAbs := Int.ofNat_dvd_left.mp r.2.1
      obtain ⟨m, hm_eq⟩ := hq_dvd_nat
      have hc_nat : r.1.1 = ((q * m : ℕ) : ℤ) := by
        have h1 : (r.1.1.natAbs : ℤ) = r.1.1 := Int.natAbs_of_nonneg hcpos.le
        rw [← h1, hm_eq]
      have hm_pos : 1 ≤ m := by
        by_contra h0; push Not at h0
        have hm0 : m = 0 := by omega
        subst hm0; simp at hc_nat; omega
      set cR : ℝ := ((q * m : ℕ) : ℝ)
      have hcR_eq : (r.1.1 : ℝ) = cR := by simp only [cR, hc_nat, Int.cast_natCast]
      have hcR_pos : 0 < cR := Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos q) (by omega))
      have him_eq : (toPSL2Z (poincareRep r) • w).im =
          w.im / ((cR * w.re + (r.1.2 : ℝ)) ^ 2 + (cR * w.im) ^ 2) := by
        rw [toPSL2Z_smul]
        have h1 : (poincareRep r • w).im =
            w.im / Complex.normSq (UpperHalfPlane.denom (poincareRep r : GL (Fin 2) ℝ) w) := by
          simpa using UpperHalfPlane.im_smul_eq_div_normSq (poincareRep r : GL (Fin 2) ℝ) w
        rw [h1, denom_sl2z_apply, poincareRep_10, poincareRep_11, Complex.normSq_apply]
        have hre : (((r.1.1 : ℂ) * (w : ℂ) + (r.1.2 : ℂ)).re) = cR * w.re + (r.1.2 : ℝ) := by
          simp [hcR_eq]
        have him : (((r.1.1 : ℂ) * (w : ℂ) + (r.1.2 : ℂ)).im) = cR * w.im := by
          simp [hcR_eq]
        rw [hre, him, sq, sq]
      have hden_pos : 0 < (cR * w.re + (r.1.2 : ℝ)) ^ 2 + (cR * w.im) ^ 2 := by positivity
      have hlt : Y * ((cR * w.re + (r.1.2 : ℝ)) ^ 2 + (cR * w.im) ^ 2) < w.im :=
        (lt_div_iff₀ hden_pos).mp (him_eq ▸ hr)
      have hm_le : m ≤ M := by
        have hc2 : cR ^ 2 * w.im ^ 2 < w.im / Y := by
          have h1 : (cR * w.im) ^ 2 < w.im / Y := by
            have := (lt_div_iff₀' hY).mpr hlt
            linarith [sq_nonneg (cR * w.re + (r.1.2 : ℝ))]
          linarith [mul_pow cR w.im 2]
        have hc_lt : cR < 1 / Y := by
          have h1 : cR ^ 2 < (1 / Y) ^ 2 := by
            have h2 : cR ^ 2 * (w.im * Y) < 1 := by
              have h3 : cR ^ 2 * w.im ^ 2 * Y < w.im := by
                have := (lt_div_iff₀ hY).mp hc2; linarith
              exact lt_of_mul_lt_mul_right (by linarith : (cR ^ 2 * (w.im * Y)) * w.im < 1 * w.im) w.im_pos.le
            have h3 : Y * Y < w.im * Y := mul_lt_mul_of_pos_right hw hY
            have h4 : cR ^ 2 * Y ^ 2 < 1 := by nlinarith [sq_nonneg cR]
            rw [div_pow, one_pow, lt_div_iff₀ (sq_pos_of_pos hY)]; exact h4
          nlinarith [div_pos one_pos hY]
        have hmR : (m : ℝ) ≤ 1 / ((q : ℝ) * Y) := by
          have h1 : (q : ℝ) * (m : ℝ) < 1 / Y := by simpa [cR, Nat.cast_mul] using hc_lt
          rw [le_div_iff₀ (mul_pos hq_pos hY)]
          linarith [(lt_div_iff₀ hY).mp h1]
        exact Nat.le_floor hmR
      have hd_mem : r.1.2 ∈ dSet m := by
        have hsq_lt : (cR * w.re + (r.1.2 : ℝ)) ^ 2 < (1 / (2 * cR * Y)) ^ 2 := by
          have h1 : (cR * w.re + (r.1.2 : ℝ)) ^ 2 + (cR * w.im) ^ 2 < w.im / Y :=
            (lt_div_iff₀' hY).mpr hlt
          have hcomp : w.im / Y - (cR * w.im) ^ 2 =
              (1 / (2 * cR * Y)) ^ 2 - (cR * w.im - 1 / (2 * cR * Y)) ^ 2 := by
            field_simp [hcR_pos.ne', hY.ne']; ring
          nlinarith [sq_nonneg (cR * w.im - 1 / (2 * cR * Y))]
        have hR_pos : 0 < 1 / (2 * cR * Y) := by positivity
        have habs : |cR * w.re + (r.1.2 : ℝ)| < 1 / (2 * cR * Y) := by
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hR_pos.le]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
        rw [abs_lt] at habs
        exact Finset.mem_Ioc.mpr ⟨Int.floor_lt.mpr (by linarith [habs.1]),
          Int.le_floor.mpr (by linarith [habs.2])⟩
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩,
        Finset.mem_image.mpr ⟨r.1.2, hd_mem, Prod.ext hc_nat.symm rfl⟩⟩)
    · exact Finset.mem_insert.mpr (Or.inl (Prod.ext hc0 hd1))
  have hfin : ({r : PoincareBottomRow q | Y < (toPSL2Z (poincareRep r) • w).im}).Finite :=
    (pairFinset.finite_toSet.preimage Subtype.val_injective.injOn).subset hsub
  refine ⟨hfin, ?_⟩
  have hncard_le : ({r : PoincareBottomRow q | Y < (toPSL2Z (poincareRep r) • w).im}).ncard ≤
      pairFinset.card := by
    have h1 := Set.ncard_le_ncard hsub (pairFinset.finite_toSet.preimage Subtype.val_injective.injOn)
    have h2 : ((Subtype.val : PoincareBottomRow q → ℤ × ℤ) ⁻¹' (pairFinset : Set (ℤ × ℤ))).ncard ≤
        (pairFinset : Set (ℤ × ℤ)).ncard := by
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
      exact Set.ncard_le_ncard (Set.image_preimage_subset _ _) pairFinset.finite_toSet
    rw [Set.ncard_coe_finset] at h2
    exact h1.trans h2
  have hcard_dSet : ∀ m ∈ Finset.Icc 1 M,
      ((dSet m).card : ℝ) ≤ 1 + 1 / ((q : ℝ) * (m : ℝ) * Y) := by
    intro m _
    set cR : ℝ := ((q * m : ℕ) : ℝ)
    have h1 : (dSet m).card = (⌊-(cR * w.re) + 1 / (2 * cR * Y)⌋ -
        ⌊-(cR * w.re) - 1 / (2 * cR * Y)⌋).toNat := Int.card_Ioc _ _
    have hsub_le : ((⌊-(cR * w.re) + 1 / (2 * cR * Y)⌋ -
        ⌊-(cR * w.re) - 1 / (2 * cR * Y)⌋ : ℤ) : ℝ) ≤ 1 + 1 / (cR * Y) := by
      have hhi := Int.floor_le (-(cR * w.re) + 1 / (2 * cR * Y))
      have hlo := Int.lt_floor_add_one (-(cR * w.re) - 1 / (2 * cR * Y))
      have h2 : 1 / (2 * cR * Y) + 1 / (2 * cR * Y) = 1 / (cR * Y) := by ring
      push_cast; linarith
    have hdiff_nn : 0 ≤ ⌊-(cR * w.re) + 1 / (2 * cR * Y)⌋ - ⌊-(cR * w.re) - 1 / (2 * cR * Y)⌋ := by
      have hle : -(cR * w.re) - 1 / (2 * cR * Y) ≤ -(cR * w.re) + 1 / (2 * cR * Y) := by
        have : 0 ≤ 1 / (2 * cR * Y) := by positivity
        linarith
      linarith [Int.floor_mono hle]
    rw [h1]
    have htoNat : (((⌊-(cR * w.re) + 1 / (2 * cR * Y)⌋ -
        ⌊-(cR * w.re) - 1 / (2 * cR * Y)⌋).toNat : ℕ) : ℝ) =
        ((⌊-(cR * w.re) + 1 / (2 * cR * Y)⌋ - ⌊-(cR * w.re) - 1 / (2 * cR * Y)⌋ : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hdiff_nn
    rw [htoNat]
    simpa [cR, Nat.cast_mul, mul_assoc] using hsub_le
  have hpair_card : (pairFinset.card : ℝ) ≤ stripMultBound q Y := by
    have h1 : pairFinset.card ≤ 1 + ∑ m ∈ Finset.Icc 1 M, (dSet m).card := by
      calc pairFinset.card
          ≤ ((Finset.Icc 1 M).biUnion fun m => (dSet m).image fun d => (((q * m : ℕ) : ℤ), d)).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ (∑ m ∈ Finset.Icc 1 M, ((dSet m).image fun d => (((q * m : ℕ) : ℤ), d)).card) + 1 :=
            Nat.add_le_add_right Finset.card_biUnion_le 1
        _ ≤ (∑ m ∈ Finset.Icc 1 M, (dSet m).card) + 1 :=
            Nat.add_le_add_right (Finset.sum_le_sum fun _ _ => Finset.card_image_le) 1
        _ = 1 + ∑ m ∈ Finset.Icc 1 M, (dSet m).card := Nat.add_comm _ _
    have h2 : (pairFinset.card : ℝ) ≤ 1 + ∑ m ∈ Finset.Icc 1 M, ((dSet m).card : ℝ) := by exact_mod_cast h1
    have h3 := Finset.sum_le_sum hcard_dSet
    have h4 : ∑ m ∈ Finset.Icc 1 M, (1 + 1 / ((q : ℝ) * (m : ℝ) * Y)) =
        (M : ℝ) + (harmonic M : ℝ) / ((q : ℝ) * Y) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
        Nat.add_sub_cancel, harmonic, Rat.cast_sum, Finset.sum_div]
      congr 1
      refine Finset.sum_nbij' (fun m => m - 1) (fun i => i + 1)
        (fun m hm => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega))
        (fun i hi => Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hi; omega))
        (fun m hm => by have := Finset.mem_Icc.mp hm; omega)
        (fun i _ => Nat.add_sub_cancel i 1) (fun m hm => ?_)
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      rw [Rat.cast_inv, Rat.cast_natCast, Nat.sub_add_cancel hm1, div_eq_mul_inv, div_eq_mul_inv,
        mul_inv, mul_inv]; ring
    unfold stripMultBound; linarith
  exact (Nat.cast_le.mpr hncard_le).trans hpair_card

/-- **Global Horocycle Multiplicity Bound:**
For EVERY `τ : ℍ`, `q ≥ 1`, and `Y > 0`, the number of cosets `r ∈ Γ̄_∞ \ Γ̄₀(q)` sending `τ`
above height `Y` is finite and at most `stripMultBound q Y`. -/
theorem poincare_bottomRow_multiplicity_bound {q : ℕ} [NeZero q] {Y : ℝ} (hY : 0 < Y) (τ : ℍ) :
    let S : Set (PoincareBottomRow q) := {r | Y < (toPSL2Z (poincareRep r) • τ).im}
    S.Finite ∧ (S.ncard : ℝ) ≤ stripMultBound q Y := by
  by_cases hne : ({r : PoincareBottomRow q | Y < (toPSL2Z (poincareRep r) • τ).im}).Nonempty
  · obtain ⟨r₀, hr₀⟩ := hne
    set w : ℍ := toPSL2Z (poincareRep r₀) • τ
    have hw : Y < w.im := hr₀
    let e : PoincareBottomRow q ≃ PoincareBottomRow q :=
      bottomRowMulEquiv (poincareRep r₀)⁻¹ (inv_mem (poincareRep_mem_gamma0 r₀))
    have him_eq : ∀ r : PoincareBottomRow q,
        (toPSL2Z (poincareRep (e r)) • w).im = (toPSL2Z (poincareRep r) • τ).im := by
      intro r
      have hmem_prod : poincareRep r * (poincareRep r₀)⁻¹ ∈ Gamma0 q :=
        mul_mem (poincareRep_mem_gamma0 r) (inv_mem (poincareRep_mem_gamma0 r₀))
      obtain ⟨s, n, hfac⟩ := eq_sign_T_zpow_mul_poincareRep (poincareRep r * (poincareRep r₀)⁻¹) hmem_prod
      have he_eq : e r = bottomRowOf (poincareRep r * (poincareRep r₀)⁻¹) hmem_prod := rfl
      rw [he_eq]
      set br : PoincareBottomRow q := bottomRowOf (poincareRep r * (poincareRep r₀)⁻¹) hmem_prod
      have hpsl : toPSL2Z (poincareRep r * (poincareRep r₀)⁻¹) =
          toPSL2Z (ModularGroup.T ^ n) * toPSL2Z (poincareRep br) := by
        have hs1 : toPSL2Z (if s then (1 : SL(2, ℤ)) else (-1 : SL(2, ℤ))) = 1 := by
          cases s
          · show (QuotientGroup.mk (-1 : SL(2, ℤ)) : PSL2Z) = 1
            exact (QuotientGroup.eq_one_iff (-1 : SL(2, ℤ))).mpr (Subgroup.mem_zpowers (-1 : SL(2, ℤ)))
          · simp
        calc toPSL2Z (poincareRep r * (poincareRep r₀)⁻¹)
            = toPSL2Z (if s then (1 : SL(2, ℤ)) else (-1 : SL(2, ℤ))) *
                toPSL2Z (ModularGroup.T ^ n) * toPSL2Z (poincareRep br) := by
              rw [← map_mul, ← map_mul]; exact congrArg toPSL2Z hfac
          _ = toPSL2Z (ModularGroup.T ^ n) * toPSL2Z (poincareRep br) := by rw [hs1, one_mul]
      have hact : toPSL2Z (poincareRep r) • τ =
          toPSL2Z (ModularGroup.T ^ n) • (toPSL2Z (poincareRep br) • w) := by
        rw [← mul_smul, ← hpsl, map_mul, map_inv, mul_smul, inv_smul_smul]
      rw [hact]
      simp only [toPSL2Z_smul, UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.vadd_im]
    have hpre : {r : PoincareBottomRow q | Y < (toPSL2Z (poincareRep r) • τ).im} =
        e ⁻¹' {r' : PoincareBottomRow q | Y < (toPSL2Z (poincareRep r') • w).im} := by
      ext r; simp only [Set.mem_preimage, Set.mem_ofPred_eq, him_eq]
    obtain ⟨hfin', hcard'⟩ := poincare_bottomRow_multiplicity_of_im_gt (q := q) hY hw
    rw [hpre]
    refine ⟨hfin'.preimage e.injective.injOn, ?_⟩
    have hncard_eq : (e ⁻¹' {r' : PoincareBottomRow q | Y < (toPSL2Z (poincareRep r') • w).im}).ncard =
        ({r' : PoincareBottomRow q | Y < (toPSL2Z (poincareRep r') • w).im}).ncard := by
      rw [← Set.ncard_image_of_injective _ e.injective, Set.image_preimage_eq _ e.surjective]
    rw [hncard_eq]; exact hcard'
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    exact ⟨Set.finite_empty, by simp; linarith [one_le_stripMultBound q hY]⟩

/-- **Unfolded Hyperbolic Strip-to-Fundamental-Domain Inequality:**
For any measurable `Γ₀(q)`-invariant nonnegative function `g : ℍ → ℝ≥0∞` and any `Y > 0`:
`∫⁻ z in stripY Y, g z ≤ ENNReal.ofReal (stripMultBound q Y) * ∫⁻ τ in subgroupFD (pslSubgroup (Gamma0 q)), g τ`. -/
theorem lintegral_stripY_le_mul_subgroupFD {q : ℕ} [NeZero q] {Y : ℝ} (hY : 0 < Y)
    {g : ℍ → ℝ≥0∞} (hg_meas : Measurable g)
    (hg_inv : ∀ γ ∈ Gamma0 q, ∀ τ : ℍ, g (γ • τ) = g τ) :
    ∫⁻ z in stripY Y, g z ≤
      ENNReal.ofReal (stripMultBound q Y) * ∫⁻ τ in subgroupFD (pslSubgroup (Gamma0 q)), g τ := by
  let h : ℍ → ℝ≥0∞ := Set.indicator {z : ℍ | Y < z.im} g
  have hmeas_im : MeasurableSet {z : ℍ | Y < z.im} :=
    measurableSet_Ioi.preimage UpperHalfPlane.continuous_im.measurable
  have hh_meas : Measurable h := hg_meas.indicator hmeas_im
  have hh_inv : ∀ (a : pslGammaInf) (w : ℍ), h (a • w) = h w := by
    intro a w
    obtain ⟨n, hn⟩ := (mem_pslGammaInf_iff a.1).mp a.2
    change h (a.1 • w) = h w
    rw [hn, toPSL2Z_smul]
    have hT_mem : ModularGroup.T ^ n ∈ Gamma0 q := by
      rw [Gamma0_mem]; simp [ModularGroup.coe_T_zpow]
    have him : (ModularGroup.T ^ n • w).im = w.im := by
      rw [UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.vadd_im]
    simp only [h, Set.indicator, Set.mem_ofPred_eq, him, hg_inv (ModularGroup.T ^ n) hT_mem w]
  have hLHS : ∫⁻ z in stripY Y, g z = ∫⁻ z in stripInf, h z := by
    rw [MeasureTheory.lintegral_indicator hmeas_im, Measure.restrict_restrict hmeas_im, Set.inter_comm]; rfl
  rw [hLHS, ← (isFundamentalDomain_unfoldedFD q).setLIntegral_eq isFundamentalDomain_stripInf h hh_inv]
  have hmeas_piece : ∀ r : PoincareBottomRow q,
      MeasurableSet (toPSL2Z (poincareRep r) • subgroupFD (pslSubgroup (Gamma0 q))) := fun r => by
    rw [show toPSL2Z (poincareRep r) • subgroupFD (pslSubgroup (Gamma0 q)) =
      (fun τ : ℍ => (toPSL2Z (poincareRep r))⁻¹ • τ) ⁻¹' subgroupFD (pslSubgroup (Gamma0 q)) by
      ext τ; simp [Set.mem_smul_set_iff_inv_smul_mem]]
    exact (measurableSet_subgroupFD _).preimage (measurable_const_smul _)
  rw [unfoldedFD, MeasureTheory.Measure.restrict_iUnion_ae (pairwise_aedisjoint_unfoldedFD q)
    (fun r => (hmeas_piece r).nullMeasurableSet), MeasureTheory.lintegral_sum_measure]
  have hsmul : ∀ r : PoincareBottomRow q,
      ∫⁻ w in toPSL2Z (poincareRep r) • subgroupFD (pslSubgroup (Gamma0 q)), h w =
        ∫⁻ τ in subgroupFD (pslSubgroup (Gamma0 q)), h (toPSL2Z (poincareRep r) • τ) := fun r => by
    have h' := (MeasureTheory.measurePreserving_smul (toPSL2Z (poincareRep r)) (volume : Measure ℍ)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.smul (toPSL2Z (poincareRep r))).measurableEmbedding h
      (toPSL2Z (poincareRep r) • subgroupFD (pslSubgroup (Gamma0 q)))
    rw [← Set.image_smul, Set.preimage_image_eq _ (MulAction.injective _)] at h'
    exact h'.symm
  simp_rw [hsmul]
  have hts := MeasureTheory.lintegral_tsum
    (μ := volume.restrict (subgroupFD (pslSubgroup (Gamma0 q))))
    (f := fun (r : PoincareBottomRow q) (τ : ℍ) => h (toPSL2Z (poincareRep r) • τ))
    (fun r => (hh_meas.comp (measurable_const_smul _)).aemeasurable)
  rw [← hts, ← MeasureTheory.lintegral_const_mul _ hg_meas]
  refine MeasureTheory.lintegral_mono fun τ => ?_
  have hterm : ∀ r : PoincareBottomRow q,
      h (toPSL2Z (poincareRep r) • τ) =
        (Set.indicator {r' : PoincareBottomRow q | Y < (toPSL2Z (poincareRep r') • τ).im}
          (fun _ => (1 : ℝ≥0∞)) r) * g τ := by
    intro r
    simp only [h, Set.indicator, Set.mem_ofPred_eq]
    split_ifs
    · rw [one_mul, toPSL2Z_smul, hg_inv (poincareRep r) (poincareRep_mem_gamma0 r) τ]
    · rw [zero_mul]
  simp_rw [hterm, ENNReal.tsum_mul_right]
  refine mul_le_mul_left ?_ (g τ)
  obtain ⟨hfin, hcard⟩ := poincare_bottomRow_multiplicity_bound (q := q) hY τ
  have htsum_eq : ∑' r : PoincareBottomRow q,
      Set.indicator {r' : PoincareBottomRow q | Y < (toPSL2Z (poincareRep r') • τ).im}
        (fun _ => (1 : ℝ≥0∞)) r =
      (({r' : PoincareBottomRow q | Y < (toPSL2Z (poincareRep r') • τ).im}.ncard : ℕ) : ℝ≥0∞) := by
    classical
    rw [tsum_eq_sum (s := hfin.toFinset) fun r hr => by
      simp only [Set.Finite.mem_toFinset] at hr; exact Set.indicator_of_notMem hr _]
    calc ∑ r ∈ hfin.toFinset, Set.indicator _ (fun _ => (1 : ℝ≥0∞)) r
        = ∑ _r ∈ hfin.toFinset, (1 : ℝ≥0∞) :=
          Finset.sum_congr rfl fun r hr => Set.indicator_of_mem (hfin.mem_toFinset.mp hr) _
      _ = (hfin.toFinset.card : ℝ≥0∞) := by simp
      _ = (({r' : PoincareBottomRow q | Y < (toPSL2Z (poincareRep r') • τ).im}.ncard : ℕ) : ℝ≥0∞) := by
          rw [Set.ncard_eq_toFinset_card _ hfin]
  rw [htsum_eq, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal hcard

/-! ## 3. Concrete Non-Vacuity Witness (`non-vacuity witness check`) -/

/-- Witness: incomplete Gamma tail lower bounds at `m = 0` (`k = 2`) and `m = 10` (`k = 12`),
and horocycle strip multiplicity `1 ≤ stripMultBound 1 (1 / (4 * π))`. -/
example :
    Real.exp (-1) ≤ ∫ t in Ioi (1 : ℝ), t ^ 0 * Real.exp (-t) ∧
      (1 / 2 : ℝ) * ((10 : ℕ).factorial : ℝ) ≤ ∫ t in Ioi (5 : ℝ), t ^ 10 * Real.exp (-t) ∧
      1 ≤ stripMultBound 1 (1 / (4 * π)) :=
  ⟨by simpa using incompleteGamma_tail_ge_exp_neg_one 0 zero_le_one le_rfl,
   incompleteGamma_tail_ge_half_of_large (m := 10) (by omega) (by norm_num) (by norm_num),
   one_le_stripMultBound 1 (by positivity)⟩

end Foundations.LibGL2
