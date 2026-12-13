/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Foundations.LibGL2Gamma1.ExplicitFormula.HalfSplit
import Foundations.LibGL2Gamma1.Gamma1OneLevelSigmaThree

set_option autoImplicit false

namespace Foundations.LibGL2Gamma1.ExplicitFormula

open Complex MeasureTheory Filter Set Finset CongruenceSubgroup Topology
open FormalMath.ModularForms Foundations.LibGL2
open Foundations.LibGL2Gamma1
open scoped Real BigOperators ArithmeticFunction ComplexConjugate

noncomputable section

/-! ## 1. Multi-Dyadic Prime, Prime-Square & Higher Prime-Power Decomposition -/

/-- Dyadic prime shell `S₁(d) = {p prime : 2^d ≤ p < 2 · 2^d}`. -/
def dyadicPrimeShell (d : ℕ) : Finset ℕ :=
  (Finset.Ico (2 ^ d) (2 * 2 ^ d)).filter Nat.Prime

/-- Higher prime-power tail finset `{n ∈ [2, N] : IsPrimePow n ∧ v_p(n) ≥ 3}`. -/
def highPrimePowFinset (N : ℕ) : Finset ℕ :=
  (Finset.Icc 2 N).filter (fun n => IsPrimePow n ∧ 3 ≤ n.factorization n.minFac)

/-- Prime-shell explicit-formula weight `α₁(p) = (log p / √p) · k_test(log p)`. -/
def efPrimeWeight (k_test : ℝ → ℂ) (p : ℕ) : ℂ :=
  ((Real.log p : ℝ) : ℂ) / (Real.sqrt p : ℂ) * k_test (Real.log p)

/-- Prime-square-shell explicit-formula weight `α₂(p) = (log p / p) · k_test(log (p²))`. -/
def efPrimeSqWeight (k_test : ℝ → ℂ) (p : ℕ) : ℂ :=
  ((Real.log p : ℝ) : ℂ) / (p : ℂ) * k_test (Real.log ((p ^ 2 : ℕ) : ℝ))

private lemma dyadicPrimeShell_subset (d : ℕ) :
    dyadicPrimeShell d ⊆ Finset.Ico (2 ^ d) (2 * 2 ^ d) :=
  Finset.filter_subset _ _

private lemma dyadicPrimeShell_ge_two {d p : ℕ} (hp : p ∈ dyadicPrimeShell d) : 2 ≤ p :=
  (Finset.mem_filter.mp hp).2.two_le

private lemma norm_efPrimeWeight_le {k_test : ℝ → ℂ} {R_supp M_test : ℝ}
    (hR_supp : 0 ≤ R_supp) (hM_test : 0 ≤ M_test)
    (hsupp : ∀ u : ℝ, R_supp < |u| → k_test u = 0) (hM_bd : ∀ u : ℝ, ‖k_test u‖ ≤ M_test)
    {d p : ℕ} (hp : p ∈ dyadicPrimeShell d) :
    ‖efPrimeWeight k_test p‖ ≤ (R_supp * M_test) / Real.sqrt ((2 ^ d : ℕ) : ℝ) := by
  have hp_mem := Finset.mem_filter.mp hp
  have hp_Ico := Finset.mem_Ico.mp hp_mem.1
  have hp_ge2 : 2 ≤ p := hp_mem.2.two_le
  by_cases hk0 : k_test (Real.log p) = 0
  · simp [efPrimeWeight, hk0]; positivity
  · have hlog_le : Real.log p ≤ R_supp := by
      by_contra hgt; push Not at hgt
      have hlog_nn : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
      exact hk0 (hsupp (Real.log p) (by rw [abs_of_nonneg hlog_nn]; exact hgt))
    have hlog_nn : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    have hsqrt_le : Real.sqrt ((2 ^ d : ℕ) : ℝ) ≤ Real.sqrt (p : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hp_Ico.1)
    have hsqrt_pos : 0 < Real.sqrt ((2 ^ d : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (Nat.pos_of_ne_zero (by positivity : 2 ^ d ≠ 0)))
    unfold efPrimeWeight
    rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.log p / Real.sqrt p * ‖k_test (Real.log p)‖
        ≤ R_supp / Real.sqrt ((2 ^ d : ℕ) : ℝ) * M_test := by
          refine mul_le_mul ?_ (hM_bd _) (norm_nonneg _) (by positivity)
          exact div_le_div₀ hR_supp hlog_le hsqrt_pos hsqrt_le
      _ = R_supp * M_test / Real.sqrt ((2 ^ d : ℕ) : ℝ) := by ring

private lemma norm_efPrimeSqWeight_le {k_test : ℝ → ℂ} {R_supp M_test : ℝ}
    (hR_supp : 0 ≤ R_supp) (hM_test : 0 ≤ M_test)
    (hsupp : ∀ u : ℝ, R_supp < |u| → k_test u = 0) (hM_bd : ∀ u : ℝ, ‖k_test u‖ ≤ M_test)
    {d p : ℕ} (hp : p ∈ dyadicPrimeShell d) :
    ‖efPrimeSqWeight k_test p‖ ≤ ((R_supp / 2) * M_test) / ((2 ^ d : ℕ) : ℝ) := by
  have hp_mem := Finset.mem_filter.mp hp
  have hp_Ico := Finset.mem_Ico.mp hp_mem.1
  have hp_ge2 : 2 ≤ p := hp_mem.2.two_le
  by_cases hk0 : k_test (Real.log ((p ^ 2 : ℕ) : ℝ)) = 0
  · rw [efPrimeSqWeight, hk0, mul_zero, norm_zero]; positivity
  · have hlog_p2 : Real.log ((p ^ 2 : ℕ) : ℝ) = 2 * Real.log (p : ℝ) := by
      push_cast; rw [Real.log_pow]; push_cast; rfl
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    have hlog_le : Real.log (p : ℝ) ≤ R_supp / 2 := by
      by_contra hgt; push Not at hgt
      have hlt : R_supp < |Real.log ((p ^ 2 : ℕ) : ℝ)| := by
        rw [hlog_p2, abs_of_nonneg (by linarith)]; linarith
      exact hk0 (hsupp _ hlt)
    have h2d_pos : (0 : ℝ) < ((2 ^ d : ℕ) : ℝ) := by
      exact_mod_cast (Nat.pos_of_ne_zero (by positivity : 2 ^ d ≠ 0))
    have h2d_le : ((2 ^ d : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_Ico.1
    unfold efPrimeSqWeight
    rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_natCast, Real.norm_of_nonneg hlog_nn]
    calc Real.log p / p * ‖k_test (Real.log ((p ^ 2 : ℕ) : ℝ))‖
        ≤ (R_supp / 2) / ((2 ^ d : ℕ) : ℝ) * M_test := by
          refine mul_le_mul ?_ (hM_bd _) (norm_nonneg _) (by positivity)
          exact div_le_div₀ (by positivity) hlog_le h2d_pos h2d_le
      _ = R_supp / 2 * M_test / ((2 ^ d : ℕ) : ℝ) := by ring

/-- Exact finite split of the zero-Deligne von Mangoldt `tsum` into dyadic prime shells (`D₁`),
dyadic prime-square shells (`D₂`, exposing `-λ_f(p²) + χ(p)`), and the higher prime-power tail (`r ≥ 3`). -/
theorem gamma1_vonMangoldt_tsum_split {q : ℕ} [NeZero q] {k : ℤ} {χ : DirichletCharacter ℂ q}
    {f : nebentypusSubmodule q k χ} (hf : IsNebentypusHeckeEigenform q k χ f)
    {k_test : ℝ → ℂ} {R_supp : ℝ}
    (hsupp : ∀ u : ℝ, R_supp < |u| → k_test u = 0) :
    let N := ⌈Real.exp R_supp⌉₊
    let D₁ := Nat.clog 2 (N + 1)
    let D₂ := Nat.clog 2 (Nat.sqrt N + 1)
    (∑' n : ℕ, (gl2VonMangoldtChi q χ f.1 n / (Real.sqrt n : ℂ)) * k_test (Real.log n)) =
      (∑ d ∈ Finset.range D₁, ∑ p ∈ dyadicPrimeShell d,
        efPrimeWeight k_test p * normHeckeCoeffGamma1 f.1 p) +
      (∑ d ∈ Finset.range D₂, ∑ p ∈ dyadicPrimeShell d,
        efPrimeSqWeight k_test p * normHeckeCoeffGamma1 f.1 (p ^ 2)) -
      (∑ d ∈ Finset.range D₂, ∑ p ∈ dyadicPrimeShell d,
        efPrimeSqWeight k_test p * χ (p : ZMod q)) +
      ∑ n ∈ highPrimePowFinset N,
        (gl2VonMangoldtChi q χ f.1 n / (Real.sqrt n : ℂ)) * k_test (Real.log n) := by
  dsimp only
  set N : ℕ := ⌈Real.exp R_supp⌉₊
  set D₁ : ℕ := Nat.clog 2 (N + 1)
  set D₂ : ℕ := Nat.clog 2 (Nat.sqrt N + 1)
  set term : ℕ → ℂ := fun n => (gl2VonMangoldtChi q χ f.1 n / (Real.sqrt n : ℂ)) * k_test (Real.log n)
  have hvan : ∀ n : ℕ, n ∉ Finset.Icc 2 N → term n = 0 := fun n hn => by
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
    rcases hn with hlt | hgt
    · have h0 : gl2VonMangoldtChi q χ f.1 n = 0 := by
        interval_cases n <;> simp [gl2VonMangoldtChi, not_isPrimePow_zero, not_isPrimePow_one]
      simp [term, h0]
    · have hn_gt : Real.exp R_supp < (n : ℝ) :=
        lt_of_le_of_lt (Nat.le_ceil (Real.exp R_supp)) (by exact_mod_cast hgt)
      have hlog_gt : R_supp < Real.log (n : ℝ) := by
        rw [← Real.log_exp R_supp]
        exact Real.log_lt_log (Real.exp_pos _) hn_gt
      have hk0 : k_test (Real.log (n : ℝ)) = 0 :=
        hsupp (Real.log (n : ℝ)) (lt_of_lt_of_le hlog_gt (le_abs_self _))
      simp [term, hk0]
  have htsum_fin : (∑' n : ℕ, term n) = ∑ n ∈ Finset.Icc 2 N, term n := tsum_eq_sum hvan
  set P₁ : Finset ℕ := (Finset.Icc 2 N).filter (fun n => IsPrimePow n ∧ n.factorization n.minFac = 1)
  set P₂ : Finset ℕ := (Finset.Icc 2 N).filter (fun n => IsPrimePow n ∧ n.factorization n.minFac = 2)
  set P₃ : Finset ℕ := highPrimePowFinset N
  have hPP : ∑ n ∈ Finset.Icc 2 N, term n = ∑ n ∈ (Finset.Icc 2 N).filter IsPrimePow, term n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hpp : IsPrimePow n
    · simp [hpp]
    · simp [term, gl2VonMangoldtChi, hpp]
  have hpart : (Finset.Icc 2 N).filter IsPrimePow = (P₁ ∪ P₂) ∪ P₃ := by
    ext n
    simp only [P₁, P₂, P₃, highPrimePowFinset, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hIcc, hpp⟩
      have hne1 : n ≠ 1 := by have := (Finset.mem_Icc.mp hIcc).1; omega
      have hne0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hIcc).1; omega
      have hpos : 0 < n.factorization n.minFac :=
        Nat.Prime.factorization_pos_of_dvd (Nat.minFac_prime hne1) hne0 (Nat.minFac_dvd n)
      by_cases h1 : n.factorization n.minFac = 1
      · exact Or.inl (Or.inl ⟨hIcc, hpp, h1⟩)
      · by_cases h2 : n.factorization n.minFac = 2
        · exact Or.inl (Or.inr ⟨hIcc, hpp, h2⟩)
        · exact Or.inr ⟨hIcc, hpp, by omega⟩
    · rintro ((⟨hIcc, hpp, _⟩ | ⟨hIcc, hpp, _⟩) | ⟨hIcc, hpp, _⟩) <;> exact ⟨hIcc, hpp⟩
  have hd12 : Disjoint P₁ P₂ := Finset.disjoint_left.mpr fun n h1 h2 => by
    have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; omega
  have hd123 : Disjoint (P₁ ∪ P₂) P₃ := Finset.disjoint_left.mpr fun n h12 h3 => by
    have h3' := (Finset.mem_filter.mp h3).2.2
    rcases Finset.mem_union.mp h12 with h1 | h2
    · have := (Finset.mem_filter.mp h1).2.2; omega
    · have := (Finset.mem_filter.mp h2).2.2; omega
  have hsplit3 : ∑ n ∈ Finset.Icc 2 N, term n =
      (∑ n ∈ P₁, term n) + (∑ n ∈ P₂, term n) + (∑ n ∈ P₃, term n) := by
    rw [hPP, hpart, Finset.sum_union hd123, Finset.sum_union hd12]
  have hP₁_eq : P₁ = (Finset.Icc 2 N).filter Nat.Prime := by
    ext n; simp only [P₁, Finset.mem_filter]
    constructor
    · rintro ⟨hIcc, hpp, hfac1⟩
      obtain ⟨p, r, hp', hr, rfl⟩ := hpp
      have hp : p.Prime := Nat.prime_iff.mpr hp'
      have hmf : (p ^ r).minFac = p := by
        have hmp : (p ^ r).minFac.Prime := Nat.minFac_prime (by have := one_lt_pow₀ hp.one_lt hr.ne'; omega)
        exact (Nat.prime_dvd_prime_iff_eq hmp hp).mp (hmp.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ r)))
      rw [hmf, hp.factorization_pow, Finsupp.single_eq_same] at hfac1
      subst hfac1; exact ⟨hIcc, by simpa using hp⟩
    · rintro ⟨hIcc, hp⟩
      exact ⟨hIcc, hp.isPrimePow, by rw [hp.minFac_eq, hp.factorization_self]⟩
  have hsum1 : ∑ n ∈ P₁, term n =
      ∑ d ∈ Finset.range D₁, ∑ p ∈ dyadicPrimeShell d, efPrimeWeight k_test p * normHeckeCoeffGamma1 f.1 p := by
    have hdyad := sum_Ico_one_pow_two_eq_dyadic D₁ (fun p : ℕ => if p.Prime then term p else 0)
    have hLHS_eq : ∑ n ∈ P₁, term n = ∑ p ∈ Finset.Ico 1 (2 ^ D₁), if p.Prime then term p else 0 := by
      rw [hP₁_eq, Finset.sum_filter]
      refine Finset.sum_subset (fun p hp => Finset.mem_Ico.mpr ?_) (fun p _ hpNot => ?_)
      · have hIcc := Finset.mem_Icc.mp hp
        have hlt : N + 1 ≤ 2 ^ D₁ := Nat.le_pow_clog (by norm_num) (N + 1)
        exact ⟨by omega, by omega⟩
      · by_cases hpr : p.Prime
        · simp [hpr, hvan p hpNot]
        · simp [hpr]
    rw [hLHS_eq, hdyad]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [dyadicPrimeShell, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hpr : p.Prime
    · simp only [hpr, ↓reduceIte, term, gl2VonMangoldtChi_prime q χ f.1 hpr, efPrimeWeight]; ring
    · simp [hpr]
  have hP₂_eq : P₂ = ((Finset.Icc 2 (Nat.sqrt N)).filter Nat.Prime).image (fun p => p ^ 2) := by
    ext n; simp only [P₂, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hIcc, hpp, hfac2⟩
      obtain ⟨p, r, hp', hr, rfl⟩ := hpp
      have hp : p.Prime := Nat.prime_iff.mpr hp'
      have hmf : (p ^ r).minFac = p := by
        have hmp : (p ^ r).minFac.Prime := Nat.minFac_prime (by have := one_lt_pow₀ hp.one_lt hr.ne'; omega)
        exact (Nat.prime_dvd_prime_iff_eq hmp hp).mp (hmp.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ r)))
      rw [hmf, hp.factorization_pow, Finsupp.single_eq_same] at hfac2
      subst hfac2
      refine ⟨p, ⟨Finset.mem_Icc.mpr ⟨hp.two_le, Nat.le_sqrt.mpr ?_⟩, hp⟩, rfl⟩
      have := (Finset.mem_Icc.mp hIcc).2; nlinarith
    · rintro ⟨p, ⟨hIcc, hp⟩, rfl⟩
      have hp2_le : p ^ 2 ≤ N := by have := Nat.le_sqrt.mp (Finset.mem_Icc.mp hIcc).2; nlinarith
      have hp2_ge2 : 2 ≤ p ^ 2 := by have := hp.two_le; nlinarith
      have hmf : (p ^ 2).minFac = p := by
        have hmp : (p ^ 2).minFac.Prime := Nat.minFac_prime (by have := hp.two_le; nlinarith)
        exact (Nat.prime_dvd_prime_iff_eq hmp hp).mp (hmp.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ 2)))
      exact ⟨Finset.mem_Icc.mpr ⟨hp2_ge2, hp2_le⟩, hp.isPrimePow.pow (by norm_num),
        by rw [hmf, hp.factorization_pow, Finsupp.single_eq_same]⟩
  have hsum2 : ∑ n ∈ P₂, term n =
      (∑ d ∈ Finset.range D₂, ∑ p ∈ dyadicPrimeShell d,
        efPrimeSqWeight k_test p * normHeckeCoeffGamma1 f.1 (p ^ 2)) -
      (∑ d ∈ Finset.range D₂, ∑ p ∈ dyadicPrimeShell d,
        efPrimeSqWeight k_test p * χ (p : ZMod q)) := by
    have hinj : Set.InjOn (fun p : ℕ => p ^ 2) ((Finset.Icc 2 (Nat.sqrt N)).filter Nat.Prime : Set ℕ) :=
      fun a _ b _ hab => by nlinarith
    have hdyad := sum_Ico_one_pow_two_eq_dyadic D₂ (fun p : ℕ => if p.Prime then term (p ^ 2) else 0)
    have hLHS_eq : ∑ n ∈ P₂, term n = ∑ p ∈ Finset.Ico 1 (2 ^ D₂), if p.Prime then term (p ^ 2) else 0 := by
      rw [hP₂_eq, Finset.sum_image hinj, Finset.sum_filter]
      refine Finset.sum_subset (fun p hp => Finset.mem_Ico.mpr ?_) (fun p _ hpNot => ?_)
      · have hIcc := Finset.mem_Icc.mp hp
        have hlt : Nat.sqrt N + 1 ≤ 2 ^ D₂ := Nat.le_pow_clog (by norm_num) (Nat.sqrt N + 1)
        exact ⟨by omega, by omega⟩
      · by_cases hpr : p.Prime
        · have hp2_not : p ^ 2 ∉ Finset.Icc 2 N := fun hmem => hpNot <| Finset.mem_Icc.mpr
            ⟨hpr.two_le, Nat.le_sqrt.mpr (by have := (Finset.mem_Icc.mp hmem).2; nlinarith)⟩
          simp [hpr, hvan (p ^ 2) hp2_not]
        · simp [hpr]
    rw [hLHS_eq, hdyad, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_sub_distrib, dyadicPrimeShell, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hpr : p.Prime
    · simp only [hpr, ↓reduceIte, term, gl2VonMangoldtChi_prime_sq hf hpr, efPrimeSqWeight]
      have hsq : Real.sqrt ((p ^ 2 : ℕ) : ℝ) = (p : ℝ) := by push_cast; exact Real.sqrt_sq (Nat.cast_nonneg p)
      rw [hsq, Complex.ofReal_natCast]; ring
    · simp [hpr]
  rw [htsum_fin, hsplit3, hsum1, hsum2]; ring

/-! ## 2. Unconditional Zero-Deligne `Gamma1ExplicitFormulaInput` Constructor (`ALL k ≥ 2`) -/

/-- Exact zero-Deligne remainder term for `gamma1ExplicitFormulaInput_unconditional`:
level-shift `(log (q / Q)) · (k_test 0 / 2)` minus the higher prime-power tail `p^r` (`r ≥ 3`). -/
def gamma1EFRemainder (Q : ℕ) (R_supp : ℝ) (k_test : ℝ → ℂ)
    {k : ℕ} {Qset : Finset ℕ} (B : Gamma1CuspBasis k Qset)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (i : B.ι q χ) : ℂ :=
  ((Real.log ((q : ℝ) / (Q : ℝ)) : ℝ) : ℂ) * ((1 / 2 : ℂ) * k_test 0) -
    ∑ n ∈ highPrimePowFinset ⌈Real.exp R_supp⌉₊,
      (gl2VonMangoldtChi q χ (B.b q χ i).1 n / (Real.sqrt n : ℂ)) * k_test (Real.log n)

/-- Pointwise zero-Deligne (`τ(n) √n`) remainder cap `C_rem` for `gamma1ExplicitFormulaInput_unconditional`. -/
def gamma1EFRemBound (R_supp : ℝ) (k_test : ℝ → ℂ) : ℝ :=
  Real.log 2 * ‖k_test 0‖ / 2 +
    ∑ n ∈ highPrimePowFinset ⌈Real.exp R_supp⌉₊, 2 * Λ n * ‖k_test (Real.log n)‖

/-- **UNCONDITIONAL ZERO-DELIGNE CONSTRUCTOR OF `Gamma1ExplicitFormulaInput` (`ALL k ≥ 2`):**
Constructs a genuine pure-Mathlib inhabitant of `Gamma1ExplicitFormulaInput k Qset B` directly from
`nebentypus_weil_explicit_formula_halfSplit` + `archTermGamma1_sub_eq` + `gamma1_vonMangoldt_tsum_split`,
with **ZERO** Deligne, **ZERO** Weil Kloosterman, **ZERO** QLS, and **ZERO** Rankin–Selberg strip FE! -/
def gamma1ExplicitFormulaInput_unconditional {k Q : ℕ} (hk : 2 ≤ k) (hQ : 1 ≤ Q)
    {Qset : Finset ℕ} (hQsub : Qset ⊆ Finset.Ico Q (2 * Q))
    (B : Gamma1CuspBasis k Qset)
    (hB_new : ∀ q ∈ Qset, ∀ [NeZero q], ∀ χ ∈ primParityChars q k, ∀ i : B.ι q χ,
      IsNebentypusHeckeNewform q (k : ℤ) χ (B.b q χ i))
    {k_test : ℝ → ℂ} (hk2 : ContDiff ℝ 2 k_test) (hkc : HasCompactSupport k_test)
    {R_supp M_test : ℝ} (hR_supp : 0 ≤ R_supp) (hM_test : 0 ≤ M_test)
    (hsupp : ∀ u : ℝ, R_supp < |u| → k_test u = 0) (hM_bd : ∀ u : ℝ, ‖k_test u‖ ≤ M_test) :
    Gamma1ExplicitFormulaInput k Qset B where
  unitaryMainTerm := archTermGamma1 Q (k : ℤ) (halfSplitTest k_test)
  oneLevelDensity := fun q _ χ i =>
    ∑' ρ : Gamma1ZeroCarrier q (by omega) (B.b q χ i).1,
      (analyticOrderNatAt (completedLStdGamma1 q (by omega) (B.b q χ i).1) ρ.1 : ℂ) *
        Zeta23.WeilEF.Hfn (halfSplitTest k_test) ρ.1
  D₁ := Nat.clog 2 (⌈Real.exp R_supp⌉₊ + 1)
  S₁ := dyadicPrimeShell
  hS₁ := fun d _ => dyadicPrimeShell_subset d
  hS₁_ge2 := fun _ _ _ hp => dyadicPrimeShell_ge_two hp
  α₁ := efPrimeWeight k_test
  C_α₁ := R_supp * M_test
  hC_α₁ := mul_nonneg hR_supp hM_test
  hα₁_bd := fun _ _ _ hp => norm_efPrimeWeight_le hR_supp hM_test hsupp hM_bd hp
  D₂ := Nat.clog 2 (Nat.sqrt ⌈Real.exp R_supp⌉₊ + 1)
  S₂ := dyadicPrimeShell
  hS₂ := fun d _ => dyadicPrimeShell_subset d
  hS₂_ge2 := fun _ _ _ hp => dyadicPrimeShell_ge_two hp
  α₂ := efPrimeSqWeight k_test
  C_α₂ := (R_supp / 2) * M_test
  hC_α₂ := by positivity
  hα₂_bd := fun _ _ _ hp => norm_efPrimeSqWeight_le hR_supp hM_test hsupp hM_bd hp
  rem := gamma1EFRemainder Q R_supp k_test B
  C_rem := gamma1EFRemBound R_supp k_test
  hC_rem := by
    unfold gamma1EFRemBound
    refine add_nonneg (by have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); positivity) ?_
    exact Finset.sum_nonneg fun n _ => by have := ArithmeticFunction.vonMangoldt_nonneg (n := n); positivity
  hrem_bd := fun q hq _ χ hχ i => by
    have hq_Ico := Finset.mem_Ico.mp (hQsub hq)
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hlog_nn : 0 ≤ Real.log ((q : ℝ) / (Q : ℝ)) :=
      Real.log_nonneg ((one_le_div hQ_pos).mpr (by exact_mod_cast hq_Ico.1))
    have hlog_le : Real.log ((q : ℝ) / (Q : ℝ)) ≤ Real.log 2 :=
      Real.log_le_log (div_pos hq_pos hQ_pos) ((div_le_iff₀ hQ_pos).mpr (by exact_mod_cast hq_Ico.2.le))
    have harch_bd : ‖((Real.log ((q : ℝ) / (Q : ℝ)) : ℝ) : ℂ) * ((1 / 2 : ℂ) * k_test 0)‖ ≤
        Real.log 2 * ‖k_test 0‖ / 2 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nn,
        show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      calc Real.log ((q : ℝ) / (Q : ℝ)) * (1 / 2 * ‖k_test 0‖)
          ≤ Real.log 2 * (1 / 2 * ‖k_test 0‖) := mul_le_mul_of_nonneg_right hlog_le (by positivity)
        _ = Real.log 2 * ‖k_test 0‖ / 2 := by ring
    have htail_bd : ‖∑ n ∈ highPrimePowFinset ⌈Real.exp R_supp⌉₊,
        (gl2VonMangoldtChi q χ (B.b q χ i).1 n / (Real.sqrt n : ℂ)) * k_test (Real.log n)‖ ≤
        ∑ n ∈ highPrimePowFinset ⌈Real.exp R_supp⌉₊, 2 * Λ n * ‖k_test (Real.log n)‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hsq_pos.le]
      have hvm := norm_gl2VonMangoldtChi_le_two_sqrt_mul_vonMangoldt (hB_new q hq χ hχ i).toIsNebentypusHeckeEigenform n
      have hdiv : ‖gl2VonMangoldtChi q χ (B.b q χ i).1 n‖ / Real.sqrt (n : ℝ) ≤ 2 * Λ n := by
        rw [div_le_iff₀ hsq_pos]; linarith
      exact mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
    unfold gamma1EFRemainder gamma1EFRemBound
    exact (norm_sub_le _ _).trans (add_le_add harch_bd htail_bd)
  explicit_formula := fun q hq _ χ hχ i => by
    have : NeZero Q := ⟨by omega⟩
    have hf := hB_new q hq χ hχ i
    have hEF := nebentypus_weil_explicit_formula_halfSplit (by exact_mod_cast hk) hf hk2 hkc
    have harch := archTermGamma1_sub_eq (q := q) (Q := Q) (k := (k : ℤ)) (by exact_mod_cast hk)
      (contDiff_halfSplitTest hk2) (hasCompactSupport_halfSplitTest hkc)
    rw [halfSplitTest_zero] at harch
    have hsplit := gamma1_vonMangoldt_tsum_split hf.toIsNebentypusHeckeEigenform hsupp
    dsimp only [gamma1EFRemainder]
    rw [hEF, hsplit]
    linear_combination harch

/-- Exact remainder formula for `gamma1ExplicitFormulaInput_unconditional` (exported for the formalization). -/
lemma gamma1ExplicitFormulaInput_unconditional_rem_eq {k Q : ℕ} (hk : 2 ≤ k) (hQ : 1 ≤ Q)
    {Qset : Finset ℕ} (hQsub : Qset ⊆ Finset.Ico Q (2 * Q)) (B : Gamma1CuspBasis k Qset)
    (hB_new : ∀ q ∈ Qset, ∀ [NeZero q], ∀ χ ∈ primParityChars q k, ∀ i : B.ι q χ,
      IsNebentypusHeckeNewform q (k : ℤ) χ (B.b q χ i))
    {k_test : ℝ → ℂ} (hk2 : ContDiff ℝ 2 k_test) (hkc : HasCompactSupport k_test)
    {R_supp M_test : ℝ} (hR_supp : 0 ≤ R_supp) (hM_test : 0 ≤ M_test)
    (hsupp : ∀ u : ℝ, R_supp < |u| → k_test u = 0) (hM_bd : ∀ u : ℝ, ‖k_test u‖ ≤ M_test)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (i : B.ι q χ) :
    (gamma1ExplicitFormulaInput_unconditional hk hQ hQsub B hB_new hk2 hkc hR_supp hM_test hsupp hM_bd).rem q χ i =
      ((Real.log ((q : ℝ) / (Q : ℝ)) : ℝ) : ℂ) * ((1 / 2 : ℂ) * k_test 0) -
        ∑ n ∈ highPrimePowFinset ⌈Real.exp R_supp⌉₊,
          (gl2VonMangoldtChi q χ (B.b q χ i).1 n / (Real.sqrt n : ℂ)) * k_test (Real.log n) := rfl

/-! ## 3. Immediate `k ≥ 3` Zero-Deligne Family-Level `(-3, 3)` Corollaries -/

/-- **UNCONDITIONAL ZERO-DELIGNE `(-3, 3)` 1-LEVEL DENSITY COROLLARY (`ALL k ≥ 3`, Half-Split):**
Plugs `gamma1ExplicitFormulaInput_unconditional` directly into `gamma1_one_level_density_sigma_three`! -/
theorem gamma1_one_level_density_sigma_three_unconditional {k Q : ℕ} (hk : 3 ≤ k) (hQ : 1 ≤ Q)
    {Qset : Finset ℕ} (hQsub : Qset ⊆ Finset.Ico Q (2 * Q))
    {C_W M_fam chiTermBound : ℝ} (hCW : 0 ≤ C_W) (W : ℕ → ℂ)
    (hW_bd : ∀ q ∈ Qset, ‖W q‖ ≤ C_W / (Q : ℝ) ^ 2)
    (B : Gamma1CuspBasis k Qset)
    (hB_new : ∀ q ∈ Qset, ∀ [NeZero q], ∀ χ ∈ primParityChars q k, ∀ i : B.ι q χ,
      IsNebentypusHeckeNewform q (k : ℤ) χ (B.b q χ i))
    {k_test : ℝ → ℂ} (hk2 : ContDiff ℝ 2 k_test) (hkc : HasCompactSupport k_test)
    {R_supp M_test : ℝ} (hR_supp : 0 ≤ R_supp) (hM_test : 0 ≤ M_test)
    (hsupp : ∀ u : ℝ, R_supp < |u| → k_test u = 0) (hM_bd : ∀ u : ℝ, ‖k_test u‖ ≤ M_test)
    (hM_fam : gamma1FamilyAbsMass B W ≤ M_fam)
    (hchi_bd : ‖gamma1FamilySum B W 1 (fun q _ χ _ =>
      ∑ d ∈ Finset.range (Nat.clog 2 (Nat.sqrt ⌈Real.exp R_supp⌉₊ + 1)),
        ∑ p ∈ dyadicPrimeShell d, efPrimeSqWeight k_test p * χ (p : ZMod q))‖ ≤ chiTermBound) :
    ‖gamma1FamilySum B W 1 (fun q _ χ i =>
      (∑' ρ : Gamma1ZeroCarrier q (by omega) (B.b q χ i).1,
        (analyticOrderNatAt (completedLStdGamma1 q (by omega) (B.b q χ i).1) ρ.1 : ℂ) *
          Zeta23.WeilEF.Hfn (halfSplitTest k_test) ρ.1) -
        archTermGamma1 Q (k : ℤ) (halfSplitTest k_test))‖ ≤
      (∑ d ∈ Finset.range (Nat.clog 2 (⌈Real.exp R_supp⌉₊ + 1)),
        gamma1OffDiagConst k * C_W * (R_supp * M_test) * ((d : ℝ) + 1) *
          Real.sqrt ((2 ^ d : ℕ) : ℝ) * (Q : ℝ) ^ (-(3 / 2 : ℝ))) +
      (∑ d ∈ Finset.range (Nat.clog 2 (Nat.sqrt ⌈Real.exp R_supp⌉₊ + 1)),
        4 * gamma1OffDiagConst k * C_W * ((R_supp / 2) * M_test) * (2 * (d : ℝ) + 2) *
          Real.sqrt ((2 ^ d : ℕ) : ℝ) * (Q : ℝ) ^ (-(3 / 2 : ℝ))) +
      chiTermBound + gamma1EFRemBound R_supp k_test * M_fam :=
  gamma1_one_level_density_sigma_three hk hQ hQsub hCW W hW_bd B
    (gamma1ExplicitFormulaInput_unconditional (by omega) hQ hQsub B hB_new hk2 hkc hR_supp hM_test hsupp hM_bd)
    hM_fam hchi_bd

private lemma gamma1FamilySum_conj_eq {k : ℕ} {Qset : Finset ℕ} (B : Gamma1CuspBasis k Qset)
    (W : ℕ → ℂ) (F : (q : ℕ) → [NeZero q] → (χ : DirichletCharacter ℂ q) → B.ι q χ → ℂ) :
    gamma1FamilySum B W 1 (fun q _ χ i => conj (F q χ i)) =
      conj (gamma1FamilySum B (fun q => conj (W q)) 1 F) := by
  unfold gamma1FamilySum
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs with hq
  · simp
  · let : NeZero q := ⟨hq⟩
    rw [map_mul, Complex.conj_conj, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [map_mul, Nat.cast_one, map_one, map_one, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, Complex.conj_ofReal]

/-- **UNCONDITIONAL ZERO-DELIGNE FULL EVEN REAL-VALUED `(-3, 3)` 1-LEVEL DENSITY COROLLARY (`ALL k ≥ 3`):**
Lifts `gamma1_one_level_density_sigma_three_unconditional` from `halfSplitTest k_test` to the **FULL**
centered zero sum `∑' ρ, m_ρ Hfn(k_test)(ρ) - archTermGamma1 Q k k_test` for every even real-valued
`k_test ∈ C_c²(ℝ)` via `nebentypus_weil_explicit_formula_even_real`! -/
theorem gamma1_full_even_one_level_density_sigma_three_unconditional {k Q : ℕ} (hk : 3 ≤ k) (hQ : 1 ≤ Q)
    {Qset : Finset ℕ} (hQsub : Qset ⊆ Finset.Ico Q (2 * Q))
    {C_W M_fam chiTermBound : ℝ} (hCW : 0 ≤ C_W) (W : ℕ → ℂ)
    (hW_bd : ∀ q ∈ Qset, ‖W q‖ ≤ C_W / (Q : ℝ) ^ 2)
    (B : Gamma1CuspBasis k Qset)
    (hB_new : ∀ q ∈ Qset, ∀ [NeZero q], ∀ χ ∈ primParityChars q k, ∀ i : B.ι q χ,
      IsNebentypusHeckeNewform q (k : ℤ) χ (B.b q χ i))
    {k_test : ℝ → ℂ} (hk2 : ContDiff ℝ 2 k_test) (hkc : HasCompactSupport k_test)
    (heven : ∀ u : ℝ, k_test (-u) = k_test u) (hreal : ∀ u : ℝ, conj (k_test u) = k_test u)
    {R_supp M_test : ℝ} (hR_supp : 0 ≤ R_supp) (hM_test : 0 ≤ M_test)
    (hsupp : ∀ u : ℝ, R_supp < |u| → k_test u = 0) (hM_bd : ∀ u : ℝ, ‖k_test u‖ ≤ M_test)
    (hM_fam : gamma1FamilyAbsMass B W ≤ M_fam)
    (hchi_bd : ‖gamma1FamilySum B W 1 (fun q _ χ _ =>
      ∑ d ∈ Finset.range (Nat.clog 2 (Nat.sqrt ⌈Real.exp R_supp⌉₊ + 1)),
        ∑ p ∈ dyadicPrimeShell d, efPrimeSqWeight k_test p * χ (p : ZMod q))‖ ≤ chiTermBound)
    (hchi_conj_bd : ‖gamma1FamilySum B (fun q => conj (W q)) 1 (fun q _ χ _ =>
      ∑ d ∈ Finset.range (Nat.clog 2 (Nat.sqrt ⌈Real.exp R_supp⌉₊ + 1)),
        ∑ p ∈ dyadicPrimeShell d, efPrimeSqWeight k_test p * χ (p : ZMod q))‖ ≤ chiTermBound) :
    ‖gamma1FamilySum B W 1 (fun q _ χ i =>
      (∑' ρ : Gamma1ZeroCarrier q (by omega) (B.b q χ i).1,
        (analyticOrderNatAt (completedLStdGamma1 q (by omega) (B.b q χ i).1) ρ.1 : ℂ) *
          Zeta23.WeilEF.Hfn k_test ρ.1) -
        archTermGamma1 Q (k : ℤ) k_test)‖ ≤
      2 * ((∑ d ∈ Finset.range (Nat.clog 2 (⌈Real.exp R_supp⌉₊ + 1)),
        gamma1OffDiagConst k * C_W * (R_supp * M_test) * ((d : ℝ) + 1) *
          Real.sqrt ((2 ^ d : ℕ) : ℝ) * (Q : ℝ) ^ (-(3 / 2 : ℝ))) +
      (∑ d ∈ Finset.range (Nat.clog 2 (Nat.sqrt ⌈Real.exp R_supp⌉₊ + 1)),
        4 * gamma1OffDiagConst k * C_W * ((R_supp / 2) * M_test) * (2 * (d : ℝ) + 2) *
          Real.sqrt ((2 ^ d : ℕ) : ℝ) * (Q : ℝ) ^ (-(3 / 2 : ℝ))) +
      chiTermBound + gamma1EFRemBound R_supp k_test * M_fam) := by
  have : NeZero Q := ⟨by omega⟩
  set Dplus : (q : ℕ) → [NeZero q] → (χ : DirichletCharacter ℂ q) → B.ι q χ → ℂ := fun q _ χ i =>
    (∑' ρ : Gamma1ZeroCarrier q (by omega) (B.b q χ i).1,
      (analyticOrderNatAt (completedLStdGamma1 q (by omega) (B.b q χ i).1) ρ.1 : ℂ) *
        Zeta23.WeilEF.Hfn (halfSplitTest k_test) ρ.1) -
      archTermGamma1 Q (k : ℤ) (halfSplitTest k_test)
  have hcongr : gamma1FamilySum B W 1 (fun q _ χ i =>
      (∑' ρ : Gamma1ZeroCarrier q (by omega) (B.b q χ i).1,
        (analyticOrderNatAt (completedLStdGamma1 q (by omega) (B.b q χ i).1) ρ.1 : ℂ) *
          Zeta23.WeilEF.Hfn k_test ρ.1) - archTermGamma1 Q (k : ℤ) k_test) =
      gamma1FamilySum B W 1 Dplus + gamma1FamilySum B W 1 (fun q _ χ i => conj (Dplus q χ i)) := by
    rw [← gamma1FamilySum_add]
    exact gamma1FamilySum_congr B W 1 fun q hq _ χ hχ i =>
      nebentypus_weil_explicit_formula_even_real (q := q) (Q := Q) (by exact_mod_cast (by omega : 2 ≤ k))
        (hB_new q hq χ hχ i) hk2 hkc heven hreal
  have h1 := gamma1_one_level_density_sigma_three_unconditional hk hQ hQsub hCW W hW_bd B hB_new
    hk2 hkc hR_supp hM_test hsupp hM_bd hM_fam hchi_bd
  have hW_conj : ∀ q ∈ Qset, ‖conj (W q)‖ ≤ C_W / (Q : ℝ) ^ 2 := fun q hq => by
    rw [Complex.norm_conj]; exact hW_bd q hq
  have hM_conj : gamma1FamilyAbsMass B (fun q => conj (W q)) ≤ M_fam := by
    have : gamma1FamilyAbsMass B (fun q => conj (W q)) = gamma1FamilyAbsMass B W := by
      unfold gamma1FamilyAbsMass; refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs <;> simp
    rwa [this]
  have h2 := gamma1_one_level_density_sigma_three_unconditional hk hQ hQsub hCW (fun q => conj (W q)) hW_conj B hB_new
    hk2 hkc hR_supp hM_test hsupp hM_bd hM_conj hchi_conj_bd
  rw [hcongr, gamma1FamilySum_conj_eq]
  calc ‖gamma1FamilySum B W 1 Dplus + conj (gamma1FamilySum B (fun q => conj (W q)) 1 Dplus)‖
      ≤ ‖gamma1FamilySum B W 1 Dplus‖ + ‖conj (gamma1FamilySum B (fun q => conj (W q)) 1 Dplus)‖ := norm_add_le _ _
    _ = ‖gamma1FamilySum B W 1 Dplus‖ + ‖gamma1FamilySum B (fun q => conj (W q)) 1 Dplus‖ := by rw [Complex.norm_conj]
    _ ≤ _ := by linarith

/-! ## 4. Live Non-Vacuous Witnesses (`q = 5` Primitive Parity + Live `Δ` Basis + Nonzero `quinticBump`) -/

/-- Live 1-dimensional orthogonal Hecke newform basis `B_Δ : Gamma1CuspBasis 12 {1}` on the
NONEMPTY primitive-character domain `1 ∈ primParityChars 1 12` spanned by Ramanujan's `Δ`. -/
def discriminantBasis : Gamma1CuspBasis 12 {1} where
  ι := fun q _ _ => if q = 1 then Fin 1 else PEmpty
  instFintype := fun q _ _ => by split_ifs <;> infer_instance
  b := fun q _ χ i =>
    if hq : q = 1 then by
      subst hq
      have hχ : χ = 1 := Subsingleton.elim χ 1
      subst hχ
      exact discriminantNebentypus
    else by
      simp only [hq, ↓reduceIte] at i
      exact PEmpty.elim i
  hne := fun q hq _ χ _ _ => by
    have hq1 : q = 1 := Finset.mem_singleton.mp hq
    subst hq1
    have hχ : χ = 1 := Subsingleton.elim χ 1
    subst hχ
    simp only [↓reduceDIte]
    intro h0
    have h1 := congrArg (fun g : nebentypusSubmodule 1 12 1 => RamanujanPeterssonNebentypus.coeff g.1 1) h0
    have hc1 := isNebentypusHeckeNewform_discriminantGamma1.coeff_one
    rw [hc1] at h1
    have hzero : RamanujanPeterssonNebentypus.coeff (0 : CuspForm (Gamma1 1) 12) 1 = 0 := by
      have h0_eq : (0 : CuspForm (Gamma1 1) 12) = (0 : ℂ) • discriminantGamma1 := (zero_smul ℂ _).symm
      rw [h0_eq]
      unfold RamanujanPeterssonNebentypus.coeff
      rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_gamma1 1),
        PowerSeries.coeff_smul, smul_eq_mul, zero_mul]
    exact one_ne_zero (h1.trans hzero)
  h1 := fun q hq _ χ _ _ => by
    have hq1 : q = 1 := Finset.mem_singleton.mp hq
    subst hq1
    have hχ : χ = 1 := Subsingleton.elim χ 1
    subst hχ
    simpa only [↓reduceDIte] using isNebentypusHeckeNewform_discriminantGamma1.coeff_one
  horth := fun q hq _ χ _ i j hij => by
    have hq1 : q = 1 := Finset.mem_singleton.mp hq
    subst hq1
    have hsub : Subsingleton (if (1 : ℕ) = 1 then Fin 1 else PEmpty) := by simp; infer_instance
    exact absurd (@Subsingleton.elim _ hsub i j) hij
  hspan := fun q hq _ χ _ => by
    have hq1 : q = 1 := Finset.mem_singleton.mp hq
    subst hq1
    have hχ : χ = 1 := Subsingleton.elim χ 1
    subst hχ
    rw [eq_top_iff]
    intro g _
    obtain ⟨c, hc⟩ := eq_smul_discriminantGamma1 g.1
    have hgeq : g = c • discriminantNebentypus := Subtype.ext hc
    rw [hgeq]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨(⟨0, by decide⟩ : if (1 : ℕ) = 1 then Fin 1 else PEmpty), by simp⟩)

/-- **Master Non-Vacuous End-to-End Witness (ZERO `Qset = {2}`, ZERO Deligne!):**
Simultaneously certifies:
1. Nonemptiness of primitive parity character domains at `q = 5` for BOTH parities (`k = 3` odd, `k = 4` even)
   and at `q = 1, k = 12` (`1 ∈ primParityChars 1 12`);
2. Live nonzero cusp-form basis `discriminantBasis` with `Nonempty (discriminantBasis.ι 1 1)` and `Δ ≠ 0`;
3. Live nonzero even real-valued `C_c²(ℝ)` test function `quinticBump` (`quinticBump 0 = 1 ≠ 0`);
4. Full unconditional zero-Deligne `(-3, 3)` family-level 1-level density inequality
   `gamma1_full_even_one_level_density_sigma_three_unconditional` instantiated on `discriminantBasis` + `quinticBump`! -/
example :
    (primParityChars 5 3).Nonempty ∧
    (primParityChars 5 4).Nonempty ∧
    (primParityChars 1 12).Nonempty ∧
    Nonempty (discriminantBasis.ι 1 1) ∧
    quinticBump 0 = 1 ∧
    ‖gamma1FamilySum discriminantBasis (fun _ => (1 : ℂ)) 1 (fun q _ χ i =>
      (∑' ρ : Gamma1ZeroCarrier q (by decide) (discriminantBasis.b q χ i).1,
        (analyticOrderNatAt (completedLStdGamma1 q (by decide) (discriminantBasis.b q χ i).1) ρ.1 : ℂ) *
          Zeta23.WeilEF.Hfn quinticBump ρ.1) -
        archTermGamma1 1 12 quinticBump)‖ ≤
      2 * ((∑ d ∈ Finset.range (Nat.clog 2 (⌈Real.exp (3 / 2 : ℝ)⌉₊ + 1)),
        gamma1OffDiagConst 12 * 1 * ((3 / 2 : ℝ) * 1) * ((d : ℝ) + 1) *
          Real.sqrt ((2 ^ d : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) +
      (∑ d ∈ Finset.range (Nat.clog 2 (Nat.sqrt ⌈Real.exp (3 / 2 : ℝ)⌉₊ + 1)),
        4 * gamma1OffDiagConst 12 * 1 * (((3 / 2 : ℝ) / 2) * 1) * (2 * (d : ℝ) + 2) *
          Real.sqrt ((2 ^ d : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) +
      ‖gamma1FamilySum discriminantBasis (fun _ => (1 : ℂ)) 1 (fun q _ χ _ =>
        ∑ d ∈ Finset.range (Nat.clog 2 (Nat.sqrt ⌈Real.exp (3 / 2 : ℝ)⌉₊ + 1)),
          ∑ p ∈ dyadicPrimeShell d, efPrimeSqWeight quinticBump p * χ (p : ZMod q))‖ +
      gamma1EFRemBound (3 / 2 : ℝ) quinticBump *
        gamma1FamilyAbsMass discriminantBasis (fun _ => (1 : ℂ))) := by
  have hQsub : ({1} : Finset ℕ) ⊆ Finset.Ico 1 (2 * 1) := by decide
  have hB_new : ∀ q ∈ ({1} : Finset ℕ), ∀ [NeZero q], ∀ χ ∈ primParityChars q 12,
      ∀ i : discriminantBasis.ι q χ, IsNebentypusHeckeNewform q (12 : ℤ) χ (discriminantBasis.b q χ i) := by
    intro q hq _ χ _ _
    have hq1 : q = 1 := Finset.mem_singleton.mp hq
    subst hq1
    have hχ : χ = 1 := Subsingleton.elim χ 1
    subst hχ
    simpa only [discriminantBasis, ↓reduceDIte] using isNebentypusHeckeNewform_discriminantGamma1
  have hsupp : ∀ u : ℝ, (3 / 2 : ℝ) < |u| → quinticBump u = 0 := fun u hu => by
    rw [lt_abs] at hu
    rcases hu with h | h
    · simp [quinticBump, quinticBumpReal,
        halfSplitCutoff_eq_zero_of_le (by linarith : -u + 1 ≤ -(1 / 2 : ℝ))]
    · simp [quinticBump, quinticBumpReal,
        halfSplitCutoff_eq_zero_of_le (by linarith : u + 1 ≤ -(1 / 2 : ℝ))]
  have hM_bd : ∀ u : ℝ, ‖quinticBump u‖ ≤ 1 := fun u => by
    have h01 : ∀ x : ℝ, 0 ≤ halfSplitCutoff x ∧ halfSplitCutoff x ≤ 1 := fun x => by
      unfold halfSplitCutoff halfSplitPoly
      split_ifs with h1 h2
      · exact ⟨le_rfl, by norm_num⟩
      · have hx1 : -(1 : ℝ) ≤ 2 * x := by linarith
        have hx2 : 2 * x ≤ 1 := by linarith
        have h3 : (2 * x) ^ 2 ≤ 1 := by nlinarith
        constructor
        · have hfac : 1 / 2 + 15 / 16 * (2 * x) - 5 / 8 * (2 * x) ^ 3 + 3 / 16 * (2 * x) ^ 5 =
              (2 * x + 1) ^ 3 * (3 * (2 * x) ^ 2 - 9 * (2 * x) + 8) / 16 := by ring
          rw [hfac]
          have hq : 0 ≤ 3 * (2 * x) ^ 2 - 9 * (2 * x) + 8 := by nlinarith [sq_nonneg (2 * x - 3 / 2)]
          have hc : 0 ≤ (2 * x + 1) ^ 3 := pow_nonneg (by linarith) 3
          positivity
        · have hfac : 1 - (1 / 2 + 15 / 16 * (2 * x) - 5 / 8 * (2 * x) ^ 3 + 3 / 16 * (2 * x) ^ 5) =
              (1 - 2 * x) ^ 3 * (3 * (2 * x) ^ 2 + 9 * (2 * x) + 8) / 16 := by ring
          have hq : 0 ≤ 3 * (2 * x) ^ 2 + 9 * (2 * x) + 8 := by nlinarith [sq_nonneg (2 * x + 3 / 2)]
          have hc : 0 ≤ (1 - 2 * x) ^ 3 := pow_nonneg (by linarith) 3
          linarith [show 0 ≤ (1 - 2 * x) ^ 3 * (3 * (2 * x) ^ 2 + 9 * (2 * x) + 8) / 16 by positivity]
      · exact ⟨by norm_num, le_rfl⟩
    rw [quinticBump, Complex.norm_real, quinticBumpReal,
      Real.norm_of_nonneg (mul_nonneg (h01 _).1 (h01 _).1)]
    nlinarith [(h01 (u + 1)).1, (h01 (u + 1)).2, (h01 (-u + 1)).1, (h01 (-u + 1)).2]
  have hmain := gamma1_full_even_one_level_density_sigma_three_unconditional
    (k := 12) (Q := 1) (by decide) (by decide) hQsub (C_W := 1)
    (M_fam := gamma1FamilyAbsMass discriminantBasis (fun _ => (1 : ℂ)))
    (chiTermBound := ‖gamma1FamilySum discriminantBasis (fun _ => (1 : ℂ)) 1 (fun q _ χ _ =>
      ∑ d ∈ Finset.range (Nat.clog 2 (Nat.sqrt ⌈Real.exp (3 / 2 : ℝ)⌉₊ + 1)),
        ∑ p ∈ dyadicPrimeShell d, efPrimeSqWeight quinticBump p * χ (p : ZMod q))‖)
    (by norm_num) (fun _ => (1 : ℂ)) (fun _ _ => by norm_num)
    discriminantBasis hB_new contDiff_quinticBump hasCompactSupport_quinticBump
    quinticBump_even quinticBump_real (by norm_num) (by norm_num) hsupp hM_bd le_rfl le_rfl
    (by simp)
  exact ⟨⟨chi5Odd, chi5Odd_mem_primParityChars (by decide)⟩,
    ⟨chi5Even, chi5Even_mem_primParityChars (by decide)⟩,
    ⟨1, one_mem_primParityChars_one_even (by decide)⟩,
    ⟨(⟨0, by decide⟩ : if (1 : ℕ) = 1 then Fin 1 else PEmpty)⟩,
    quinticBump_zero, hmain⟩

end

end Foundations.LibGL2Gamma1.ExplicitFormula
