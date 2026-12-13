/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Gamma1Density.ArchimedeanAndAllKOffDiag

/-!
# `Gamma1Density` — Track 1 Unconditional Finite-`Q` Family Bound (ALL `k ≥ 2`, Zero Deligne)

100% pure-Mathlib (`Bucket B = 0`, zero Deligne, zero Weil/Weight2/EF/QLS/RS-FE hypotheses)
finite-`Q` assembly for **Track 1 (Theorem 1.1)** on `nebentypusSubmodule q (k : ℤ) χ` bases:

1. `gamma1_vonMangoldt_full_split`: exact zero-Deligne split of `∑'_n (Λ_{f,χ}(n)/√n) k_test(log n)`
   into dyadic `λ_f(p^r)` shells (`r ≥ 1`), prime-square nebentypus `χ(p)`, and `r ≥ 3` twisted
   `χ(p) λ_f(p^{r-2})`.
2. `gamma1_even_one_level_density_bound_all_k`: master unconditional finite-`Q` family bound for
   ALL `k ≥ 2` and every even real-valued `k_test ∈ C_c²(ℝ)`.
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

/-! ## 1. Singleton All-`k ≥ 2` Off-Diagonal Bound & Zero-Deligne Prime-Power Split -/

private lemma gamma1_singleton_offdiag_bound_all_k {k Q n : ℕ} (hk : 2 ≤ k) (hQ : 1 ≤ Q) (hn : 2 ≤ n)
    {Qset : Finset ℕ} (hQsub : Qset ⊆ Finset.Ico Q (2 * Q))
    {C_W : ℝ} (hCW : 0 ≤ C_W) (m_chi : ℕ) (W : ℕ → ℂ) (c : ℂ)
    (hW_bd : ∀ q ∈ Qset, ‖W q‖ ≤ C_W / (Q : ℝ) ^ 2) (B : Gamma1CuspBasis k Qset) :
    ‖gamma1FamilySum B W m_chi (fun q _ χ i => c * normHeckeCoeffGamma1 (B.b q χ i).1 n)‖ ≤
      gamma1OffDiagConst k * C_W * ‖c‖ *
        (((4 * Nat.clog 2 ((2 * Q) ^ 4 * n + 1) + 81 : ℕ) : ℝ)) *
        Real.sqrt (n : ℝ) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hQset : ∀ q ∈ Qset, 1 ≤ q := fun q hq => by have := (Finset.mem_Ico.mp (hQsub hq)).1; omega
  have hW_l2 := sqrt_sum_weight_le hQ hQsub hCW W hW_bd
  have hS : ({n} : Finset ℕ) ⊆ Finset.Ico n (2 * n) := fun x hx => by
    rw [Finset.mem_singleton.mp hx]; exact Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hS_ne : ∀ p ∈ ({n} : Finset ℕ), 1 ≠ p := fun p hp => by rw [Finset.mem_singleton.mp hp]; omega
  have hcongr : gamma1FamilySum B W m_chi (fun q _ χ i =>
        conj (normHeckeCoeffGamma1 (B.b q χ i).1 1) *
          ∑ p ∈ ({n} : Finset ℕ), c * normHeckeCoeffGamma1 (B.b q χ i).1 p) =
      gamma1FamilySum B W m_chi (fun q _ χ i => c * normHeckeCoeffGamma1 (B.b q χ i).1 n) :=
    gamma1FamilySum_congr B W m_chi fun q hq _ χ hχ i => by
      simp [normHeckeCoeffGamma1, B.h1 q hq χ hχ i]
  have hsq_c : Real.sqrt (∑ _p ∈ ({n} : Finset ℕ), ‖c‖ ^ 2) = ‖c‖ := by
    simp [Real.sqrt_sq (norm_nonneg c)]
  have hC_pos := gamma1OffDiagConst_pos k
  by_cases hk2 : k = 2
  · subst hk2
    have h := gamma1_weight2_family_offdiag_als_bound_unconditional (m_pet := 1) (P := n) le_rfl (by omega)
      hS hS_ne hQset m_chi W (fun _ => c) B
    rw [hcongr, hsq_c] at h
    have hQmax : Qset.sup id ≤ 2 * Q := Finset.sup_le fun q hq => (Finset.mem_Ico.mp (hQsub hq)).2.le
    have hlog : (((4 * Nat.clog 2 ((Qset.sup id) ^ 4 * 1 ^ 2 * n + 1) + 81 : ℕ) : ℝ)) ≤
        (((4 * Nat.clog 2 ((2 * Q) ^ 4 * n + 1) + 81 : ℕ) : ℝ)) := by
      have harg : (Qset.sup id) ^ 4 * 1 ^ 2 * n + 1 ≤ (2 * Q) ^ 4 * n + 1 := by
        simp only [one_pow, mul_one]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right n (Nat.pow_le_pow_left hQmax 4)) 1
      have hc := Nat.clog_mono_right 2 harg
      exact_mod_cast (by omega : 4 * Nat.clog 2 ((Qset.sup id) ^ 4 * 1 ^ 2 * n + 1) + 81 ≤
        4 * Nat.clog 2 ((2 * Q) ^ 4 * n + 1) + 81)
    simp only [one_mul] at h
    calc _ ≤ gamma1OffDiagConst 2 * (((4 * Nat.clog 2 ((2 * Q) ^ 4 * n + 1) + 81 : ℕ) : ℝ)) *
          Real.sqrt (n : ℝ) * (C_W * (Q : ℝ) ^ (-(3 / 2 : ℝ))) * ‖c‖ := h.trans (by gcongr)
      _ = _ := by ring
  · have hk3 : 3 ≤ k := by omega
    have h := gamma1_family_offdiag_als_bound hk3 (m_pet := 1) (P := n) le_rfl (by omega)
      hS hS_ne hQset m_chi W (fun _ => c) B
    rw [hcongr, hsq_c] at h
    simp only [one_mul] at h
    have hle_arg : n ≤ (2 * Q) ^ 4 * n + 1 := by
      have h1 : 1 ≤ (2 * Q) ^ 4 := Nat.one_le_pow 4 (2 * Q) (by omega)
      nlinarith
    have hlog : (Nat.clog 2 n : ℝ) + 1 ≤ (((4 * Nat.clog 2 ((2 * Q) ^ 4 * n + 1) + 81 : ℕ) : ℝ)) := by
      have hc := Nat.clog_mono_right 2 hle_arg
      exact_mod_cast (by omega : Nat.clog 2 n + 1 ≤ 4 * Nat.clog 2 ((2 * Q) ^ 4 * n + 1) + 81)
    calc _ ≤ gamma1OffDiagConst k * (((4 * Nat.clog 2 ((2 * Q) ^ 4 * n + 1) + 81 : ℕ) : ℝ)) *
          Real.sqrt (n : ℝ) * (C_W * (Q : ℝ) ^ (-(3 / 2 : ℝ))) * ‖c‖ := h.trans (by gcongr)
      _ = _ := by ring

private lemma minFac_prime_pow {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) : (p ^ r).minFac = p := by
  have hne1 : p ^ r ≠ 1 := ne_of_gt (one_lt_pow₀ hp.one_lt (by omega))
  have hmp := Nat.minFac_prime hne1
  exact (Nat.prime_dvd_prime_iff_eq hmp hp).mp (hmp.dvd_of_dvd_pow (Nat.minFac_dvd _))

/-- Exact prime-power decomposition of `∑'_n (Λ_{f,χ}(n) / √n) k_test(log n)` for any
`IsNebentypusHeckeEigenform` (ZERO Deligne!). -/
theorem gamma1_vonMangoldt_full_split {q : ℕ} [NeZero q] {k : ℤ} {χ : DirichletCharacter ℂ q}
    {f : nebentypusSubmodule q k χ} (hf : IsNebentypusHeckeEigenform q k χ f)
    {k_test : ℝ → ℂ} {R_supp : ℝ} (hsupp : ∀ u : ℝ, R_supp < |u| → k_test u = 0) :
    let N := ⌈Real.exp R_supp⌉₊
    let D₁ := Nat.clog 2 (N + 1)
    let D₂ := Nat.clog 2 (Nat.sqrt N + 1)
    let Spp : ℕ → Finset ℕ := fun d => (Finset.Ico (2 ^ d) (2 * 2 ^ d)).filter (fun n => IsPrimePow n ∧ n ≤ N)
    (∑' n : ℕ, (gl2VonMangoldtChi q χ f.1 n / (Real.sqrt n : ℂ)) * k_test (Real.log n)) =
      (∑ d ∈ Finset.range D₁, ∑ n ∈ Spp d,
        (((Λ n : ℝ) : ℂ) / (Real.sqrt n : ℂ) * k_test (Real.log n)) * normHeckeCoeffGamma1 f.1 n) -
      (∑ d ∈ Finset.range D₂, ∑ p ∈ dyadicPrimeShell d,
        efPrimeSqWeight k_test p * χ (p : ZMod q)) -
      (∑ p ∈ (Finset.Icc 2 (Nat.sqrt N)).filter Nat.Prime,
        ∑ s ∈ (Finset.Icc 1 D₁).filter (fun s => p ^ (s + 2) ≤ N),
          (((Real.log p : ℝ) : ℂ) / (Real.sqrt ((p ^ (s + 2) : ℕ) : ℝ) : ℂ) *
            k_test (Real.log ((p ^ (s + 2) : ℕ) : ℝ))) * χ (p : ZMod q) *
            normHeckeCoeffGamma1 f.1 (p ^ s)) := by
  dsimp only
  set N : ℕ := ⌈Real.exp R_supp⌉₊
  set D₁ : ℕ := Nat.clog 2 (N + 1)
  set D₂ : ℕ := Nat.clog 2 (Nat.sqrt N + 1)
  set Spp : ℕ → Finset ℕ := fun d => (Finset.Ico (2 ^ d) (2 * 2 ^ d)).filter (fun n => IsPrimePow n ∧ n ≤ N)
  set term : ℕ → ℂ := fun n => (gl2VonMangoldtChi q χ f.1 n / (Real.sqrt n : ℂ)) * k_test (Real.log n)
  have hvan : ∀ n : ℕ, n ∉ Finset.Icc 2 N → term n = 0 := fun n hn => by
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
    rcases hn with hlt | hgt
    · have h0 : gl2VonMangoldtChi q χ f.1 n = 0 := by
        interval_cases n <;> simp [gl2VonMangoldtChi, not_isPrimePow_zero, not_isPrimePow_one]
      simp [term, h0]
    · have hlog_gt : R_supp < Real.log (n : ℝ) := by
        rw [← Real.log_exp R_supp]
        exact Real.log_lt_log (Real.exp_pos _) (lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hgt))
      simp [term, hsupp _ (lt_of_lt_of_le hlog_gt (le_abs_self _))]
  have htsum_fin : (∑' n : ℕ, term n) = ∑ n ∈ (Finset.Icc 2 N).filter IsPrimePow, term n := by
    rw [tsum_eq_sum hvan, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => by by_cases h : IsPrimePow n <;> simp [term, gl2VonMangoldtChi, h]
  have hN1_le : N + 1 ≤ 2 ^ D₁ := Nat.le_pow_clog (by norm_num) (N + 1)
  set lamTerm : ℕ → ℂ := fun n => (((Λ n : ℝ) : ℂ) / (Real.sqrt n : ℂ) * k_test (Real.log n)) * normHeckeCoeffGamma1 f.1 n
  set chiTerm : ℕ → ℂ := fun n =>
    if IsPrimePow n ∧ 2 ≤ n.factorization n.minFac then
      (((Real.log n.minFac : ℝ) : ℂ) / (Real.sqrt n : ℂ) * k_test (Real.log n)) *
        χ (n.minFac : ZMod q) * normHeckeCoeffGamma1 f.1 (n.minFac ^ (n.factorization n.minFac - 2))
    else 0
  have hpt : ∀ n ∈ (Finset.Icc 2 N).filter IsPrimePow, term n = lamTerm n - chiTerm n := fun n hn => by
    obtain ⟨p, r, hp', hr, rfl⟩ := (Finset.mem_filter.mp hn).2
    have hp : p.Prime := Nat.prime_iff.mpr hp'
    have hmf : (p ^ r).minFac = p := minFac_prime_pow hp (Nat.succ_le_of_lt hr)
    have hfac : (p ^ r).factorization p = r := by simp [hp.factorization_pow]
    have hΛ : Λ (p ^ r) = Real.log p :=
      (ArithmeticFunction.vonMangoldt_apply_pow hr.ne').trans (ArithmeticFunction.vonMangoldt_apply_prime hp)
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr) with rfl | hr2
    · have hchi0 : chiTerm (p ^ 1) = 0 := by
        dsimp only [chiTerm]; rw [hmf, hfac]; simp
      dsimp only [term, lamTerm]
      rw [hchi0, sub_zero, pow_one, gl2VonMangoldtChi_prime q χ f.1 hp,
        ArithmeticFunction.vonMangoldt_apply_prime hp]; ring
    · obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
      have hsub := gl2VonMangoldtChi_prime_pow_eq_sub hf hp s
      have hchi : chiTerm (p ^ (s + 2)) =
          (((Real.log p : ℝ) : ℂ) / (Real.sqrt ((p ^ (s + 2) : ℕ) : ℝ) : ℂ) *
            k_test (Real.log ((p ^ (s + 2) : ℕ) : ℝ))) * χ (p : ZMod q) *
            normHeckeCoeffGamma1 f.1 (p ^ s) := by
        dsimp only [chiTerm]
        rw [hmf, hfac, ite_eq_left_iff.mpr fun hn => absurd ⟨hp.isPrimePow.pow (by omega), by omega⟩ hn,
          Nat.add_sub_cancel]
      dsimp only [term, lamTerm]
      rw [hchi, hΛ, hsub]; ring
  rw [htsum_fin, Finset.sum_congr rfl hpt, Finset.sum_sub_distrib]
  have hlam_eq : ∑ n ∈ (Finset.Icc 2 N).filter IsPrimePow, lamTerm n =
      ∑ d ∈ Finset.range D₁, ∑ n ∈ Spp d, lamTerm n := by
    have hdyad := sum_Ico_one_pow_two_eq_dyadic D₁ (fun n => if IsPrimePow n ∧ n ≤ N then lamTerm n else 0)
    have hLHS : ∑ n ∈ (Finset.Icc 2 N).filter IsPrimePow, lamTerm n =
        ∑ n ∈ Finset.Ico 1 (2 ^ D₁), if IsPrimePow n ∧ n ≤ N then lamTerm n else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨h2, hN⟩, hpp⟩; exact ⟨⟨by omega, by omega⟩, hpp, hN⟩
      · rintro ⟨⟨_, _⟩, hpp, hN⟩; exact ⟨⟨hpp.two_le, hN⟩, hpp⟩
    rw [hLHS, hdyad]
    exact Finset.sum_congr rfl fun d _ => (Finset.sum_filter _ _).symm
  set P₂ : Finset ℕ := (Finset.Icc 2 N).filter (fun n => IsPrimePow n ∧ n.factorization n.minFac = 2)
  set P₃ : Finset ℕ := (Finset.Icc 2 N).filter (fun n => IsPrimePow n ∧ 3 ≤ n.factorization n.minFac)
  have hchi_split : ∑ n ∈ (Finset.Icc 2 N).filter IsPrimePow, chiTerm n =
      (∑ n ∈ P₂, chiTerm n) + ∑ n ∈ P₃, chiTerm n := by
    have hsub : P₂ ∪ P₃ ⊆ (Finset.Icc 2 N).filter IsPrimePow := fun n hn => by
      rcases Finset.mem_union.mp hn with h | h <;> exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.1⟩
    have hdisj : Disjoint P₂ P₃ := Finset.disjoint_left.mpr fun n h2 h3 => by
      have := (Finset.mem_filter.mp h2).2.2; have := (Finset.mem_filter.mp h3).2.2; omega
    rw [← Finset.sum_union hdisj]; symm
    refine Finset.sum_subset hsub fun n hn hnot => ?_
    have hpp := (Finset.mem_filter.mp hn).2
    have hlt2 : ¬ 2 ≤ n.factorization n.minFac := fun hge => hnot <| Finset.mem_union.mpr <| by
      by_cases h2 : n.factorization n.minFac = 2
      · exact Or.inl (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, hpp, h2⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, hpp, by omega⟩)
    simp [chiTerm, hlt2]
  have hP₂_eq : ∑ n ∈ P₂, chiTerm n = ∑ d ∈ Finset.range D₂, ∑ p ∈ dyadicPrimeShell d, efPrimeSqWeight k_test p * χ (p : ZMod q) := by
    have hset : P₂ = ((Finset.Icc 2 (Nat.sqrt N)).filter Nat.Prime).image (fun p => p ^ 2) := by
      ext n; simp only [P₂, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hIcc, hpp, hfac2⟩
        obtain ⟨p, r, hp', hr, rfl⟩ := hpp
        have hp : p.Prime := Nat.prime_iff.mpr hp'
        have hmf : (p ^ r).minFac = p := minFac_prime_pow hp (Nat.succ_le_of_lt hr)
        rw [hmf, hp.factorization_pow, Finsupp.single_eq_same] at hfac2; subst hfac2
        exact ⟨p, ⟨Finset.mem_Icc.mpr ⟨hp.two_le, Nat.le_sqrt.mpr (by have := (Finset.mem_Icc.mp hIcc).2; nlinarith)⟩, hp⟩, rfl⟩
      · rintro ⟨p, ⟨hIcc, hp⟩, rfl⟩
        have hmf : (p ^ 2).minFac = p := minFac_prime_pow hp (by omega)
        exact ⟨Finset.mem_Icc.mpr ⟨by have := hp.two_le; nlinarith, by have := Nat.le_sqrt.mp (Finset.mem_Icc.mp hIcc).2; nlinarith⟩,
          hp.isPrimePow.pow (by norm_num), by rw [hmf, hp.factorization_pow, Finsupp.single_eq_same]⟩
    have hdyad := sum_Ico_one_pow_two_eq_dyadic D₂ (fun p => if p.Prime then efPrimeSqWeight k_test p * χ (p : ZMod q) else 0)
    rw [hset, Finset.sum_image (fun a _ b _ h => by nlinarith)]
    have hterm2 : ∀ p ∈ (Finset.Icc 2 (Nat.sqrt N)).filter Nat.Prime,
        chiTerm (p ^ 2) = efPrimeSqWeight k_test p * χ (p : ZMod q) := fun p hp => by
      have hpr := (Finset.mem_filter.mp hp).2
      have hmf : (p ^ 2).minFac = p := minFac_prime_pow hpr (by omega)
      have hfac : (p ^ 2).factorization p = 2 := by simp [hpr.factorization_pow]
      have hsq : Real.sqrt ((p ^ 2 : ℕ) : ℝ) = (p : ℝ) := by push_cast; exact Real.sqrt_sq (Nat.cast_nonneg p)
      dsimp only [chiTerm]
      rw [hmf, hfac, ite_eq_left_iff.mpr fun hn => absurd ⟨hpr.isPrimePow.pow (by norm_num), le_rfl⟩ hn,
        Nat.sub_self, pow_zero, normHeckeCoeffGamma1_one hf, mul_one, hsq, Complex.ofReal_natCast, efPrimeSqWeight]
    rw [Finset.sum_congr rfl hterm2, Finset.sum_filter]
    have hsub_D₂ : ∑ p ∈ Finset.Icc 2 (Nat.sqrt N), (if p.Prime then efPrimeSqWeight k_test p * χ (p : ZMod q) else 0) =
        ∑ p ∈ Finset.Ico 1 (2 ^ D₂), if p.Prime then efPrimeSqWeight k_test p * χ (p : ZMod q) else 0 := by
      refine Finset.sum_subset (fun p hp => Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Icc.mp hp).1; omega,
        lt_of_le_of_lt (Finset.mem_Icc.mp hp).2 (lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_pow_clog (by norm_num) _))⟩)
        fun p _ hpNot => ?_
      by_cases hpr : p.Prime
      · have hgt : N < p ^ 2 := by
          rw [Finset.mem_Icc] at hpNot; push Not at hpNot
          have hlt : Nat.sqrt N + 1 ≤ p := hpNot hpr.two_le
          have hsqN : N < (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := Nat.lt_succ_sqrt N
          rw [sq]; exact lt_of_lt_of_le hsqN (Nat.mul_le_mul hlt hlt)
        have hlog_gt : R_supp < Real.log ((p ^ 2 : ℕ) : ℝ) := by
          rw [← Real.log_exp R_supp]; exact Real.log_lt_log (Real.exp_pos _) (lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hgt))
        have hk0 : k_test (Real.log ((p ^ 2 : ℕ) : ℝ)) = 0 := hsupp _ (lt_of_lt_of_le hlog_gt (le_abs_self _))
        rw [ite_eq_left_iff.mpr fun h => absurd hpr h, efPrimeSqWeight, hk0, mul_zero, zero_mul]
      · simp [hpr]
    rw [hsub_D₂, hdyad]
    exact Finset.sum_congr rfl fun d _ => (Finset.sum_filter _ _).symm
  have hP₃_eq : ∑ n ∈ P₃, chiTerm n =
      ∑ p ∈ (Finset.Icc 2 (Nat.sqrt N)).filter Nat.Prime,
        ∑ s ∈ (Finset.Icc 1 D₁).filter (fun s => p ^ (s + 2) ≤ N),
          (((Real.log p : ℝ) : ℂ) / (Real.sqrt ((p ^ (s + 2) : ℕ) : ℝ) : ℂ) *
            k_test (Real.log ((p ^ (s + 2) : ℕ) : ℝ))) * χ (p : ZMod q) *
            normHeckeCoeffGamma1 f.1 (p ^ s) := by
    rw [Finset.sum_sigma']; symm
    refine Finset.sum_bij (fun x _ => x.1 ^ (x.2 + 2)) (fun x hx => ?_) (fun x hx y hy h => ?_)
      (fun n hn => ?_) (fun x hx => ?_)
    · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hx
      obtain ⟨⟨⟨hp2, _⟩, hpr⟩, ⟨⟨_, _⟩, hleN⟩⟩ := hx
      have hmf : (x.1 ^ (x.2 + 2)).minFac = x.1 := minFac_prime_pow hpr (by omega)
      have hfac : (x.1 ^ (x.2 + 2)).factorization x.1 = x.2 + 2 := by simp [hpr.factorization_pow]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := Nat.le_self_pow (by omega : x.2 + 2 ≠ 0) x.1; omega, hleN⟩,
        hpr.isPrimePow.pow (by omega), by rw [hmf, hfac]; omega⟩
    · simp only [Finset.mem_sigma, Finset.mem_filter] at hx hy
      have hpx := hx.1.2; have hpy := hy.1.2
      have hmfx : (x.1 ^ (x.2 + 2)).minFac = x.1 := minFac_prime_pow hpx (by omega)
      have hmfy : (y.1 ^ (y.2 + 2)).minFac = y.1 := minFac_prime_pow hpy (by omega)
      have h1 : x.1 = y.1 := by rw [← hmfx, h, hmfy]
      have h2 : x.2 = y.2 := by
        have hfac := congrArg (fun m => m.factorization x.1) h
        rw [h1] at hfac; simp only [hpy.factorization_pow, Finsupp.single_eq_same] at hfac; omega
      exact Sigma.ext h1 (heq_of_eq h2)
    · have ⟨hIcc, hpp, hge3⟩ := Finset.mem_filter.mp hn
      obtain ⟨p, r, hp', hr, rfl⟩ := hpp
      have hp : p.Prime := Nat.prime_iff.mpr hp'
      have hmf : (p ^ r).minFac = p := minFac_prime_pow hp (Nat.succ_le_of_lt hr)
      have hfac : (p ^ r).factorization p = r := by simp [hp.factorization_pow]
      rw [hmf, hfac] at hge3
      have hp2_le : p * p ≤ N := by
        rw [← sq]; exact (Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ r)).trans (Finset.mem_Icc.mp hIcc).2
      have hr_le_D₁ : r - 2 ≤ D₁ := by
        have h2r : 2 ^ r ≤ N := (Nat.pow_le_pow_left hp.two_le r).trans (Finset.mem_Icc.mp hIcc).2
        have hlt : 2 ^ r < 2 ^ (D₁ + 1) := lt_of_le_of_lt h2r
          (lt_of_lt_of_le (Nat.lt_succ_self N) (hN1_le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))))
        have : r < D₁ + 1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt
        omega
      have hr_eq : r - 2 + 2 = r := Nat.sub_add_cancel (by omega)
      have hr1 : 1 ≤ r - 2 := Nat.le_sub_of_add_le hge3
      refine ⟨⟨p, r - 2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, Nat.le_sqrt.mpr hp2_le⟩, hp⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, hr_le_D₁⟩, by rw [hr_eq]; exact (Finset.mem_Icc.mp hIcc).2⟩⟩,
        by dsimp only; rw [hr_eq]⟩
    · simp only [Finset.mem_sigma, Finset.mem_filter] at hx
      have hpr := hx.1.2
      have hmf : (x.1 ^ (x.2 + 2)).minFac = x.1 := minFac_prime_pow hpr (by omega)
      have hfac : (x.1 ^ (x.2 + 2)).factorization x.1 = x.2 + 2 := by simp [hpr.factorization_pow]
      dsimp only [chiTerm]
      rw [hmf, hfac, ite_eq_left_iff.mpr fun hn => absurd ⟨hpr.isPrimePow.pow (by omega), by omega⟩ hn, Nat.add_sub_cancel]
  rw [hlam_eq, hchi_split, hP₂_eq, hP₃_eq]; ring

/-! ## 2. Master Unconditional Finite-`Q` Even 1-Level Density Bound (`ALL k ≥ 2`) -/

private lemma gamma1FamilySum_conj_eq' {k : ℕ} {Qset : Finset ℕ} (B : Gamma1CuspBasis k Qset)
    (W : ℕ → ℂ) (F : (q : ℕ) → [NeZero q] → (χ : DirichletCharacter ℂ q) → B.ι q χ → ℂ) :
    gamma1FamilySum B W 1 (fun q _ χ i => conj (F q χ i)) =
      conj (gamma1FamilySum B (fun q => conj (W q)) 1 F) := by
  unfold gamma1FamilySum; rw [map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs with hq
  · simp
  · let _ : NeZero q := ⟨hq⟩
    rw [map_mul, Complex.conj_conj, map_sum]; congr 1
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [map_mul, Nat.cast_one, map_one, map_one, map_sum]; congr 1
    refine Finset.sum_congr rfl fun i _ => by rw [map_mul, Complex.conj_ofReal]

/-- **Master Unconditional Zero-Deligne Family-Level 1-Level Density Bound (`ALL k ≥ 2`):** -/
theorem gamma1_even_one_level_density_bound_all_k {k Q : ℕ} (hk : 2 ≤ k) (hQ : 2 ≤ Q)
    {Qset : Finset ℕ} (hQsub : Qset ⊆ Finset.Ico Q (2 * Q))
    {C_W : ℝ} (hCW : 0 ≤ C_W) (W : ℕ → ℂ)
    (hW_bd : ∀ q ∈ Qset, ‖W q‖ ≤ C_W / (Q : ℝ) ^ 2)
    (B : Gamma1CuspBasis k Qset)
    (hB_new : ∀ q ∈ Qset, ∀ [NeZero q], ∀ χ ∈ primParityChars q k, ∀ i : B.ι q χ,
      IsNebentypusHeckeNewform q (k : ℤ) χ (B.b q χ i))
    {k_test : ℝ → ℂ} (hk2 : ContDiff ℝ 2 k_test) (hkc : HasCompactSupport k_test)
    (heven : ∀ u : ℝ, k_test (-u) = k_test u) (hreal : ∀ u : ℝ, conj (k_test u) = k_test u)
    {R_supp M_test : ℝ} (hR_supp : 0 ≤ R_supp) (hM_test : 0 ≤ M_test)
    (hsupp : ∀ u : ℝ, R_supp < |u| → k_test u = 0) (hM_bd : ∀ u : ℝ, ‖k_test u‖ ≤ M_test) :
    let N := ⌈Real.exp R_supp⌉₊
    let D₁ := Nat.clog 2 (N + 1)
    let D₂ := Nat.clog 2 (Nat.sqrt N + 1)
    let Llog : ℝ := (((4 * Nat.clog 2 ((2 * Q) ^ 4 * (2 ^ D₁) + 1) + 81 : ℕ) : ℝ))
    ‖gamma1FamilySum B W 1 (fun q _ χ i =>
      (∑' ρ : Gamma1ZeroCarrier q (by omega) (B.b q χ i).1,
        (analyticOrderNatAt (completedLStdGamma1 q (by omega) (B.b q χ i).1) ρ.1 : ℂ) *
          Zeta23.WeilEF.Hfn k_test ρ.1) -
        archTermGamma1 Q (k : ℤ) k_test)‖ ≤
      2 * ((D₁ : ℝ) * gamma1OffDiagConst k * C_W * (R_supp * M_test) * Llog *
            Real.sqrt ((2 ^ D₁ : ℕ) : ℝ) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) +
          6000 * C_W * ((R_supp / 2) * M_test) * (D₂ : ℝ) * (((2 ^ D₂ : ℕ) : ℝ) ^ (1 / 4 : ℝ)) / (Q : ℝ) +
          gamma1MassErrConst k * C_W * ((R_supp / 2) * M_test) * (D₂ : ℝ) *
            (((4 * Nat.clog 2 ((2 * Q) ^ 4 + 1) + 81 : ℕ) : ℝ)) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) +
          2 * (D₁ : ℝ) * Real.sqrt ((Nat.sqrt N + 1 : ℕ) : ℝ) * gamma1OffDiagConst k * C_W *
            (R_supp * M_test) * Llog * (Q : ℝ) ^ (-(3 / 2 : ℝ)) +
          (Real.log 2 * M_test / 2) *
            (2 * C_W + gamma1MassErrConst k * C_W * (((4 * Nat.clog 2 ((2 * Q) ^ 4 + 1) + 81 : ℕ) : ℝ)) *
              (Q : ℝ) ^ (-(3 / 2 : ℝ)))) := by
  dsimp only
  have hQ1 : 1 ≤ Q := by omega
  have : NeZero Q := ⟨by omega⟩
  set N : ℕ := ⌈Real.exp R_supp⌉₊
  set D₁ : ℕ := Nat.clog 2 (N + 1)
  set D₂ : ℕ := Nat.clog 2 (Nat.sqrt N + 1)
  set Llog : ℝ := (((4 * Nat.clog 2 ((2 * Q) ^ 4 * (2 ^ D₁) + 1) + 81 : ℕ) : ℝ))
  have hhalf_bound : ∀ (W' : ℕ → ℂ), (∀ q ∈ Qset, ‖W' q‖ ≤ C_W / (Q : ℝ) ^ 2) →
      ‖gamma1FamilySum B W' 1 (fun q _ χ i =>
        (∑' ρ : Gamma1ZeroCarrier q (by omega) (B.b q χ i).1,
          (analyticOrderNatAt (completedLStdGamma1 q (by omega) (B.b q χ i).1) ρ.1 : ℂ) *
            Zeta23.WeilEF.Hfn (halfSplitTest k_test) ρ.1) -
          archTermGamma1 Q (k : ℤ) (halfSplitTest k_test))‖ ≤
        (D₁ : ℝ) * gamma1OffDiagConst k * C_W * (R_supp * M_test) * Llog *
          Real.sqrt ((2 ^ D₁ : ℕ) : ℝ) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) +
        6000 * C_W * ((R_supp / 2) * M_test) * (D₂ : ℝ) * (((2 ^ D₂ : ℕ) : ℝ) ^ (1 / 4 : ℝ)) / (Q : ℝ) +
        gamma1MassErrConst k * C_W * ((R_supp / 2) * M_test) * (D₂ : ℝ) *
          (((4 * Nat.clog 2 ((2 * Q) ^ 4 + 1) + 81 : ℕ) : ℝ)) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) +
        2 * (D₁ : ℝ) * Real.sqrt ((Nat.sqrt N + 1 : ℕ) : ℝ) * gamma1OffDiagConst k * C_W *
          (R_supp * M_test) * Llog * (Q : ℝ) ^ (-(3 / 2 : ℝ)) +
        (Real.log 2 * M_test / 2) *
          (2 * C_W + gamma1MassErrConst k * C_W * (((4 * Nat.clog 2 ((2 * Q) ^ 4 + 1) + 81 : ℕ) : ℝ)) *
            (Q : ℝ) ^ (-(3 / 2 : ℝ))) := fun W' hW' => by
    set Spp : ℕ → Finset ℕ := fun d => (Finset.Ico (2 ^ d) (2 * 2 ^ d)).filter (fun n => IsPrimePow n ∧ n ≤ N)
    set A0 := gamma1FamilySum B W' 1 (fun q _ _ _ => ((Real.log ((q : ℝ) / (Q : ℝ)) : ℝ) : ℂ) * ((1 / 2 : ℂ) * k_test 0))
    set A1 := ∑ d ∈ Finset.range D₁, gamma1FamilySum B W' 1 (fun q _ χ i =>
      ∑ n ∈ Spp d, (((Λ n : ℝ) : ℂ) / (Real.sqrt n : ℂ) * k_test (Real.log n)) * normHeckeCoeffGamma1 (B.b q χ i).1 n)
    set A2 := gamma1FamilySum B W' 1 (fun q _ χ _ =>
      ∑ d ∈ Finset.range D₂, ∑ p ∈ dyadicPrimeShell d, efPrimeSqWeight k_test p * χ (p : ZMod q))
    set A3 := ∑ p ∈ (Finset.Icc 2 (Nat.sqrt N)).filter Nat.Prime,
      ∑ s ∈ (Finset.Icc 1 D₁).filter (fun s => p ^ (s + 2) ≤ N),
        gamma1FamilySum B W' p (fun q _ χ i =>
          (((Real.log p : ℝ) : ℂ) / (Real.sqrt ((p ^ (s + 2) : ℕ) : ℝ) : ℂ) *
            k_test (Real.log ((p ^ (s + 2) : ℕ) : ℝ))) * normHeckeCoeffGamma1 (B.b q χ i).1 (p ^ s))
    have hA3_eq : A3 = gamma1FamilySum B W' 1 (fun q _ χ i =>
        ∑ p ∈ (Finset.Icc 2 (Nat.sqrt N)).filter Nat.Prime,
          ∑ s ∈ (Finset.Icc 1 D₁).filter (fun s => p ^ (s + 2) ≤ N),
            (((Real.log p : ℝ) : ℂ) / (Real.sqrt ((p ^ (s + 2) : ℕ) : ℝ) : ℂ) *
              k_test (Real.log ((p ^ (s + 2) : ℕ) : ℝ))) * χ (p : ZMod q) *
              normHeckeCoeffGamma1 (B.b q χ i).1 (p ^ s)) := by
      rw [gamma1FamilySum_finset_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [gamma1FamilySum_finset_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      unfold gamma1FamilySum
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs with hq0; · rfl
      · let _ : NeZero q := ⟨hq0⟩
        refine congrArg (W' q * ·) (Finset.sum_congr rfl fun χ _ => ?_)
        simp only [Nat.cast_one, map_one, one_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
    have hdecomp : gamma1FamilySum B W' 1 (fun q _ χ i =>
          (∑' ρ : Gamma1ZeroCarrier q (by omega) (B.b q χ i).1,
            (analyticOrderNatAt (completedLStdGamma1 q (by omega) (B.b q χ i).1) ρ.1 : ℂ) *
              Zeta23.WeilEF.Hfn (halfSplitTest k_test) ρ.1) -
            archTermGamma1 Q (k : ℤ) (halfSplitTest k_test)) = A0 - A1 + A2 + A3 := by
      have hA1_eq : A1 = gamma1FamilySum B W' 1 (fun q _ χ i => ∑ d ∈ Finset.range D₁, ∑ n ∈ Spp d,
        (((Λ n : ℝ) : ℂ) / (Real.sqrt n : ℂ) * k_test (Real.log n)) * normHeckeCoeffGamma1 (B.b q χ i).1 n) :=
        (gamma1FamilySum_finset_sum _ _ _ _ _).symm
      rw [hA1_eq, hA3_eq, ← gamma1FamilySum_sub, ← gamma1FamilySum_add, ← gamma1FamilySum_add]
      refine gamma1FamilySum_congr B W' 1 fun q hq _ χ hχ i => ?_
      have hf := hB_new q hq χ hχ i
      have hEF := nebentypus_weil_explicit_formula_halfSplit (by exact_mod_cast hk) hf hk2 hkc
      have harch := archTermGamma1_sub_eq (q := q) (Q := Q) (k := (k : ℤ)) (by exact_mod_cast hk)
        (contDiff_halfSplitTest hk2) (hasCompactSupport_halfSplitTest hkc)
      rw [halfSplitTest_zero] at harch
      have hsplit := gamma1_vonMangoldt_full_split hf.toIsNebentypusHeckeEigenform hsupp
      rw [hEF, hsplit]; linear_combination harch
    have hA0_bd : ‖A0‖ ≤ (Real.log 2 * M_test / 2) *
        (2 * C_W + gamma1MassErrConst k * C_W * (((4 * Nat.clog 2 ((2 * Q) ^ 4 + 1) + 81 : ℕ) : ℝ)) *
          (Q : ℝ) ^ (-(3 / 2 : ℝ))) := by
      have hpt0 : ∀ q ∈ Qset, ∀ [NeZero q], ∀ χ ∈ primParityChars q k, ∀ _i : B.ι q χ,
          ‖((Real.log ((q : ℝ) / (Q : ℝ)) : ℝ) : ℂ) * ((1 / 2 : ℂ) * k_test 0)‖ ≤ Real.log 2 * M_test / 2 := fun q hq _ _ _ _ => by
        have hqI := Finset.mem_Ico.mp (hQsub hq)
        have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
        have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlog_nn : 0 ≤ Real.log ((q : ℝ) / (Q : ℝ)) := Real.log_nonneg ((one_le_div hQ_pos).mpr (by exact_mod_cast hqI.1))
        have hlog_le : Real.log ((q : ℝ) / (Q : ℝ)) ≤ Real.log 2 :=
          Real.log_le_log (div_pos hq_pos hQ_pos) ((div_le_iff₀ hQ_pos).mpr (by exact_mod_cast hqI.2.le))
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nn, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
        calc Real.log ((q : ℝ) / (Q : ℝ)) * (1 / 2 * ‖k_test 0‖) ≤ Real.log 2 * (1 / 2 * M_test) :=
              mul_le_mul hlog_le (mul_le_mul_of_nonneg_left (hM_bd 0) (by norm_num)) (by positivity) (Real.log_nonneg (by norm_num))
          _ = Real.log 2 * M_test / 2 := by ring
      exact (norm_gamma1FamilySum_le_mul_absMass B W' 1 _ _ hpt0).trans
        (mul_le_mul_of_nonneg_left (gamma1FamilyAbsMass_le_unconditional hk hQ1 hQsub hCW W' hW' B)
          (by have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); positivity))
    have hA1_bd : ‖A1‖ ≤ (D₁ : ℝ) * gamma1OffDiagConst k * C_W * (R_supp * M_test) * Llog *
        Real.sqrt ((2 ^ D₁ : ℕ) : ℝ) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm1 : ∀ d ∈ Finset.range D₁, ‖gamma1FamilySum B W' 1 (fun q _ χ i =>
          ∑ n ∈ Spp d, (((Λ n : ℝ) : ℂ) / (Real.sqrt n : ℂ) * k_test (Real.log n)) * normHeckeCoeffGamma1 (B.b q χ i).1 n)‖ ≤
          gamma1OffDiagConst k * C_W * (R_supp * M_test) * Llog *
            Real.sqrt ((2 ^ D₁ : ℕ) : ℝ) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) := fun d hd => by
        have hd' : d < D₁ := Finset.mem_range.mp hd
        have hbd := gamma1_dyadic_offdiag_bound_one_all_k hk hQ1 (Nat.one_le_two_pow (n := d))
          (S := Spp d) (Finset.filter_subset _ _) (fun n hn => (Finset.mem_filter.mp hn).2.1.two_le)
          hQsub hCW (mul_nonneg hR_supp hM_test) 1 W' (fun n => ((Λ n : ℝ) : ℂ) / (Real.sqrt n : ℂ) * k_test (Real.log n))
          hW' (fun n hn => by
            have hI := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
            have hn2 := (Finset.mem_filter.mp hn).2.1.two_le
            by_cases hk0 : k_test (Real.log n) = 0
            · simp [hk0]; positivity
            · have hlog_le : Real.log n ≤ R_supp := by
                by_contra hgt; push Not at hgt
                have hnn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
                exact hk0 (hsupp _ (by rw [abs_of_nonneg hnn]; exact hgt))
              have hΛ_le : Λ n ≤ R_supp := ArithmeticFunction.vonMangoldt_le_log.trans hlog_le
              have hsq_pos : 0 < Real.sqrt ((2 ^ d : ℕ) : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by positivity))
              rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
              calc Λ n / Real.sqrt n * ‖k_test (Real.log n)‖
                  ≤ R_supp / Real.sqrt ((2 ^ d : ℕ) : ℝ) * M_test :=
                    mul_le_mul (div_le_div₀ hR_supp hΛ_le hsq_pos (Real.sqrt_le_sqrt (by exact_mod_cast hI.1)))
                      (hM_bd _) (norm_nonneg _) (by positivity)
                _ = R_supp * M_test / Real.sqrt ((2 ^ d : ℕ) : ℝ) := by ring) B
        have hpow_le : 2 ^ d ≤ 2 ^ D₁ := Nat.pow_le_pow_right (by norm_num) hd'.le
        have hlog_le : (((4 * Nat.clog 2 ((2 * Q) ^ 4 * 2 ^ d + 1) + 81 : ℕ) : ℝ)) ≤ Llog := by
          have hc := Nat.clog_mono_right 2 (Nat.add_le_add_right (Nat.mul_le_mul_left ((2 * Q) ^ 4) hpow_le) 1)
          dsimp only [Llog]
          exact_mod_cast (by omega : 4 * Nat.clog 2 ((2 * Q) ^ 4 * 2 ^ d + 1) + 81 ≤
            4 * Nat.clog 2 ((2 * Q) ^ 4 * 2 ^ D₁ + 1) + 81)
        have hsq_le : Real.sqrt ((2 ^ d : ℕ) : ℝ) ≤ Real.sqrt ((2 ^ D₁ : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast hpow_le)
        have hC_pos := gamma1OffDiagConst_pos k
        exact hbd.trans (by gcongr)
      calc _ ≤ ∑ _d ∈ Finset.range D₁, (gamma1OffDiagConst k * C_W * (R_supp * M_test) * Llog *
              Real.sqrt ((2 ^ D₁ : ℕ) : ℝ) * (Q : ℝ) ^ (-(3 / 2 : ℝ))) := Finset.sum_le_sum hterm1
        _ = _ := by simp [mul_assoc]
    have hA2_bd : ‖A2‖ ≤
        6000 * C_W * ((R_supp / 2) * M_test) * (D₂ : ℝ) * (((2 ^ D₂ : ℕ) : ℝ) ^ (1 / 4 : ℝ)) / (Q : ℝ) +
        gamma1MassErrConst k * C_W * ((R_supp / 2) * M_test) * (D₂ : ℝ) *
          (((4 * Nat.clog 2 ((2 * Q) ^ 4 + 1) + 81 : ℕ) : ℝ)) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) := by
      refine gamma1_chi_prime_sq_family_bound hk hQ1 hQsub hCW (by positivity) W' (efPrimeSqWeight k_test)
        hW' B D₂ dyadicPrimeShell (fun d _ => Finset.filter_subset _ _) (fun _ _ _ hp => (Finset.mem_filter.mp hp).2.two_le)
        (fun d _ p hp => ?_)
      have hp_mem := Finset.mem_filter.mp hp; have hp_Ico := Finset.mem_Ico.mp hp_mem.1
      by_cases hk0 : k_test (Real.log ((p ^ 2 : ℕ) : ℝ)) = 0
      · rw [efPrimeSqWeight, hk0, mul_zero, norm_zero]; positivity
      · have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by have := hp_mem.2.two_le; omega : 1 ≤ p))
        have hlog_le : Real.log (p : ℝ) ≤ R_supp / 2 := by
          by_contra hgt; push Not at hgt
          have hlog_p2 : Real.log ((p ^ 2 : ℕ) : ℝ) = 2 * Real.log (p : ℝ) := by push_cast; rw [Real.log_pow]; push_cast; rfl
          exact hk0 (hsupp _ (by rw [hlog_p2, abs_of_nonneg (by linarith)]; linarith))
        have h2d_pos : (0 : ℝ) < ((2 ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
        rw [efPrimeSqWeight, norm_mul, norm_div, Complex.norm_real, Complex.norm_natCast, Real.norm_of_nonneg hlog_nn]
        calc Real.log p / p * ‖k_test (Real.log ((p ^ 2 : ℕ) : ℝ))‖
            ≤ (R_supp / 2) / ((2 ^ d : ℕ) : ℝ) * M_test :=
              mul_le_mul (div_le_div₀ (by positivity) hlog_le h2d_pos (by exact_mod_cast hp_Ico.1)) (hM_bd _) (norm_nonneg _) (by positivity)
          _ = R_supp / 2 * M_test / ((2 ^ d : ℕ) : ℝ) := by ring
    have hA3_bd : ‖A3‖ ≤ 2 * (D₁ : ℝ) * Real.sqrt ((Nat.sqrt N + 1 : ℕ) : ℝ) *
        gamma1OffDiagConst k * C_W * (R_supp * M_test) * Llog * (Q : ℝ) ^ (-(3 / 2 : ℝ)) := by
      have hps_bd : ∀ p ∈ (Finset.Icc 2 (Nat.sqrt N)).filter Nat.Prime,
          ∀ s ∈ (Finset.Icc 1 D₁).filter (fun s => p ^ (s + 2) ≤ N),
            ‖gamma1FamilySum B W' p (fun q _ χ i =>
              (((Real.log p : ℝ) : ℂ) / (Real.sqrt ((p ^ (s + 2) : ℕ) : ℝ) : ℂ) *
                k_test (Real.log ((p ^ (s + 2) : ℕ) : ℝ))) * normHeckeCoeffGamma1 (B.b q χ i).1 (p ^ s))‖ ≤
            ((p : ℝ))⁻¹ * (gamma1OffDiagConst k * C_W * (R_supp * M_test) * Llog * (Q : ℝ) ^ (-(3 / 2 : ℝ))) := fun p hp s hs => by
        have hpr : p.Prime := (Finset.mem_filter.mp hp).2
        have ⟨hsI, hleN⟩ := Finset.mem_filter.mp hs
        have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hsI).1
        have hps2 : 2 ≤ p ^ s := le_trans hpr.two_le (Nat.le_self_pow (by omega) p)
        have hpR_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
        have hsq_pos : 0 < Real.sqrt ((p ^ s : ℕ) : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
        set c_ps : ℂ := ((Real.log p : ℝ) : ℂ) / (Real.sqrt ((p ^ (s + 2) : ℕ) : ℝ) : ℂ) *
          k_test (Real.log ((p ^ (s + 2) : ℕ) : ℝ))
        have hc_mul_sq : ‖c_ps‖ * Real.sqrt ((p ^ s : ℕ) : ℝ) ≤ (R_supp * M_test) * ((p : ℝ))⁻¹ := by
          by_cases hk0 : k_test (Real.log ((p ^ (s + 2) : ℕ) : ℝ)) = 0
          · have hc0 : c_ps = 0 := by dsimp only [c_ps]; rw [hk0, mul_zero]
            rw [hc0, norm_zero, zero_mul]; positivity
          · have hlog_le : Real.log p ≤ R_supp := by
              have h1 : Real.log p ≤ Real.log ((p ^ (s + 2) : ℕ) : ℝ) :=
                Real.log_le_log hpR_pos (by exact_mod_cast Nat.le_self_pow (by omega) p)
              have h2 : Real.log ((p ^ (s + 2) : ℕ) : ℝ) ≤ R_supp := by
                by_contra hgt; push Not at hgt
                have hnn : 0 ≤ Real.log ((p ^ (s + 2) : ℕ) : ℝ) :=
                  Real.log_nonneg (by exact_mod_cast Nat.one_le_pow (s + 2) p hpr.pos)
                exact hk0 (hsupp _ (by rw [abs_of_nonneg hnn]; exact hgt))
              exact h1.trans h2
            have hsq_split : Real.sqrt ((p ^ (s + 2) : ℕ) : ℝ) = (p : ℝ) * Real.sqrt ((p ^ s : ℕ) : ℝ) := by
              rw [pow_add, Nat.cast_mul, Real.sqrt_mul (by positivity), mul_comm]
              congr 1; rw [Nat.cast_pow, Real.sqrt_sq hpR_pos.le]
            rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)),
              Real.norm_of_nonneg (Real.sqrt_nonneg _), hsq_split]
            calc Real.log p / ((p : ℝ) * Real.sqrt ((p ^ s : ℕ) : ℝ)) * ‖k_test _‖ * Real.sqrt ((p ^ s : ℕ) : ℝ)
                = (Real.log p * ‖k_test (Real.log ((p ^ (s + 2) : ℕ) : ℝ))‖) * ((p : ℝ))⁻¹ := by
                  field_simp [hpR_pos.ne', hsq_pos.ne']
              _ ≤ (R_supp * M_test) * ((p : ℝ))⁻¹ :=
                  mul_le_mul_of_nonneg_right (mul_le_mul hlog_le (hM_bd _) (norm_nonneg _) hR_supp) (by positivity)
        have hbd := gamma1_singleton_offdiag_bound_all_k hk hQ1 hps2 hQsub hCW p W' c_ps hW' B
        have hps_le_2D : p ^ s ≤ 2 ^ D₁ :=
          ((Nat.pow_le_pow_right hpr.pos (by omega : s ≤ s + 2)).trans hleN).trans
            ((Nat.le_succ N).trans (Nat.le_pow_clog (by norm_num) (N + 1)))
        have hlog_le : (((4 * Nat.clog 2 ((2 * Q) ^ 4 * p ^ s + 1) + 81 : ℕ) : ℝ)) ≤ Llog := by
          have hc := Nat.clog_mono_right 2 (Nat.add_le_add_right (Nat.mul_le_mul_left ((2 * Q) ^ 4) hps_le_2D) 1)
          dsimp only [Llog]
          exact_mod_cast (by omega : 4 * Nat.clog 2 ((2 * Q) ^ 4 * p ^ s + 1) + 81 ≤
            4 * Nat.clog 2 ((2 * Q) ^ 4 * 2 ^ D₁ + 1) + 81)
        have hC_pos := gamma1OffDiagConst_pos k
        calc _ ≤ gamma1OffDiagConst k * C_W * ‖c_ps‖ * Llog * Real.sqrt ((p ^ s : ℕ) : ℝ) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) :=
              hbd.trans (by gcongr)
          _ = gamma1OffDiagConst k * C_W * (‖c_ps‖ * Real.sqrt ((p ^ s : ℕ) : ℝ)) * Llog * (Q : ℝ) ^ (-(3 / 2 : ℝ)) := by ring
          _ ≤ gamma1OffDiagConst k * C_W * ((R_supp * M_test) * ((p : ℝ))⁻¹) * Llog * (Q : ℝ) ^ (-(3 / 2 : ℝ)) := by gcongr
          _ = _ := by ring
      have hC_nn : 0 ≤ gamma1OffDiagConst k * C_W * (R_supp * M_test) * Llog * (Q : ℝ) ^ (-(3 / 2 : ℝ)) := by
        have := gamma1OffDiagConst_pos k; positivity
      have hsub_p : (Finset.Icc 2 (Nat.sqrt N)).filter Nat.Prime ⊆ Finset.Ico 1 (Nat.sqrt N + 1) := fun p hp => by
        have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hsum_inv : ∑ p ∈ (Finset.Icc 2 (Nat.sqrt N)).filter Nat.Prime, ((p : ℝ))⁻¹ ≤
          2 * Real.sqrt ((Nat.sqrt N + 1 : ℕ) : ℝ) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_p fun _ _ _ => by positivity).trans
          (sum_inv_Ico_le_two_sqrt (N := Nat.sqrt N + 1) (by omega))
      calc ‖A3‖ ≤ ∑ p ∈ (Finset.Icc 2 (Nat.sqrt N)).filter Nat.Prime,
              ∑ s ∈ (Finset.Icc 1 D₁).filter (fun s => p ^ (s + 2) ≤ N),
                ((p : ℝ))⁻¹ * (gamma1OffDiagConst k * C_W * (R_supp * M_test) * Llog * (Q : ℝ) ^ (-(3 / 2 : ℝ))) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs => hps_bd p hp s hs))
        _ ≤ ∑ p ∈ (Finset.Icc 2 (Nat.sqrt N)).filter Nat.Prime,
              (D₁ : ℝ) * (((p : ℝ))⁻¹ * (gamma1OffDiagConst k * C_W * (R_supp * M_test) * Llog * (Q : ℝ) ^ (-(3 / 2 : ℝ)))) := by
            refine Finset.sum_le_sum fun p _ => ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hc := (Finset.card_filter_le (Finset.Icc 1 D₁) (fun s => p ^ (s + 2) ≤ N)).trans_eq (Nat.card_Icc 1 D₁)
            exact_mod_cast (by omega : ((Finset.Icc 1 D₁).filter (fun s => p ^ (s + 2) ≤ N)).card ≤ D₁)
        _ = (∑ p ∈ (Finset.Icc 2 (Nat.sqrt N)).filter Nat.Prime, ((p : ℝ))⁻¹) *
              ((D₁ : ℝ) * (gamma1OffDiagConst k * C_W * (R_supp * M_test) * Llog * (Q : ℝ) ^ (-(3 / 2 : ℝ)))) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => by ring
        _ ≤ (2 * Real.sqrt ((Nat.sqrt N + 1 : ℕ) : ℝ)) *
              ((D₁ : ℝ) * (gamma1OffDiagConst k * C_W * (R_supp * M_test) * Llog * (Q : ℝ) ^ (-(3 / 2 : ℝ)))) :=
            mul_le_mul_of_nonneg_right hsum_inv (by positivity)
        _ = _ := by ring
    rw [hdecomp]
    have htri1 := norm_add_le (A0 - A1 + A2) A3
    have htri2 := norm_add_le (A0 - A1) A2
    have htri3 := norm_sub_le A0 A1
    linarith
  set Dplus : (q : ℕ) → [NeZero q] → (χ : DirichletCharacter ℂ q) → B.ι q χ → ℂ := fun q _ χ i =>
    (∑' ρ : Gamma1ZeroCarrier q (by omega) (B.b q χ i).1,
      (analyticOrderNatAt (completedLStdGamma1 q (by omega) (B.b q χ i).1) ρ.1 : ℂ) *
        Zeta23.WeilEF.Hfn (halfSplitTest k_test) ρ.1) -
      archTermGamma1 Q (k : ℤ) (halfSplitTest k_test)
  have hcongr : gamma1FamilySum B W 1 (fun q _ χ i =>
      (∑' ρ : Gamma1ZeroCarrier q (by omega) (B.b q χ i).1,
        (analyticOrderNatAt (completedLStdGamma1 q (by omega) (B.b q χ i).1) ρ.1 : ℂ) *
          Zeta23.WeilEF.Hfn k_test ρ.1) - archTermGamma1 Q (k : ℤ) k_test) =
      gamma1FamilySum B W 1 Dplus + conj (gamma1FamilySum B (fun q => conj (W q)) 1 Dplus) := by
    rw [← gamma1FamilySum_conj_eq', ← gamma1FamilySum_add]
    exact gamma1FamilySum_congr B W 1 fun q hq _ χ hχ i =>
      nebentypus_weil_explicit_formula_even_real (q := q) (Q := Q) (by exact_mod_cast hk)
        (hB_new q hq χ hχ i) hk2 hkc heven hreal
  have h1 := hhalf_bound W hW_bd
  have h2 := hhalf_bound (fun q => conj (W q)) (fun q hq => by rw [Complex.norm_conj]; exact hW_bd q hq)
  rw [hcongr]
  calc ‖gamma1FamilySum B W 1 Dplus + conj (gamma1FamilySum B (fun q => conj (W q)) 1 Dplus)‖
      ≤ ‖gamma1FamilySum B W 1 Dplus‖ + ‖gamma1FamilySum B (fun q => conj (W q)) 1 Dplus‖ := by
        simpa [Complex.norm_conj] using norm_add_le (gamma1FamilySum B W 1 Dplus)
          (conj (gamma1FamilySum B (fun q => conj (W q)) 1 Dplus))
    _ ≤ _ := by linarith


/-! ## Concrete Non-Vacuity Witness (`Qset = {5}`, `k = 2` and `k = 3`, `quinticBump`) -/

/-- Non-vacuity witness: `gamma1_even_one_level_density_bound_all_k` instantiated at `Q = 5`,
`Qset = {5}` (with genuinely nonempty `primParityChars 5 2`), `k = 2`, and `quinticBump`. -/
example (B2 : Gamma1CuspBasis 2 {5})
    (hB2 : ∀ q ∈ ({5} : Finset ℕ), ∀ [NeZero q], ∀ χ ∈ primParityChars q 2,
      ∀ i : B2.ι q χ, IsNebentypusHeckeNewform q (2 : ℤ) χ (B2.b q χ i)) :
    (primParityChars 5 2).Nonempty ∧ quinticBump 0 = 1 ∧
    0 ≤ gamma1OffDiagConst 2 ∧
    ∃ B_rhs : ℝ, ‖gamma1FamilySum B2 (fun _ => (1 : ℂ)) 1 (fun q _ χ i =>
      (∑' ρ : Gamma1ZeroCarrier q (by omega) (B2.b q χ i).1,
        (analyticOrderNatAt (completedLStdGamma1 q (by omega) (B2.b q χ i).1) ρ.1 : ℂ) *
          Zeta23.WeilEF.Hfn quinticBump ρ.1) - archTermGamma1 5 (2 : ℤ) quinticBump)‖ ≤ B_rhs := by
  have hQsub : ({5} : Finset ℕ) ⊆ Finset.Ico 5 (2 * 5) := fun q hq => by
    obtain rfl := Finset.mem_singleton.mp hq; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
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
      · constructor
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
  exact ⟨primParityChars_prime_nonempty (by decide) (by omega) 2, quinticBump_zero,
    (gamma1OffDiagConst_pos 2).le, _,
    gamma1_even_one_level_density_bound_all_k (k := 2) (Q := 5) le_rfl (by omega) hQsub
      (C_W := 25) (by norm_num) (fun _ => 1) (fun _ _ => by simp; norm_num) B2 hB2
      contDiff_quinticBump hasCompactSupport_quinticBump quinticBump_even quinticBump_real
      (R_supp := 3 / 2) (M_test := 1) (by norm_num) (by norm_num) hsupp hM_bd⟩

end

end Gamma1Density
