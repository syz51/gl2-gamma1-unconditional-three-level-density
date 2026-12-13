/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-GL2 Gamma1` :
Unconditional Family-Level Off-Diagonal Engine (`k ≥ 3`, ZERO external-hypothesis):
1. `Gamma1CuspBasis`, `gamma1FamilySum`, `gamma1FamilyAbsMass`, and `gamma1OffDiagConst`.
2. Pure-Mathlib absolute summability of the general `(m_pet, p)` Petersson `PosMult q` series
   (`gamma1_petersson_offdiag_summable`) and full dyadic-shell summation of Regions I & II
   (`gamma1_family_offdiag_als_bound`) on actual `nebentypusSubmodule q (k : ℤ) χ` orthogonal bases.
3. Unconditional general `(m_pet, m_chi)` dyadic off-diagonal (`gamma1_dyadic_prime_offdiag_bound`),
   1-level prime (`gamma1_dyadic_prime_offdiag_bound_one`), and prime-square
   (`gamma1_dyadic_prime_sq_offdiag_bound`) bounds + pure-Mathlib `Filter.Tendsto ... (nhds 0)`
   asymptotic decay (`tendsto_log_pow_mul_rpow_neg_zero`, `gamma1_sigma_three_tendsto_zero`).
-/
import Foundations.LibGL2Gamma1.BesselThreeRegionSeparation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log

set_option autoImplicit false

namespace Foundations.LibGL2Gamma1

open Complex Real Finset Filter Topology CongruenceSubgroup
open FormalMath.ModularForms Foundations.LibGL2
open scoped Real BigOperators Classical ComplexConjugate InnerProductSpace

/-! ## 1. Orthogonal Spanning Basis Bundle & Family Sum Primitives -/

/-- Bundled orthogonal normalized spanning bases of `nebentypusSubmodule q (k : ℤ) χ`
for all `(q, χ)` with `q ∈ Qset` (`q ≠ 0`) and `χ ∈ primParityChars q k`. -/
structure Gamma1CuspBasis (k : ℕ) (Qset : Finset ℕ) where
  ι : (q : ℕ) → [NeZero q] → DirichletCharacter ℂ q → Type
  [instFintype : ∀ (q : ℕ) [NeZero q] χ, Fintype (ι q χ)]
  b : (q : ℕ) → [NeZero q] → (χ : DirichletCharacter ℂ q) → ι q χ → nebentypusSubmodule q (k : ℤ) χ
  hne : ∀ q ∈ Qset, ∀ [NeZero q], ∀ χ ∈ primParityChars q k, ∀ i, b q χ i ≠ 0
  h1 : ∀ q ∈ Qset, ∀ [NeZero q], ∀ χ ∈ primParityChars q k, ∀ i,
    RamanujanPeterssonNebentypus.coeff (b q χ i).1 1 = 1
  horth : ∀ q ∈ Qset, ∀ [NeZero q], ∀ χ ∈ primParityChars q k,
    Pairwise fun i j => ⟪b q χ i, b q χ j⟫_ℂ = 0
  hspan : ∀ q ∈ Qset, ∀ [NeZero q], ∀ χ ∈ primParityChars q k,
    Submodule.span ℂ (Set.range (b q χ)) = ⊤

attribute [instance] Gamma1CuspBasis.instFintype

/-- Harmonic `Γ₁(q)` primitive-character family average (with optional `m`-twist `χ(m)`):
`∑_{q ∈ Qset} W(q) ∑_{χ ∈ primParityChars q k} χ(m) ∑_i ω_i · F(q, χ, i)`. -/
noncomputable def gamma1FamilySum {k : ℕ} {Qset : Finset ℕ} (B : Gamma1CuspBasis k Qset)
    (W : ℕ → ℂ) (m : ℕ)
    (F : (q : ℕ) → [NeZero q] → (χ : DirichletCharacter ℂ q) → B.ι q χ → ℂ) : ℂ :=
  ∑ q ∈ Qset, if hq : q = 0 then (0 : ℂ) else
    letI : NeZero q := ⟨hq⟩
    W q * ∑ χ ∈ primParityChars q k, χ (m : ZMod q) *
      ∑ i : B.ι q χ, (harmonicWeightNebentypus q k χ (B.b q χ i) : ℂ) * F q χ i

/-- Total absolute harmonic mass `∑_{q ∈ Qset} ‖W(q)‖ ∑_{χ} ∑_i |ω_i|` of the family. -/
noncomputable def gamma1FamilyAbsMass {k : ℕ} {Qset : Finset ℕ} (B : Gamma1CuspBasis k Qset)
    (W : ℕ → ℂ) : ℝ :=
  ∑ q ∈ Qset, if hq : q = 0 then (0 : ℝ) else
    letI : NeZero q := ⟨hq⟩
    ‖W q‖ * ∑ χ ∈ primParityChars q k,
      ∑ i : B.ι q χ, |harmonicWeightNebentypus q k χ (B.b q χ i)|

lemma gamma1FamilySum_congr {k : ℕ} {Qset : Finset ℕ} (B : Gamma1CuspBasis k Qset) (W : ℕ → ℂ) (m : ℕ)
    {F G : (q : ℕ) → [NeZero q] → (χ : DirichletCharacter ℂ q) → B.ι q χ → ℂ}
    (h : ∀ q ∈ Qset, ∀ [NeZero q], ∀ χ ∈ primParityChars q k, ∀ i, F q χ i = G q χ i) :
    gamma1FamilySum B W m F = gamma1FamilySum B W m G := by
  refine Finset.sum_congr rfl fun q hq => ?_; split_ifs with hq0; · rfl
  · let _ : NeZero q := ⟨hq0⟩
    exact congrArg (W q * ·) (Finset.sum_congr rfl fun χ hχ =>
      congrArg (χ (m : ZMod q) * ·) (Finset.sum_congr rfl fun i _ => congrArg _ (h q hq χ hχ i)))

lemma gamma1FamilySum_zero {k : ℕ} {Qset : Finset ℕ} (B : Gamma1CuspBasis k Qset) (W : ℕ → ℂ) (m : ℕ) :
    gamma1FamilySum B W m (fun _ _ _ _ => 0) = 0 := by
  unfold gamma1FamilySum; refine Finset.sum_eq_zero fun q _ => ?_; split_ifs <;> simp

lemma gamma1FamilySum_add {k : ℕ} {Qset : Finset ℕ} (B : Gamma1CuspBasis k Qset) (W : ℕ → ℂ) (m : ℕ)
    (F G : (q : ℕ) → [NeZero q] → (χ : DirichletCharacter ℂ q) → B.ι q χ → ℂ) :
    gamma1FamilySum B W m (fun q _ χ i => F q χ i + G q χ i) = gamma1FamilySum B W m F + gamma1FamilySum B W m G := by
  unfold gamma1FamilySum; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_; split_ifs with hq0; · simp
  · let _ : NeZero q := ⟨hq0⟩; simp_rw [mul_add, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib, mul_add]

lemma gamma1FamilySum_sub {k : ℕ} {Qset : Finset ℕ} (B : Gamma1CuspBasis k Qset) (W : ℕ → ℂ) (m : ℕ)
    (F G : (q : ℕ) → [NeZero q] → (χ : DirichletCharacter ℂ q) → B.ι q χ → ℂ) :
    gamma1FamilySum B W m (fun q _ χ i => F q χ i - G q χ i) = gamma1FamilySum B W m F - gamma1FamilySum B W m G := by
  unfold gamma1FamilySum; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_; split_ifs with hq0; · simp
  · let _ : NeZero q := ⟨hq0⟩; simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib, mul_sub]

lemma gamma1FamilySum_neg {k : ℕ} {Qset : Finset ℕ} (B : Gamma1CuspBasis k Qset) (W : ℕ → ℂ) (m : ℕ)
    (F : (q : ℕ) → [NeZero q] → (χ : DirichletCharacter ℂ q) → B.ι q χ → ℂ) :
    gamma1FamilySum B W m (fun q _ χ i => -F q χ i) = -gamma1FamilySum B W m F := by
  unfold gamma1FamilySum; rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_; split_ifs with hq0; · simp
  · let _ : NeZero q := ⟨hq0⟩; simp_rw [mul_neg, Finset.sum_neg_distrib, mul_neg, Finset.sum_neg_distrib, mul_neg]

lemma gamma1FamilySum_finset_sum {k : ℕ} {Qset : Finset ℕ} {α : Type*} (s : Finset α)
    (B : Gamma1CuspBasis k Qset) (W : ℕ → ℂ) (m : ℕ)
    (F : α → (q : ℕ) → [NeZero q] → (χ : DirichletCharacter ℂ q) → B.ι q χ → ℂ) :
    gamma1FamilySum B W m (fun q _ χ i => ∑ a ∈ s, F a q χ i) =
      ∑ a ∈ s, gamma1FamilySum B W m (F a) := by
  induction s using Finset.induction_on with
  | empty => simpa using gamma1FamilySum_zero B W m
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]; rw [gamma1FamilySum_add, ih]

lemma norm_gamma1FamilySum_le_mul_absMass {k : ℕ} {Qset : Finset ℕ} (B : Gamma1CuspBasis k Qset)
    (W : ℕ → ℂ) (m : ℕ) (C : ℝ)
    (F : (q : ℕ) → [NeZero q] → (χ : DirichletCharacter ℂ q) → B.ι q χ → ℂ)
    (hF : ∀ q ∈ Qset, ∀ [NeZero q], ∀ χ ∈ primParityChars q k, ∀ i, ‖F q χ i‖ ≤ C) :
    ‖gamma1FamilySum B W m F‖ ≤ C * gamma1FamilyAbsMass B W := by
  unfold gamma1FamilySum gamma1FamilyAbsMass
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => ?_)
  split_ifs with hq0; · simp
  · let _ : NeZero q := ⟨hq0⟩
    rw [norm_mul, ← mul_left_comm]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun χ hχ => ?_
    rw [norm_mul, Finset.mul_sum]
    have hχ1 : ‖χ (m : ZMod q)‖ ≤ 1 := χ.norm_le_one _
    calc ‖χ (m : ZMod q)‖ * ‖∑ i : B.ι q χ, (harmonicWeightNebentypus q k χ (B.b q χ i) : ℂ) * F q χ i‖
        ≤ 1 * ∑ i : B.ι q χ, ‖(harmonicWeightNebentypus q k χ (B.b q χ i) : ℂ) * F q χ i‖ :=
          mul_le_mul hχ1 (norm_sum_le _ _) (norm_nonneg _) zero_le_one
      _ = ∑ i : B.ι q χ, ‖F q χ i‖ * |harmonicWeightNebentypus q k χ (B.b q χ i)| := by
          rw [one_mul]; refine Finset.sum_congr rfl fun i _ => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      _ ≤ ∑ i : B.ι q χ, C * |harmonicWeightNebentypus q k χ (B.b q χ i)| :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hF q hq χ hχ i) (abs_nonneg _)

lemma tendsto_sum_finset_gamma1 {α : Type*} (s : Finset α) (f : α → ℕ → ℂ) (L : α → ℂ)
    (h : ∀ a ∈ s, Tendsto (f a) atTop (nhds (L a))) :
    Tendsto (fun K => ∑ a ∈ s, f a K) atTop (nhds (∑ a ∈ s, L a)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- Explicit unconditional `O_k(1)` family off-diagonal constant combining Region I (`BesselMellinL1`)
and the full geometric Region II tail (`BesselThreeRegionSeparation`):
`C_off(k) := 2π · (besselMellinL1Const k · √234 + 2 √2 · besselRegion2Const k)`. -/
noncomputable def gamma1OffDiagConst (k : ℕ) : ℝ :=
  2 * π * (besselMellinL1Const k * Real.sqrt 234 + 2 * Real.sqrt 2 * besselRegion2Const k)

lemma gamma1OffDiagConst_pos (k : ℕ) : 0 < gamma1OffDiagConst k := by
  have := besselMellinL1Const_pos k; have := besselRegion2Const_pos k; unfold gamma1OffDiagConst; positivity

/-- Trivial Kloosterman bound `‖S_χ(a, b; c)‖ ≤ c` for `c ≥ 1`. -/
lemma norm_kloostermanSumChi_le_nat (q : ℕ) (χ : DirichletCharacter ℂ q) (a b : ℤ)
    (c : ℕ) [NeZero c] :
    ‖kloostermanSumChi q χ a b c‖ ≤ (c : ℝ) := by
  rw [kloostermanSumChi_eq_sum]
  calc _ ≤ ∑ d : (ZMod c)ˣ, ‖conj (χ ((d.val.val : ℕ) : ZMod q)) *
            addCharMod c ((a : ZMod c) * ((d⁻¹ : (ZMod c)ˣ) : ZMod c) + (b : ZMod c) * (d : ZMod c))‖ :=
          norm_sum_le _ _
    _ ≤ ∑ _d : (ZMod c)ˣ, (1 : ℝ) := Finset.sum_le_sum fun d _ => by
          rw [norm_mul, Complex.norm_conj, norm_addCharMod, mul_one]; exact χ.norm_le_one _
    _ = (c.totient : ℝ) := by simp [ZMod.card_units_eq_totient]
    _ ≤ (c : ℝ) := by exact_mod_cast Nat.totient_le c

/-- Pure-Mathlib absolute summability of the general `(m_pet, p)` Petersson `PosMult q` series (`k ≥ 3`). -/
lemma gamma1_petersson_offdiag_summable (q : ℕ) [NeZero q] {k : ℕ} (hk : 3 ≤ k)
    (χ : DirichletCharacter ℂ q) (m_pet p : ℕ) :
    Summable fun c : PosMult q =>
      (kloostermanSumChi q χ (m_pet : ℤ) (p : ℤ) c.1 / (c.1 : ℂ)) *
        Complex.besselJ ((k - 1 : ℕ) : ℂ) ((4 * π * Real.sqrt ((m_pet * p : ℕ) : ℝ) / (c.1 : ℝ) : ℝ) : ℂ) := by
  have hsum_pm : Summable fun c : PosMult q => (((c.1 : ℕ) : ℝ) ^ 2)⁻¹ :=
    ((Real.summable_nat_pow_inv (p := 2)).mpr (by omega)).comp_injective fun _ _ h => Subtype.ext h
  let B : ℝ := (2 * π * Real.sqrt ((m_pet * p : ℕ) : ℝ)) ^ (k - 1) / ((k - 1).factorial : ℝ)
  have hnorm_le : ∀ c : PosMult q,
      ‖(kloostermanSumChi q χ (m_pet : ℤ) (p : ℤ) c.1 / (c.1 : ℂ)) *
          Complex.besselJ ((k - 1 : ℕ) : ℂ) ((4 * π * Real.sqrt ((m_pet * p : ℕ) : ℝ) / (c.1 : ℝ) : ℝ) : ℂ)‖ ≤
        B * (((c.1 : ℕ) : ℝ) ^ 2)⁻¹ := fun c => by
    have hc_pos : 0 < c.1 := c.2.1; let _ : NeZero c.1 := ⟨hc_pos.ne'⟩
    have hcR_pos : (0 : ℝ) < (c.1 : ℝ) := Nat.cast_pos.mpr hc_pos
    have hK_le : ‖kloostermanSumChi q χ (m_pet : ℤ) (p : ℤ) c.1 / (c.1 : ℂ)‖ ≤ 1 := by
      rw [norm_div, Complex.norm_natCast, div_le_one hcR_pos]
      exact norm_kloostermanSumChi_le_nat q χ (m_pet : ℤ) (p : ℤ) c.1
    have hJ_le := norm_besselJ_ofReal_le_pow (k - 1) (4 * π * Real.sqrt ((m_pet * p : ℕ) : ℝ) / (c.1 : ℝ))
    have harg : |4 * π * Real.sqrt ((m_pet * p : ℕ) : ℝ) / (c.1 : ℝ)| / 2 =
        2 * π * Real.sqrt ((m_pet * p : ℕ) : ℝ) / (c.1 : ℝ) := by rw [abs_of_nonneg (by positivity)]; ring
    rw [harg, div_pow] at hJ_le
    have hinv_le : ((c.1 : ℝ) ^ (k - 1))⁻¹ ≤ ((c.1 : ℝ) ^ 2)⁻¹ :=
      inv_anti₀ (pow_pos hcR_pos 2) (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ c.1)) (by omega))
    rw [norm_mul]
    calc _ ≤ 1 * ((2 * π * Real.sqrt ((m_pet * p : ℕ) : ℝ)) ^ (k - 1) / (c.1 : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ)) :=
          mul_le_mul hK_le hJ_le (norm_nonneg _) zero_le_one
      _ = B * ((c.1 : ℝ) ^ (k - 1))⁻¹ := by dsimp only [B]; ring
      _ ≤ B * ((c.1 : ℝ) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hinv_le (by positivity)
  exact Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le (hsum_pm.mul_left B))

/-- Partial-sum convergence of `PosMult q` sums over `[1, 2^K)` as `K → ∞`. -/
lemma tendsto_posMult_dyadic_cutoff {q : ℕ} {f : ℕ → ℂ}
    (hf : Summable fun c : PosMult q => f c.1) :
    Tendsto (fun K : ℕ => ∑ c ∈ (Finset.Ico 1 (2 ^ K)).filter (fun c => q ∣ c), f c)
      atTop (nhds (∑' c : PosMult q, f c.1)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨s, hs⟩ := Metric.tendsto_atTop.mp hf.hasSum ε hε
  let M : ℕ := s.sup (fun c => c.1) + 1
  refine ⟨Nat.clog 2 M, fun K hK => ?_⟩
  have h2K : M ≤ 2 ^ K := (Nat.le_pow_clog (by norm_num : 1 < 2) M).trans
    (Nat.pow_le_pow_right (by norm_num) hK)
  let t : Finset (PosMult q) := ((Finset.Ico 1 (2 ^ K)).filter (fun c => q ∣ c)).attach.map
    ⟨fun (x : {c // c ∈ (Finset.Ico 1 (2 ^ K)).filter (fun c => q ∣ c)}) =>
        (⟨x.1, (Finset.mem_Ico.mp (Finset.mem_filter.mp x.2).1).1, (Finset.mem_filter.mp x.2).2⟩ : PosMult q),
      fun _ _ h => Subtype.ext (congrArg (fun z : PosMult q => z.1) h)⟩
  have hst : s ⊆ t := fun c hc => by
    have hc_le : c.1 < M := Nat.lt_succ_of_le (Finset.le_sup (f := fun x : PosMult q => x.1) hc)
    have hc_mem : c.1 ∈ (Finset.Ico 1 (2 ^ K)).filter (fun n => q ∣ n) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨c.2.1, lt_of_lt_of_le hc_le h2K⟩, c.2.2⟩
    exact Finset.mem_map.mpr ⟨⟨c.1, hc_mem⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
  rw [show ∑ c ∈ (Finset.Ico 1 (2 ^ K)).filter (fun c => q ∣ c), f c = ∑ c ∈ t, f c.1 by
    rw [Finset.sum_map]; exact (Finset.sum_attach _ f).symm]
  exact hs t hst

/-- Partition `[1, 2^K)` into disjoint dyadic shells `[2^d, 2·2^d)` for `d ∈ range K`. -/
lemma sum_Ico_one_pow_two_eq_dyadic (K : ℕ) (g : ℕ → ℂ) :
    ∑ q' ∈ Finset.Ico 1 (2 ^ K), g q' =
      ∑ d ∈ Finset.range K, ∑ q' ∈ Finset.Ico (2 ^ d) (2 * 2 ^ d), g q' := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hsplit : Finset.Ico 1 (2 ^ (K + 1)) =
        Finset.Ico 1 (2 ^ K) ∪ Finset.Ico (2 ^ K) (2 * 2 ^ K) := by
      have h1 : 1 ≤ 2 ^ K := Nat.one_le_two_pow
      ext x; simp only [Finset.mem_Ico, Finset.mem_union, pow_succ']; omega
    have hdisj : Disjoint (Finset.Ico 1 (2 ^ K)) (Finset.Ico (2 ^ K) (2 * 2 ^ K)) :=
      Finset.disjoint_left.mpr fun _ hx1 hx2 => by rw [Finset.mem_Ico] at hx1 hx2; omega
    rw [hsplit, Finset.sum_union hdisj, ih, Finset.sum_range_succ]

/-- Helper `ℓ²` bound on `W` supported on `Qset ⊆ Ico Q (2Q)`. -/
lemma sqrt_sum_weight_le {Q : ℕ} (hQ : 1 ≤ Q) {Qset : Finset ℕ}
    (hQsub : Qset ⊆ Finset.Ico Q (2 * Q)) {C_W : ℝ} (hCW : 0 ≤ C_W) (W : ℕ → ℂ)
    (hW_bd : ∀ q ∈ Qset, ‖W q‖ ≤ C_W / (Q : ℝ) ^ 2) :
    Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2) ≤ C_W * (Q : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hcardQ : (Qset.card : ℝ) ≤ (Q : ℝ) := by
    have hc : Qset.card ≤ (Finset.Ico Q (2 * Q)).card := Finset.card_le_card hQsub
    rw [Nat.card_Ico, show 2 * Q - Q = Q by omega] at hc; exact_mod_cast hc
  have hsum : ∑ q ∈ Qset, ‖W q‖ ^ 2 ≤ (C_W * (Q : ℝ) ^ (-(3 / 2 : ℝ))) ^ 2 := by
    calc ∑ q ∈ Qset, ‖W q‖ ^ 2 ≤ ∑ _q ∈ Qset, (C_W / (Q : ℝ) ^ 2) ^ 2 :=
          Finset.sum_le_sum fun q hq => pow_le_pow_left₀ (norm_nonneg _) (hW_bd q hq) 2
      _ = (Qset.card : ℝ) * (C_W / (Q : ℝ) ^ 2) ^ 2 := by simp
      _ ≤ (Q : ℝ) * (C_W / (Q : ℝ) ^ 2) ^ 2 := mul_le_mul_of_nonneg_right hcardQ (sq_nonneg _)
      _ = (C_W * (Q : ℝ) ^ (-(3 / 2 : ℝ))) ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast ((Q : ℝ) ^ _), ← Real.rpow_mul hQ_pos.le,
            show (-(3 / 2 : ℝ)) * (2 : ℕ) = -3 by push_cast; ring, Real.rpow_neg hQ_pos.le,
            show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast, div_pow]
          field_simp [hQ_pos.ne']
  exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by positivity))

/-! ## 2. Master Unconditional Family-Level Off-Diagonal Bound (`k ≥ 3`) -/

/-- **MASTER UNCONDITIONAL FAMILY-LEVEL OFF-DIAGONAL BOUND (General `(m_pet, m_chi)`, `k ≥ 3`, ZERO external-hypothesis):**
For EVERY weight `k ≥ 3`, EVERY `m_pet ≥ 1`, EVERY dyadic range `P ≥ 1`, EVERY `S ⊆ Ico P (2P)` with
`∀ p ∈ S, m_pet ≠ p`, EVERY finite set `Qset` of positive levels, EVERY `m_chi : ℕ`, EVERY `W, α : ℕ → ℂ`,
and EVERY orthogonal normalized spanning basis bundle `B : Gamma1CuspBasis k Qset`:
`‖gamma1FamilySum B W m_chi (fun q _ χ i => conj (λ_i(m_pet)) * ∑ p ∈ S, α p * λ_i(p))‖`
`≤ gamma1OffDiagConst k · (Nat.clog 2 (m_pet * P) + 1) · √(m_pet * P) · √(∑_{q ∈ Qset} ‖W(q)‖²) · √(∑_{p ∈ S} ‖α_p‖²)`. -/
theorem gamma1_family_offdiag_als_bound {k m_pet P : ℕ} (hk : 3 ≤ k) (hm_pet : 1 ≤ m_pet) (hP : 1 ≤ P)
    {S : Finset ℕ} (hS : S ⊆ Finset.Ico P (2 * P)) (hS_ne : ∀ p ∈ S, m_pet ≠ p)
    {Qset : Finset ℕ} (hQset : ∀ q ∈ Qset, 1 ≤ q) (m_chi : ℕ) (W α : ℕ → ℂ)
    (B : Gamma1CuspBasis k Qset) :
    ‖gamma1FamilySum B W m_chi (fun q _ χ i =>
        conj (normHeckeCoeffGamma1 (B.b q χ i).1 m_pet) *
          ∑ p ∈ S, α p * normHeckeCoeffGamma1 (B.b q χ i).1 p)‖ ≤
      gamma1OffDiagConst k * ((Nat.clog 2 (m_pet * P) : ℝ) + 1) * Real.sqrt ((m_pet * P : ℕ) : ℝ) *
        Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2) * Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2) := by
  let Jker : ℕ → ℕ → ℂ := fun q' p =>
    Complex.besselJ ((k - 1 : ℕ) : ℂ) ((4 * π * Real.sqrt ((m_pet * p : ℕ) : ℝ) / (q' : ℝ) : ℝ) : ℂ)
  have hpet :
      gamma1FamilySum B W m_chi (fun q _ χ i =>
          conj (normHeckeCoeffGamma1 (B.b q χ i).1 m_pet) *
            ∑ p ∈ S, α p * normHeckeCoeffGamma1 (B.b q χ i).1 p) =
        2 * π * Complex.I ^ (-(k : ℤ)) *
          ∑ q ∈ Qset, W q * ∑ χ ∈ primParityChars q k, χ (m_chi : ZMod q) *
            ∑ p ∈ S, α p * ∑' c : PosMult q,
              (kloostermanSumChi q χ (m_pet : ℤ) (p : ℤ) c.1 / (c.1 : ℂ)) * Jker c.1 p := by
    unfold gamma1FamilySum; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq_ne : q ≠ 0 := by have := hQset q hq; omega
    rw [dite_eq_right hq_ne]; let _ : NeZero q := ⟨hq_ne⟩
    rw [mul_left_comm (2 * π * Complex.I ^ (-(k : ℤ)))]; congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ hχ => ?_
    have hχ_par : χ (-1) = (-1 : ℂ) ^ k := (Finset.mem_filter.mp hχ).2.2
    rw [mul_left_comm (2 * π * Complex.I ^ (-(k : ℤ)))]; congr 1; rw [Finset.mul_sum]
    have hswap : ∑ i : B.ι q χ, (harmonicWeightNebentypus q k χ (B.b q χ i) : ℂ) *
          (conj (normHeckeCoeffGamma1 (B.b q χ i).1 m_pet) *
            ∑ p ∈ S, α p * normHeckeCoeffGamma1 (B.b q χ i).1 p) =
        ∑ p ∈ S, α p * ∑ i : B.ι q χ,
          (harmonicWeightNebentypus q k χ (B.b q χ i) : ℂ) *
            conj (normHeckeCoeffGamma1 (B.b q χ i).1 m_pet) * normHeckeCoeffGamma1 (B.b q χ i).1 p := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hswap]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp1 : 1 ≤ p := by have := (Finset.mem_Ico.mp (hS hp)).1; omega
    rw [petersson_offdiag_term_nebentypus q hk hχ_par hm_pet hp1 (hS_ne p hp) (B.b q χ)
      (B.hne q hq χ hχ) (B.horth q hq χ hχ) (B.hspan q hq χ hχ)]; ring
  let T : ℕ → ℂ := fun K =>
    ∑ q ∈ Qset, W q * ∑ χ ∈ primParityChars q k, χ (m_chi : ZMod q) *
      ∑ q' ∈ (Finset.Ico 1 (2 ^ K)).filter (fun q' => q ∣ q'),
        ∑ p ∈ S, α p * (kloostermanSumChi q χ (m_pet : ℤ) (p : ℤ) q' / (q' : ℂ)) * Jker q' p
  have hT_tendsto : Tendsto T atTop (nhds (
      ∑ q ∈ Qset, W q * ∑ χ ∈ primParityChars q k, χ (m_chi : ZMod q) *
        ∑ p ∈ S, α p * ∑' c : PosMult q,
          (kloostermanSumChi q χ (m_pet : ℤ) (p : ℤ) c.1 / (c.1 : ℂ)) * Jker c.1 p)) := by
    have hT_rew : ∀ K, T K = ∑ q ∈ Qset, W q * ∑ χ ∈ primParityChars q k, χ (m_chi : ZMod q) *
        ∑ p ∈ S, α p * ∑ q' ∈ (Finset.Ico 1 (2 ^ K)).filter (fun q' => q ∣ q'),
          (kloostermanSumChi q χ (m_pet : ℤ) (p : ℤ) q' / (q' : ℂ)) * Jker q' p := fun K => by
      refine Finset.sum_congr rfl fun q _ => congrArg (W q * ·) (Finset.sum_congr rfl fun χ _ => congrArg _ ?_)
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    refine (tendsto_congr fun K => (hT_rew K).symm).mp ?_
    refine tendsto_sum_finset_gamma1 Qset _ _ fun q hq => tendsto_const_nhds.mul ?_
    let _ : NeZero q := ⟨by have := hQset q hq; omega⟩
    refine tendsto_sum_finset_gamma1 (primParityChars q k) _ _ fun χ _ => tendsto_const_nhds.mul ?_
    refine tendsto_sum_finset_gamma1 S _ _ fun p _ => tendsto_const_nhds.mul ?_
    exact tendsto_posMult_dyadic_cutoff (gamma1_petersson_offdiag_summable q hk χ m_pet p)
  let cW : (q' : ℕ) → [NeZero q'] → (ZMod q')ˣ → ℂ := fun _ _ y => reducedFractionCoeff Qset k m_pet m_chi W y
  have hmass_bd : ∀ Q' : ℕ, 1 ≤ Q' → dyadicCoeffMass Q' cW ≤ 2 * ∑ q ∈ Qset, ‖W q‖ ^ 2 := fun Q' hQ' =>
    (le_of_eq (Finset.sum_congr rfl fun _ _ => rfl)).trans (gamma1_dyadic_shell_l2_bound hQ' hQset k m_pet m_chi W)
  let d₀ : ℕ := (Nat.clog 2 (m_pet * P) + 1) / 2
  have hd₀_hi : m_pet * P ≤ (2 ^ d₀) ^ 2 := by
    rw [← pow_mul]
    exact (Nat.le_pow_clog (by norm_num : 1 < 2) (m_pet * P)).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hd₀_lo : ∀ d < d₀, (2 ^ d) ^ 2 ≤ m_pet * P := fun d hd => by
    rw [← pow_mul, mul_comm d 2]
    exact ((Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega : 2 * d < Nat.clog 2 (m_pet * P))).le
  have hT_bound : ∀ K : ℕ, ‖T K‖ ≤
      (besselMellinL1Const k * Real.sqrt 234 + 2 * Real.sqrt 2 * besselRegion2Const k) *
        ((Nat.clog 2 (m_pet * P) : ℝ) + 1) * Real.sqrt ((m_pet * P : ℕ) : ℝ) *
        Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2) * Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2) := by
    intro K
    have hreg := gamma1_petersson_reduced_fraction_regroup_finset Qset (Finset.Ico 1 (2 ^ K)) S
      (fun q' hq' => by have := (Finset.mem_Ico.mp hq').1; omega) k m_pet m_chi W α Jker
    dsimp only [T]; rw [hreg, sum_Ico_one_pow_two_eq_dyadic K]
    have htri : ‖∑ d ∈ Finset.range K, dyadicBilinearSum (2 ^ d) S cW α Jker‖ ≤
        ∑ d ∈ (Finset.range K).filter (· < d₀), ‖dyadicBilinearSum (2 ^ d) S cW α Jker‖ +
        ∑ d ∈ (Finset.range K).filter (fun d => ¬ d < d₀), ‖dyadicBilinearSum (2 ^ d) S cW α Jker‖ := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range K) (· < d₀)]
      exact (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))
    have hReg1 : ∑ d ∈ (Finset.range K).filter (· < d₀), ‖dyadicBilinearSum (2 ^ d) S cW α Jker‖ ≤
        (d₀ : ℝ) * (besselMellinL1Const k * Real.sqrt 234 * Real.sqrt ((m_pet * P : ℕ) : ℝ) *
          Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2) * Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2)) := by
      have hcard : ((Finset.range K).filter (· < d₀)).card ≤ d₀ :=
        (Finset.card_le_card fun d hd => Finset.mem_range.mpr (Finset.mem_filter.mp hd).2).trans_eq (Finset.card_range d₀)
      have hterm : ∀ d ∈ (Finset.range K).filter (· < d₀),
          ‖dyadicBilinearSum (2 ^ d) S cW α Jker‖ ≤
            besselMellinL1Const k * Real.sqrt 234 * Real.sqrt ((m_pet * P : ℕ) : ℝ) *
              Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2) * Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2) := fun d hd => by
        have h1d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        have hb := bessel_region1_als_bound (k := k) (m := m_pet) (P := P) (Q' := 2 ^ d)
          (by omega) hm_pet hP h1d (hd₀_lo d (Finset.mem_filter.mp hd).2) hS cW α
        have hm := Real.sqrt_le_sqrt (hmass_bd (2 ^ d) h1d); rw [Real.sqrt_mul (by norm_num)] at hm
        have hsq234 : Real.sqrt (117 * ((m_pet * P : ℕ) : ℝ)) * Real.sqrt 2 =
            Real.sqrt 234 * Real.sqrt ((m_pet * P : ℕ) : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), mul_right_comm, ← Real.sqrt_mul (by norm_num)]; norm_num
        calc _ ≤ besselMellinL1Const k * Real.sqrt (117 * ((m_pet * P : ℕ) : ℝ)) *
              (Real.sqrt 2 * Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2)) * Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2) :=
              hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm
                (mul_nonneg (besselMellinL1Const_pos k).le (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _))
          _ = besselMellinL1Const k * (Real.sqrt (117 * ((m_pet * P : ℕ) : ℝ)) * Real.sqrt 2) *
              Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2) * Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2) := by ring
          _ = _ := by rw [hsq234]; ring
      calc _ ≤ ∑ _d ∈ (Finset.range K).filter (· < d₀), _ := Finset.sum_le_sum hterm
        _ = (((Finset.range K).filter (· < d₀)).card : ℝ) * _ := by simp
        _ ≤ (d₀ : ℝ) * _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by
            have := besselMellinL1Const_pos k; positivity)
    have hReg2 : ∑ d ∈ (Finset.range K).filter (fun d => ¬ d < d₀), ‖dyadicBilinearSum (2 ^ d) S cW α Jker‖ ≤
        2 * Real.sqrt 2 * besselRegion2Const k * Real.sqrt ((m_pet * P : ℕ) : ℝ) *
          Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2) * Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2) := by
      have hterm : ∀ d ∈ (Finset.range K).filter (fun d => ¬ d < d₀),
          ‖dyadicBilinearSum (2 ^ d) S cW α Jker‖ ≤
            (Real.sqrt ((m_pet * P : ℕ) : ℝ) / ((2 ^ (d - d₀) * 2 ^ d₀ : ℕ) : ℝ)) ^ (k - 2) *
              (Real.sqrt 2 * besselRegion2Const k * Real.sqrt ((m_pet * P : ℕ) : ℝ) *
                Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2) * Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2)) := fun d hd => by
        have hd_ge : d₀ ≤ d := not_lt.mp (Finset.mem_filter.mp hd).2
        have h1d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        have hpow_ge : m_pet * P ≤ (2 ^ d) ^ 2 :=
          hd₀_hi.trans (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) hd_ge) 2)
        have hb := bessel_region2_series_als_bound (k := k) (m := m_pet) (P := P) (Q' := 2 ^ d)
          (by omega) hm_pet hP h1d hpow_ge hS cW α
        have hm := Real.sqrt_le_sqrt (hmass_bd (2 ^ d) h1d); rw [Real.sqrt_mul (by norm_num)] at hm
        rw [show 2 ^ (d - d₀) * 2 ^ d₀ = 2 ^ d by rw [← pow_add, Nat.sub_add_cancel hd_ge]]
        calc _ ≤ besselRegion2Const k * Real.sqrt ((m_pet * P : ℕ) : ℝ) *
              (Real.sqrt ((m_pet * P : ℕ) : ℝ) / ((2 ^ d : ℕ) : ℝ)) ^ (k - 2) *
              (Real.sqrt 2 * Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2)) * Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2) :=
              hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm
                (mul_nonneg (mul_nonneg (besselRegion2Const_pos k).le (Real.sqrt_nonneg _)) (by positivity)))
                (Real.sqrt_nonneg _))
          _ = _ := by ring
      have hsub_sum : ∑ d ∈ (Finset.range K).filter (fun d => ¬ d < d₀),
            (Real.sqrt ((m_pet * P : ℕ) : ℝ) / ((2 ^ (d - d₀) * 2 ^ d₀ : ℕ) : ℝ)) ^ (k - 2) ≤
          ∑ j ∈ Finset.range K, (Real.sqrt ((m_pet * P : ℕ) : ℝ) / ((2 ^ j * 2 ^ d₀ : ℕ) : ℝ)) ^ (k - 2) := by
        have himg : ((Finset.range K).filter (fun d => ¬ d < d₀)).image (fun d => d - d₀) ⊆ Finset.range K := by
          intro j hj; obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hj
          exact Finset.mem_range.mpr (by have := Finset.mem_range.mp (Finset.mem_filter.mp hd).1; omega)
        have hinj : Set.InjOn (fun d => d - d₀) ↑((Finset.range K).filter (fun d => ¬ d < d₀)) := by
          intro d₁ hd₁ d₂ hd₂ h; simp only [Finset.mem_coe, Finset.mem_filter] at hd₁ hd₂; dsimp only at h; omega
        rw [← Finset.sum_image (f := fun j => (Real.sqrt ((m_pet * P : ℕ) : ℝ) / ((2 ^ j * 2 ^ d₀ : ℕ) : ℝ)) ^ (k - 2)) hinj]
        exact Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity
      have hgeom := bessel_tail_geometric_sum_le_two (k := k) (P := m_pet * P) (Q'₀ := 2 ^ d₀)
        hk Nat.one_le_two_pow hd₀_hi K
      calc _ ≤ (∑ d ∈ (Finset.range K).filter (fun d => ¬ d < d₀),
              (Real.sqrt ((m_pet * P : ℕ) : ℝ) / ((2 ^ (d - d₀) * 2 ^ d₀ : ℕ) : ℝ)) ^ (k - 2)) *
            (Real.sqrt 2 * besselRegion2Const k * Real.sqrt ((m_pet * P : ℕ) : ℝ) *
              Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2) * Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2)) := by
            rw [Finset.sum_mul]; exact Finset.sum_le_sum hterm
        _ ≤ 2 * _ := mul_le_mul_of_nonneg_right (hsub_sum.trans hgeom) (by have := besselRegion2Const_pos k; positivity)
        _ = _ := by ring
    have hd₀_le : (d₀ : ℝ) ≤ (Nat.clog 2 (m_pet * P) : ℝ) + 1 := by exact_mod_cast (by omega : d₀ ≤ Nat.clog 2 (m_pet * P) + 1)
    have h1_le : (1 : ℝ) ≤ (Nat.clog 2 (m_pet * P) : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (Nat.clog 2 (m_pet * P))]
    have hnnA : 0 ≤ besselMellinL1Const k * Real.sqrt 234 * Real.sqrt ((m_pet * P : ℕ) : ℝ) *
        Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2) * Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2) := by
      have := besselMellinL1Const_pos k; positivity
    have hnnB : 0 ≤ 2 * Real.sqrt 2 * besselRegion2Const k * Real.sqrt ((m_pet * P : ℕ) : ℝ) *
        Real.sqrt (∑ q ∈ Qset, ‖W q‖ ^ 2) * Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2) := by
      have := besselRegion2Const_pos k; positivity
    calc _ ≤ (d₀ : ℝ) * _ + 1 * _ := by rw [one_mul]; exact htri.trans (add_le_add hReg1 hReg2)
      _ ≤ ((Nat.clog 2 (m_pet * P) : ℝ) + 1) * _ + ((Nat.clog 2 (m_pet * P) : ℝ) + 1) * _ :=
            add_le_add (mul_le_mul_of_nonneg_right hd₀_le hnnA) (mul_le_mul_of_nonneg_right h1_le hnnB)
      _ = _ := by ring
  have hlim_bd := le_of_tendsto hT_tendsto.norm (Filter.Eventually.of_forall hT_bound)
  rw [hpet, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, norm_zpow, Complex.norm_I, one_zpow, mul_one]
  calc 2 * π * _ ≤ 2 * π * _ := mul_le_mul_of_nonneg_left hlim_bd (by positivity)
    _ = _ := by unfold gamma1OffDiagConst; ring

/-! ## 3. Unconditional Dyadic Prime, Prime-Square & Asymptotic Decay Theorems -/

/-- **Unconditional General `(m_pet, m_chi)` Dyadic Off-Diagonal Decay (ALL `k ≥ 3`):** -/
theorem gamma1_dyadic_prime_offdiag_bound {k m_pet Q P : ℕ} (hk : 3 ≤ k) (hm_pet : 1 ≤ m_pet)
    (hQ : 1 ≤ Q) (hP : 1 ≤ P) {S : Finset ℕ} (hS : S ⊆ Finset.Ico P (2 * P))
    (hS_ne : ∀ p ∈ S, m_pet ≠ p) {Qset : Finset ℕ} (hQsub : Qset ⊆ Finset.Ico Q (2 * Q))
    {C_W C_α : ℝ} (hCW : 0 ≤ C_W) (hCα : 0 ≤ C_α) (m_chi : ℕ) (W α : ℕ → ℂ)
    (hW_bd : ∀ q ∈ Qset, ‖W q‖ ≤ C_W / (Q : ℝ) ^ 2)
    (hα_bd : ∀ p ∈ S, ‖α p‖ ≤ C_α / Real.sqrt (P : ℝ))
    (B : Gamma1CuspBasis k Qset) :
    ‖gamma1FamilySum B W m_chi (fun q _ χ i =>
        conj (normHeckeCoeffGamma1 (B.b q χ i).1 m_pet) *
          ∑ p ∈ S, α p * normHeckeCoeffGamma1 (B.b q χ i).1 p)‖ ≤
      gamma1OffDiagConst k * C_W * C_α * ((Nat.clog 2 (m_pet * P) : ℝ) + 1) *
        Real.sqrt ((m_pet * P : ℕ) : ℝ) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hQset : ∀ q ∈ Qset, 1 ≤ q := fun q hq => by have := (Finset.mem_Ico.mp (hQsub hq)).1; omega
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hcardS : (S.card : ℝ) ≤ (P : ℝ) := by
    have hc : S.card ≤ (Finset.Ico P (2 * P)).card := Finset.card_le_card hS
    rw [Nat.card_Ico, show 2 * P - P = P by omega] at hc; exact_mod_cast hc
  have hW_l2 := sqrt_sum_weight_le hQ hQsub hCW W hW_bd
  have hα_l2 : Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2) ≤ C_α := by
    have hsum : ∑ p ∈ S, ‖α p‖ ^ 2 ≤ C_α ^ 2 := by
      calc ∑ p ∈ S, ‖α p‖ ^ 2 ≤ ∑ _p ∈ S, (C_α / Real.sqrt (P : ℝ)) ^ 2 :=
            Finset.sum_le_sum fun p hp => pow_le_pow_left₀ (norm_nonneg _) (hα_bd p hp) 2
        _ = (S.card : ℝ) * (C_α ^ 2 / (P : ℝ)) := by
            simp only [Finset.sum_const, nsmul_eq_mul, div_pow, Real.sq_sqrt hP_pos.le]
        _ ≤ (P : ℝ) * (C_α ^ 2 / (P : ℝ)) := mul_le_mul_of_nonneg_right hcardS (by positivity)
        _ = C_α ^ 2 := mul_div_cancel₀ _ hP_pos.ne'
    exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq hCα)
  have hmain := gamma1_family_offdiag_als_bound hk hm_pet hP hS hS_ne hQset m_chi W α B
  have hnn : 0 ≤ gamma1OffDiagConst k * ((Nat.clog 2 (m_pet * P) : ℝ) + 1) * Real.sqrt ((m_pet * P : ℕ) : ℝ) := by
    have := gamma1OffDiagConst_pos k; positivity
  calc _ ≤ gamma1OffDiagConst k * ((Nat.clog 2 (m_pet * P) : ℝ) + 1) * Real.sqrt ((m_pet * P : ℕ) : ℝ) *
        (C_W * (Q : ℝ) ^ (-(3 / 2 : ℝ))) * C_α :=
        hmain.trans (mul_le_mul (mul_le_mul_of_nonneg_left hW_l2 hnn) hα_l2
          (Real.sqrt_nonneg _) (mul_nonneg hnn (by positivity)))
    _ = _ := by ring

/-- Specialization of `gamma1_dyadic_prime_offdiag_bound` at `m_pet = 1` (1-level prime sum). -/
theorem gamma1_dyadic_prime_offdiag_bound_one {k Q P : ℕ} (hk : 3 ≤ k) (hQ : 1 ≤ Q) (hP : 1 ≤ P)
    {S : Finset ℕ} (hS : S ⊆ Finset.Ico P (2 * P)) (hS2 : ∀ p ∈ S, 2 ≤ p)
    {Qset : Finset ℕ} (hQsub : Qset ⊆ Finset.Ico Q (2 * Q))
    {C_W C_α : ℝ} (hCW : 0 ≤ C_W) (hCα : 0 ≤ C_α) (m_chi : ℕ) (W α : ℕ → ℂ)
    (hW_bd : ∀ q ∈ Qset, ‖W q‖ ≤ C_W / (Q : ℝ) ^ 2)
    (hα_bd : ∀ p ∈ S, ‖α p‖ ≤ C_α / Real.sqrt (P : ℝ))
    (B : Gamma1CuspBasis k Qset) :
    ‖gamma1FamilySum B W m_chi (fun q _ χ i => ∑ p ∈ S, α p * normHeckeCoeffGamma1 (B.b q χ i).1 p)‖ ≤
      gamma1OffDiagConst k * C_W * C_α * ((Nat.clog 2 P : ℝ) + 1) *
        Real.sqrt (P : ℝ) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have h := gamma1_dyadic_prime_offdiag_bound hk (m_pet := 1) le_rfl hQ hP hS
    (fun p hp => by have := hS2 p hp; omega) hQsub hCW hCα m_chi W α hW_bd hα_bd B
  have hcongr : gamma1FamilySum B W m_chi (fun q _ χ i =>
        conj (normHeckeCoeffGamma1 (B.b q χ i).1 1) * ∑ p ∈ S, α p * normHeckeCoeffGamma1 (B.b q χ i).1 p) =
      gamma1FamilySum B W m_chi (fun q _ χ i => ∑ p ∈ S, α p * normHeckeCoeffGamma1 (B.b q χ i).1 p) :=
    gamma1FamilySum_congr B W m_chi fun q hq _ χ hχ i => by
      simp [normHeckeCoeffGamma1, B.h1 q hq χ hχ i]
  simpa only [hcongr, one_mul] using h

/-- **Unconditional Prime-Square `p²` Off-Diagonal Decay (`Q^{σ/4 - 3/2}` for `p ~ Q^{σ/2}`, ALL `k ≥ 3`):** -/
theorem gamma1_dyadic_prime_sq_offdiag_bound {k Q P : ℕ} (hk : 3 ≤ k) (hQ : 1 ≤ Q) (hP : 2 ≤ P)
    {S : Finset ℕ} (hS : S ⊆ Finset.Ico P (2 * P))
    {Qset : Finset ℕ} (hQsub : Qset ⊆ Finset.Ico Q (2 * Q))
    {C_W C_α : ℝ} (hCW : 0 ≤ C_W) (hCα : 0 ≤ C_α) (m : ℕ) (W α : ℕ → ℂ)
    (hW_bd : ∀ q ∈ Qset, ‖W q‖ ≤ C_W / (Q : ℝ) ^ 2)
    (hα_bd : ∀ p ∈ S, ‖α p‖ ≤ C_α / (P : ℝ))
    (B : Gamma1CuspBasis k Qset) :
    ‖gamma1FamilySum B W m (fun q _ χ i => ∑ p ∈ S, α p * normHeckeCoeffGamma1 (B.b q χ i).1 (p ^ 2))‖ ≤
      4 * gamma1OffDiagConst k * C_W * C_α * ((Nat.clog 2 (2 * P ^ 2) : ℝ) + 1) *
        Real.sqrt (P : ℝ) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hQset : ∀ q ∈ Qset, 1 ≤ q := fun q hq => by have := (Finset.mem_Ico.mp (hQsub hq)).1; omega
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  let S1 : Finset ℕ := (S.filter (fun p => p ^ 2 < 2 * P ^ 2)).image (· ^ 2)
  let S2 : Finset ℕ := (S.filter (fun p => ¬ p ^ 2 < 2 * P ^ 2)).image (· ^ 2)
  let β : ℕ → ℂ := fun n => α (Nat.sqrt n)
  have hinj : ∀ T ⊆ S, Set.InjOn (fun p : ℕ => p ^ 2) ↑T := fun _ _ _ _ _ _ h => by
    have := congrArg Nat.sqrt h; simpa [Nat.sqrt_eq] using this
  have hsplit_all :
      gamma1FamilySum B W m (fun q _ χ i => ∑ p ∈ S, α p * normHeckeCoeffGamma1 (B.b q χ i).1 (p ^ 2)) =
        gamma1FamilySum B W m (fun q _ χ i => conj (normHeckeCoeffGamma1 (B.b q χ i).1 1) *
          ∑ n ∈ S1, β n * normHeckeCoeffGamma1 (B.b q χ i).1 n) +
        gamma1FamilySum B W m (fun q _ χ i => conj (normHeckeCoeffGamma1 (B.b q χ i).1 1) *
          ∑ n ∈ S2, β n * normHeckeCoeffGamma1 (B.b q χ i).1 n) := by
    rw [← gamma1FamilySum_add]
    refine gamma1FamilySum_congr B W m fun q hq _ χ hχ i => ?_
    have h1c : normHeckeCoeffGamma1 (B.b q χ i).1 1 = 1 := by simp [normHeckeCoeffGamma1, B.h1 q hq χ hχ i]
    simp only [h1c, map_one, one_mul]
    rw [← Finset.sum_filter_add_sum_filter_not S (fun p => p ^ 2 < 2 * P ^ 2)]
    congr 1 <;>
    · symm; rw [Finset.sum_image (hinj _ (Finset.filter_subset _ _))]
      exact Finset.sum_congr rfl fun _ _ => by simp [β]
  have hS1_sub : S1 ⊆ Finset.Ico (P ^ 2) (2 * P ^ 2) := fun n hn => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn; have ⟨hpS, hlt⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_Ico.mpr ⟨Nat.pow_le_pow_left (Finset.mem_Ico.mp (hS hpS)).1 2, hlt⟩
  have hS2_sub : S2 ⊆ Finset.Ico (2 * P ^ 2) (2 * (2 * P ^ 2)) := fun n hn => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn; have ⟨hpS, hge⟩ := Finset.mem_filter.mp hp
    have := (Finset.mem_Ico.mp (hS hpS)).2; exact Finset.mem_Ico.mpr ⟨not_lt.mp hge, by nlinarith⟩
  have hW_l2 := sqrt_sum_weight_le hQ hQsub hCW W hW_bd
  have hβ_l2 : ∀ T : Finset ℕ, (∀ n ∈ T, ∃ p ∈ S, n = p ^ 2) → T.card ≤ P →
      Real.sqrt (∑ n ∈ T, ‖β n‖ ^ 2) ≤ C_α / Real.sqrt (P : ℝ) := fun T hT hcard => by
    have hsum : ∑ n ∈ T, ‖β n‖ ^ 2 ≤ (C_α / Real.sqrt (P : ℝ)) ^ 2 := by
      calc ∑ n ∈ T, ‖β n‖ ^ 2 ≤ ∑ _n ∈ T, (C_α / (P : ℝ)) ^ 2 := Finset.sum_le_sum fun n hn => by
              obtain ⟨p, hp, rfl⟩ := hT n hn; simpa [β] using pow_le_pow_left₀ (norm_nonneg _) (hα_bd p hp) 2
        _ = (T.card : ℝ) * (C_α / (P : ℝ)) ^ 2 := by simp
        _ ≤ (P : ℝ) * (C_α / (P : ℝ)) ^ 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
        _ = (C_α / Real.sqrt (P : ℝ)) ^ 2 := by rw [div_pow, div_pow, Real.sq_sqrt hP_pos.le]; field_simp [hP_pos.ne']
    exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by positivity))
  have hcardS : S.card ≤ P := by
    have := Finset.card_le_card hS; rw [Nat.card_Ico, show 2 * P - P = P by omega] at this; exact this
  have hβ1 := hβ_l2 S1 (fun n hn => by obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn; exact ⟨p, (Finset.mem_filter.mp hp).1, rfl⟩)
    (Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans hcardS))
  have hβ2 := hβ_l2 S2 (fun n hn => by obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn; exact ⟨p, (Finset.mem_filter.mp hp).1, rfl⟩)
    (Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans hcardS))
  have hb1 := gamma1_family_offdiag_als_bound hk (m_pet := 1) le_rfl (by nlinarith : 1 ≤ P ^ 2) hS1_sub
    (fun n hn => by have := (Finset.mem_Ico.mp (hS1_sub hn)).1; nlinarith) hQset m W β B
  have hb2 := gamma1_family_offdiag_als_bound hk (m_pet := 1) le_rfl (by nlinarith : 1 ≤ 2 * P ^ 2) hS2_sub
    (fun n hn => by have := (Finset.mem_Ico.mp (hS2_sub hn)).1; nlinarith) hQset m W β B
  simp only [one_mul] at hb1 hb2
  have hclog_le : (Nat.clog 2 (P ^ 2) : ℝ) + 1 ≤ (Nat.clog 2 (2 * P ^ 2) : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega : P ^ 2 ≤ 2 * P ^ 2)) 1
  have hsq1 : Real.sqrt ((P ^ 2 : ℕ) : ℝ) * (C_α / Real.sqrt (P : ℝ)) = C_α * Real.sqrt (P : ℝ) := by
    rw [Nat.cast_pow, Real.sqrt_sq hP_pos.le]
    have hsp : Real.sqrt (P : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hP_pos).ne'
    rw [mul_div_assoc', div_eq_iff hsp, mul_assoc, Real.mul_self_sqrt hP_pos.le, mul_comm]
  have hsq2 : Real.sqrt ((2 * P ^ 2 : ℕ) : ℝ) * (C_α / Real.sqrt (P : ℝ)) ≤ 2 * (C_α * Real.sqrt (P : ℝ)) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num), mul_assoc, hsq1]
    have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    nlinarith [mul_nonneg hCα (Real.sqrt_nonneg (P : ℝ))]
  rw [hsplit_all]
  have hnn0 := (gamma1OffDiagConst_pos k).le
  have h1' : ‖gamma1FamilySum B W m (fun q _ χ i => conj (normHeckeCoeffGamma1 (B.b q χ i).1 1) *
        ∑ n ∈ S1, β n * normHeckeCoeffGamma1 (B.b q χ i).1 n)‖ ≤
      gamma1OffDiagConst k * C_W * C_α * ((Nat.clog 2 (2 * P ^ 2) : ℝ) + 1) *
      Real.sqrt (P : ℝ) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) := by
    calc _ ≤ gamma1OffDiagConst k * ((Nat.clog 2 (2 * P ^ 2) : ℝ) + 1) * Real.sqrt ((P ^ 2 : ℕ) : ℝ) *
          (C_W * (Q : ℝ) ^ (-(3 / 2 : ℝ))) * (C_α / Real.sqrt (P : ℝ)) := hb1.trans (by gcongr)
      _ = gamma1OffDiagConst k * C_W * ((Nat.clog 2 (2 * P ^ 2) : ℝ) + 1) *
          (Real.sqrt ((P ^ 2 : ℕ) : ℝ) * (C_α / Real.sqrt (P : ℝ))) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) := by ring
      _ = _ := by rw [hsq1]; ring
  have h2' : ‖gamma1FamilySum B W m (fun q _ χ i => conj (normHeckeCoeffGamma1 (B.b q χ i).1 1) *
        ∑ n ∈ S2, β n * normHeckeCoeffGamma1 (B.b q χ i).1 n)‖ ≤
      2 * (gamma1OffDiagConst k * C_W * C_α * ((Nat.clog 2 (2 * P ^ 2) : ℝ) + 1) *
      Real.sqrt (P : ℝ) * (Q : ℝ) ^ (-(3 / 2 : ℝ))) := by
    calc _ ≤ gamma1OffDiagConst k * ((Nat.clog 2 (2 * P ^ 2) : ℝ) + 1) * Real.sqrt ((2 * P ^ 2 : ℕ) : ℝ) *
          (C_W * (Q : ℝ) ^ (-(3 / 2 : ℝ))) * (C_α / Real.sqrt (P : ℝ)) := hb2.trans (by gcongr)
      _ = gamma1OffDiagConst k * C_W * ((Nat.clog 2 (2 * P ^ 2) : ℝ) + 1) *
          (Real.sqrt ((2 * P ^ 2 : ℕ) : ℝ) * (C_α / Real.sqrt (P : ℝ))) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) := by ring
      _ ≤ gamma1OffDiagConst k * C_W * ((Nat.clog 2 (2 * P ^ 2) : ℝ) + 1) *
          (2 * (C_α * Real.sqrt (P : ℝ))) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) := by gcongr
      _ = _ := by ring
  have hnn_rhs : 0 ≤ gamma1OffDiagConst k * C_W * C_α * ((Nat.clog 2 (2 * P ^ 2) : ℝ) + 1) *
      Real.sqrt (P : ℝ) * (Q : ℝ) ^ (-(3 / 2 : ℝ)) := by positivity
  exact (norm_add_le _ _).trans (by linarith)

/-- **Pure-Mathlib Polylog-Times-Negative-Power Decay (`∀ α < 0, r : ℕ`):** -/
theorem tendsto_log_pow_mul_rpow_neg_zero {α : ℝ} (hα : α < 0) (r : ℕ) :
    Tendsto (fun Q : ℕ => (Real.log (Q : ℝ) + 1) ^ r * (Q : ℝ) ^ α) atTop (nhds 0) := by
  have hpos : 0 < -α := by linarith
  have hlo : (fun x : ℝ => (Real.log x) ^ r) =o[atTop] (fun x : ℝ => x ^ (-α)) := by
    simpa only [Real.rpow_natCast] using isLittleO_log_rpow_rpow_atTop (r : ℝ) hpos
  have h1 : Tendsto (fun x : ℝ => (Real.log x) ^ r * x ^ α) atTop (nhds 0) :=
    hlo.tendsto_div_nhds_zero.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [div_eq_mul_inv, ← Real.rpow_neg hx.le, neg_neg])
  have h2 : Tendsto (fun x : ℝ => (2 * Real.log x) ^ r * x ^ α) atTop (nhds 0) :=
    (by simpa using h1.const_mul ((2 : ℝ) ^ r) :
      Tendsto (fun x : ℝ => (2 : ℝ) ^ r * ((Real.log x) ^ r * x ^ α)) atTop (nhds 0)).congr
      fun x => by rw [mul_pow]; ring
  have h3 : Tendsto (fun x : ℝ => (Real.log x + 1) ^ r * x ^ α) atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ h2
    · filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
      have hlog1 : 1 ≤ Real.log x := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
      have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx; positivity
    · filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
      have hlog1 : 1 ≤ Real.log x := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
      have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) r) (Real.rpow_nonneg hx0.le _)
  exact h3.comp tendsto_natCast_atTop_atTop

/-- **Pure-Mathlib Asymptotic Decay to `0` for EVERY `σ < 3` and EVERY Polylog Power `r : ℕ`:** -/
theorem gamma1_sigma_three_tendsto_zero {σ : ℝ} (hσ : σ < 3) (r : ℕ) :
    Tendsto (fun Q : ℕ => (Real.log (Q : ℝ) + 1) ^ r * (Q : ℝ) ^ ((σ - 3) / 2)) atTop (nhds 0) :=
  tendsto_log_pow_mul_rpow_neg_zero (by linarith) r

/-- No primitive Dirichlet character exists modulo `2` (`φ(2) = 1`, so the only character has conductor `1 ≠ 2`). -/
lemma primParityChars_two_eq_empty (k : ℕ) : primParityChars 2 k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro χ hχ
  have hprim : χ.conductor = 2 := (DirichletCharacter.isPrimitive_def χ).mp (Finset.mem_filter.mp hχ).2.1
  have hcard : Fintype.card (DirichletCharacter ℂ 2) = 1 := by
    rw [card_dirichletCharacter_eq_totient 2]; decide
  obtain ⟨ψ, hψ⟩ := Fintype.card_eq_one_iff.mp hcard
  have hχ1 : χ = 1 := (hψ χ).trans (hψ 1).symm
  rw [hχ1, DirichletCharacter.conductor_one] at hprim; omega

/-! ## 4. Concrete Non-Vacuity Witnesses -/

/-- **Witness 1 (Concrete Positive Off-Diagonal Constant at `k = 4` & Decay at `σ = 11 / 4`):** -/
example :
    0 < gamma1OffDiagConst 4 ∧
      Tendsto (fun Q : ℕ => (Real.log (Q : ℝ) + 1) ^ 2 * (Q : ℝ) ^ (((11 / 4 : ℝ) - 3) / 2)) atTop (nhds 0) :=
  ⟨gamma1OffDiagConst_pos 4, gamma1_sigma_three_tendsto_zero (by norm_num) 2⟩

/-- **Witness 2 (Genuinely Non-Vacuous `Qset = {5}` Instantiation with `(primParityChars 5 3).Nonempty`):** -/
example (B5 : Gamma1CuspBasis 3 {5}) :
    (primParityChars 5 3).Nonempty ∧
    ‖gamma1FamilySum B5 (fun _ => (1 : ℂ)) 1 (fun q _ χ i =>
        conj (normHeckeCoeffGamma1 (B5.b q χ i).1 1) *
          ∑ p ∈ ({2, 3} : Finset ℕ), (1 : ℂ) * normHeckeCoeffGamma1 (B5.b q χ i).1 p)‖ ≤
      gamma1OffDiagConst 3 * ((Nat.clog 2 (1 * 2) : ℝ) + 1) * Real.sqrt ((1 * 2 : ℕ) : ℝ) *
        Real.sqrt (∑ _q ∈ ({5} : Finset ℕ), ‖(1 : ℂ)‖ ^ 2) *
        Real.sqrt (∑ _p ∈ ({2, 3} : Finset ℕ), ‖(1 : ℂ)‖ ^ 2) := by
  let re5 : ZMod 5 → ℤ := fun x => if x = 1 then 1 else if x = 4 then -1 else 0
  let im5 : ZMod 5 → ℤ := fun x => if x = 2 then 1 else if x = 3 then -1 else 0
  let χ5 : DirichletCharacter ℂ 5 :=
    { toFun := fun x => (re5 x : ℂ) + (im5 x : ℂ) * Complex.I
      map_one' := by
        have h1 : re5 1 = 1 ∧ im5 1 = 0 := by decide
        simp [h1.1, h1.2]
      map_mul' := fun a b => by
        have hr : re5 (a * b) = re5 a * re5 b - im5 a * im5 b := by revert a b; decide
        have hi : im5 (a * b) = re5 a * im5 b + im5 a * re5 b := by revert a b; decide
        rw [hr, hi]; push_cast; ring_nf; simp [Complex.I_sq]; ring
      map_nonunit' := fun a ha => by
        have ha0 : a = 0 := by
          by_contra hne
          have hu : IsUnit a := by
            have : ∀ x : ZMod 5, x ≠ 0 → ∃ y : ZMod 5, x * y = 1 := by decide
            obtain ⟨y, hy⟩ := this a hne
            exact isUnit_iff_exists_inv.mpr ⟨y, hy⟩
          exact ha hu
        subst ha0
        have h0 : re5 0 = 0 ∧ im5 0 = 0 := by decide
        simp [h0.1, h0.2] }
  have hχ5_neg1 : χ5 (-1 : ZMod 5) = -1 := by
    have h4 : re5 (-1) = -1 ∧ im5 (-1) = 0 := by decide
    change (re5 (-1) : ℂ) + (im5 (-1) : ℂ) * Complex.I = -1
    simp [h4.1, h4.2]
  have hχ5_prim : χ5.IsPrimitive := by
    rcases (by decide : Nat.Prime 5).eq_one_or_self_of_dvd _ χ5.conductor_dvd_level with h1 | h5
    · exfalso
      have heq1 : χ5 = 1 := DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1
      have hval := congrArg (fun ψ : DirichletCharacter ℂ 5 => ψ (-1 : ZMod 5)) heq1
      rw [hχ5_neg1, MulChar.one_apply isUnit_one.neg] at hval; norm_num at hval
    · exact h5
  have hχ5_mem : χ5 ∈ primParityChars 5 3 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ5_prim, by rw [hχ5_neg1]; norm_num⟩
  exact ⟨⟨χ5, hχ5_mem⟩,
    gamma1_family_offdiag_als_bound (k := 3) (m_pet := 1) (P := 2) (by omega) le_rfl (by omega)
      (S := {2, 3}) (by decide) (by decide) (by decide) 1 (fun _ => 1) (fun _ => 1) B5⟩

end Foundations.LibGL2Gamma1
