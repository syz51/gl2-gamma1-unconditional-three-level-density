/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-GL2` :
Pure-Mathlib unconditional Holomorphic Deshouillers–Iwaniec Theorem 2 (`k ≥ 2`, including `k = 2`
and `k`-aspect sharpening for `k ≥ 9`) on `CuspForm (Gamma0 q) k`, `nebentypusSubmodule q k χ`,
and `CuspForm (Gamma1 q) k`; exact Petersson harmonic quadratic form identity (`k ≥ 3`); and
4th-moment `L(s, f)^2` divisor-convolution large sieve corollary.
-/
import Foundations.LibGL2.DualLargeSieve
import Foundations.LibGL2.Steinberg

set_option autoImplicit false

namespace Foundations.LibGL2

open MeasureTheory Complex UpperHalfPlane ModularForm ModularGroup CongruenceSubgroup
open Matrix.SpecialLinearGroup Filter Set FormalMath.ModularForms
open scoped MatrixGroups Modular ModularForm Topology ENNReal NNReal Real ComplexConjugate
open scoped BigOperators Pointwise InnerProductSpace

/-! ## 1. Harmonic Weights `ω_f` and `Γ₁(q)` Normalized Coefficients -/

/-- Exact real harmonic Petersson weight for a nonzero cusp form `f ∈ S_k(Γ₀(q))`:
`ω_f := (k - 2)! / ((4π)^(k - 1) · Re ⟨f, f⟩_{Γ₀(q)})`. -/
noncomputable def harmonicWeightGamma0 (q : ℕ) [NeZero q] (k : ℕ)
    (f : CuspForm (Gamma0 q) (k : ℤ)) : ℝ :=
  ((k - 2).factorial : ℝ) /
    ((4 * π) ^ (k - 1) * (peterssonInner (Gamma0 q) (k : ℤ) f f).re)

lemma peterssonInner_self_re_pos_of_ne_zero {q : ℕ} [NeZero q] {k : ℤ}
    {f : CuspForm (Gamma0 q) k} (hf : f ≠ 0) :
    0 < (peterssonInner (Gamma0 q) k f f).re := by
  rw [peterssonInner_gamma0_eq_index_mul]
  have hidx : (0 : ℝ) < ((Gamma0 q).index : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
  have hnorm : 0 < (peterssonInnerNorm (Gamma0 q) k f f).re :=
    lt_of_le_of_ne (peterssonInnerNorm_self_re_nonneg f)
      (Ne.symm fun h0 => hf (peterssonInnerNorm_self_re_eq_zero f h0))
  have hre : (((Gamma0 q).index : ℂ) * peterssonInnerNorm (Gamma0 q) k f f).re =
      ((Gamma0 q).index : ℝ) * (peterssonInnerNorm (Gamma0 q) k f f).re := by simp
  rw [hre]; exact mul_pos hidx hnorm

lemma harmonicWeightGamma0_pos {q : ℕ} [NeZero q] (k : ℕ)
    {f : CuspForm (Gamma0 q) (k : ℤ)} (hf : f ≠ 0) :
    0 < harmonicWeightGamma0 q k f := by
  unfold harmonicWeightGamma0
  have hfac : (0 : ℝ) < ((k - 2).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h4pi : (0 : ℝ) < (4 * π) ^ (k - 1) := by positivity
  exact div_pos hfac (mul_pos h4pi (peterssonInner_self_re_pos_of_ne_zero hf))

lemma peterssonInner_self_eq_ofReal_re {q : ℕ} [NeZero q] {k : ℤ}
    (f : CuspForm (Gamma0 q) k) :
    peterssonInner (Gamma0 q) k f f = ((peterssonInner (Gamma0 q) k f f).re : ℂ) := by
  have hconj : conj (peterssonInner (Gamma0 q) k f f) = peterssonInner (Gamma0 q) k f f := by
    rw [peterssonInner_gamma0_eq_index_mul, map_mul, Complex.conj_natCast,
      peterssonInnerNorm_conj_symm]
  exact (Complex.conj_eq_iff_re.mp hconj).symm

/-- Normalized Fourier coefficient on `CuspForm (Gamma1 q) k`: `λ_f(n) := a_n(f) / n^((k - 1) / 2)`. -/
noncomputable def normHeckeCoeffGamma1 {q : ℕ} {k : ℤ} (f : CuspForm (Gamma1 q) k) (n : ℕ) : ℂ :=
  if n = 0 then 0
  else RamanujanPeterssonNebentypus.coeff f n / (((n : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)

/-! ## 2. Holomorphic Deshouillers–Iwaniec Theorem 2 (`Γ₀(q)`, `S_k(Γ₀(q), χ)`, `Γ₁(q)`) -/

private theorem deshouillers_iwaniec_gamma0_of_dual {q : ℕ} [NeZero q] {k : ℕ} (hk : 2 ≤ k)
    {N : ℕ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hdual : ∀ F : CuspForm (Gamma0 q) (k : ℤ),
      ∑ n ∈ Finset.Icc 1 N, (((k - 2).factorial : ℝ) / (4 * π * (n : ℝ)) ^ (k - 1)) *
          ‖RamanujanPeterssonGeneral.coeff F n‖ ^ 2 ≤
        Δ * (peterssonInner (Gamma0 q) (k : ℤ) F F).re)
    {ι : Type*} [Fintype ι] (b : ι → CuspForm (Gamma0 q) (k : ℤ))
    (hne : ∀ i, b i ≠ 0)
    (horth : Pairwise fun i j => peterssonInner (Gamma0 q) (k : ℤ) (b i) (b j) = 0)
    (a : ℕ → ℂ) :
    ∑ i : ι, harmonicWeightGamma0 q k (b i) *
        ‖∑ n ∈ Finset.Icc 1 N, a n * normHeckeCoeff (b i) n‖ ^ 2 ≤
      Δ * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  let M : ι → {n : ℕ // n ∈ Finset.Icc 1 N} → ℂ := fun i n =>
    ((Real.sqrt (harmonicWeightGamma0 q k (b i)) : ℝ) : ℂ) * normHeckeCoeff (b i) n.1
  have hdual_M : ∀ c : ι → ℂ,
      ∑ n : {n : ℕ // n ∈ Finset.Icc 1 N}, ‖∑ i : ι, c i * M i n‖ ^ 2 ≤ Δ * ∑ i : ι, ‖c i‖ ^ 2 := by
    intro c
    let F : CuspForm (Gamma0 q) (k : ℤ) :=
      ∑ i : ι, (c i / ((Real.sqrt (peterssonInner (Gamma0 q) (k : ℤ) (b i) (b i)).re : ℝ) : ℂ)) • b i
    have hF_pet : (peterssonInner (Gamma0 q) (k : ℤ) F F).re = ∑ i : ι, ‖c i‖ ^ 2 := by
      have hidx_ne : ((Gamma0 q).index : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Subgroup.FiniteIndex.index_ne_zero
      have horth_inner : Pairwise fun i j => ⟪b i, b j⟫_ℂ = 0 := fun i j hij => by
        have h : peterssonInner (Gamma0 q) (k : ℤ) (b i) (b j) = 0 := horth hij
        rw [peterssonInner_gamma0_eq_index_mul] at h
        exact (mul_eq_zero.mp h).resolve_left hidx_ne
      have hC : peterssonInner (Gamma0 q) (k : ℤ) F F = ((∑ i : ι, ‖c i‖ ^ 2 : ℝ) : ℂ) := by
        rw [peterssonInner_gamma0_eq_index_mul]
        change ((Gamma0 q).index : ℂ) * ⟪F, F⟫_ℂ = _
        simp only [F, sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i (fun j _ hne_j => by rw [horth_inner hne_j]; simp)
          (fun h => absurd (Finset.mem_univ i) h)]
        have hbi_pos := peterssonInner_self_re_pos_of_ne_zero (hne i)
        have hsq_ne : ((Real.sqrt (peterssonInner (Gamma0 q) (k : ℤ) (b i) (b i)).re : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hbi_pos).ne'
        have hinner_eq : ((Gamma0 q).index : ℂ) * ⟪b i, b i⟫_ℂ =
            ((peterssonInner (Gamma0 q) (k : ℤ) (b i) (b i)).re : ℂ) := by
          rw [← peterssonInner_self_eq_ofReal_re (b i), peterssonInner_gamma0_eq_index_mul]; rfl
        have hsq_mul : ((Real.sqrt (peterssonInner (Gamma0 q) (k : ℤ) (b i) (b i)).re : ℝ) : ℂ) *
            ((Real.sqrt (peterssonInner (Gamma0 q) (k : ℤ) (b i) (b i)).re : ℝ) : ℂ) =
            ((peterssonInner (Gamma0 q) (k : ℤ) (b i) (b i)).re : ℂ) := by
          exact_mod_cast Real.mul_self_sqrt hbi_pos.le
        have hre_ne : ((peterssonInner (Gamma0 q) (k : ℤ) (b i) (b i)).re : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr hbi_pos.ne'
        rw [map_div₀, Complex.conj_ofReal]
        calc ((Gamma0 q).index : ℂ) *
              ((c i / ((Real.sqrt (peterssonInner (Gamma0 q) (k : ℤ) (b i) (b i)).re : ℝ) : ℂ)) *
                ((conj (c i) / ((Real.sqrt (peterssonInner (Gamma0 q) (k : ℤ) (b i) (b i)).re : ℝ) : ℂ)) * ⟪b i, b i⟫_ℂ))
            = (conj (c i) * c i) *
                ((((Gamma0 q).index : ℂ) * ⟪b i, b i⟫_ℂ) /
                  (((Real.sqrt (peterssonInner (Gamma0 q) (k : ℤ) (b i) (b i)).re : ℝ) : ℂ) *
                    ((Real.sqrt (peterssonInner (Gamma0 q) (k : ℤ) (b i) (b i)).re : ℝ) : ℂ))) := by ring
          _ = (conj (c i) * c i) * 1 := by rw [hinner_eq, hsq_mul, div_self hre_ne]
          _ = ((‖c i‖ ^ 2 : ℝ) : ℂ) := by rw [mul_one, Complex.conj_mul', Complex.ofReal_pow]
      have hre := congrArg Complex.re hC
      rwa [Complex.ofReal_re] at hre
    have hcoeff_F : ∀ n : {n : ℕ // n ∈ Finset.Icc 1 N},
        ‖∑ i : ι, c i * M i n‖ ^ 2 =
          (((k - 2).factorial : ℝ) / (4 * π * (n.1 : ℝ)) ^ (k - 1)) *
            ‖RamanujanPeterssonGeneral.coeff F n.1‖ ^ 2 := by
      intro n
      have hn_pos : (0 : ℝ) < (n.1 : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp n.2).1; omega)
      have hn_ne : n.1 ≠ 0 := by have := (Finset.mem_Icc.mp n.2).1; omega
      have hcoeff_sum : RamanujanPeterssonGeneral.coeff F n.1 =
          ∑ i : ι, (c i / ((Real.sqrt (peterssonInner (Gamma0 q) (k : ℤ) (b i) (b i)).re : ℝ) : ℂ)) *
            RamanujanPeterssonGeneral.coeff (b i) n.1 := by
        change coeffGamma0LinearMap q (k : ℤ) n.1 F = _
        simp only [F, map_sum, map_smul, smul_eq_mul]; rfl
      have hscale : ∑ i : ι, c i * M i n =
          ((Real.sqrt (((k - 2).factorial : ℝ) / (4 * π * (n.1 : ℝ)) ^ (k - 1)) : ℝ) : ℂ) *
            RamanujanPeterssonGeneral.coeff F n.1 := by
        rw [hcoeff_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hbi_pos := peterssonInner_self_re_pos_of_ne_zero (hne i)
        simp only [M, normHeckeCoeff, hn_ne, ↓reduceIte, harmonicWeightGamma0]
        have hsqrt_split :
            Real.sqrt (((k - 2).factorial : ℝ) / ((4 * π) ^ (k - 1) *
              (peterssonInner (Gamma0 q) (k : ℤ) (b i) (b i)).re)) /
            ((n.1 : ℝ) ^ (((k : ℝ) - 1) / 2)) =
            Real.sqrt (((k - 2).factorial : ℝ) / (4 * π * (n.1 : ℝ)) ^ (k - 1)) /
              Real.sqrt (peterssonInner (Gamma0 q) (k : ℤ) (b i) (b i)).re := by
          have hn_sqrt : (n.1 : ℝ) ^ (((k : ℝ) - 1) / 2) = Real.sqrt ((n.1 : ℝ) ^ (k - 1)) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
            congr 1; rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring
          rw [hn_sqrt, ← Real.sqrt_div (by positivity), ← Real.sqrt_div (by positivity)]
          congr 1; rw [div_div, div_div]; congr 1; rw [mul_pow]; ring
        have hC_split :
            ((Real.sqrt (((k - 2).factorial : ℝ) / ((4 * π) ^ (k - 1) *
              (peterssonInner (Gamma0 q) (k : ℤ) (b i) (b i)).re)) : ℝ) : ℂ) /
            (((n.1 : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) =
            ((Real.sqrt (((k - 2).factorial : ℝ) / (4 * π * (n.1 : ℝ)) ^ (k - 1)) : ℝ) : ℂ) /
              ((Real.sqrt (peterssonInner (Gamma0 q) (k : ℤ) (b i) (b i)).re : ℝ) : ℂ) := by
          exact_mod_cast hsqrt_split
        calc c i * (((Real.sqrt (((k - 2).factorial : ℝ) / ((4 * π) ^ (k - 1) *
                (peterssonInner (Gamma0 q) (k : ℤ) (b i) (b i)).re)) : ℝ) : ℂ) *
                (RamanujanPeterssonGeneral.coeff (b i) n.1 / (((n.1 : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)))
            = c i * (((Real.sqrt (((k - 2).factorial : ℝ) / ((4 * π) ^ (k - 1) *
                (peterssonInner (Gamma0 q) (k : ℤ) (b i) (b i)).re)) : ℝ) : ℂ) /
                (((n.1 : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)) *
                RamanujanPeterssonGeneral.coeff (b i) n.1 := by ring
          _ = c i * (((Real.sqrt (((k - 2).factorial : ℝ) / (4 * π * (n.1 : ℝ)) ^ (k - 1)) : ℝ) : ℂ) /
                ((Real.sqrt (peterssonInner (Gamma0 q) (k : ℤ) (b i) (b i)).re : ℝ) : ℂ)) *
                RamanujanPeterssonGeneral.coeff (b i) n.1 := by rw [hC_split]
          _ = _ := by ring
      rw [hscale, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by positivity)]
    simp_rw [hcoeff_F]; rw [← hF_pet]
    rw [Finset.sum_coe_sort (Finset.Icc 1 N) (fun n => (((k - 2).factorial : ℝ) / (4 * π * (n : ℝ)) ^ (k - 1)) *
      ‖RamanujanPeterssonGeneral.coeff F n‖ ^ 2)]
    exact hdual F
  have hmain := matrix_l2_duality M hΔ hdual_M (fun n : {n : ℕ // n ∈ Finset.Icc 1 N} => a n.1)
  have hLHS_eq : ∑ i : ι, ‖∑ n : {n : ℕ // n ∈ Finset.Icc 1 N}, M i n * a n.1‖ ^ 2 =
      ∑ i : ι, harmonicWeightGamma0 q k (b i) *
        ‖∑ n ∈ Finset.Icc 1 N, a n * normHeckeCoeff (b i) n‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsum_i : ∑ n : {n : ℕ // n ∈ Finset.Icc 1 N}, M i n * a n.1 =
        ((Real.sqrt (harmonicWeightGamma0 q k (b i)) : ℝ) : ℂ) *
          ∑ n ∈ Finset.Icc 1 N, a n * normHeckeCoeff (b i) n := by
      rw [Finset.mul_sum, ← Finset.sum_coe_sort (Finset.Icc 1 N)]
      exact Finset.sum_congr rfl fun _ _ => by simp only [M]; ring
    rw [hsum_i, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (harmonicWeightGamma0_pos k (hne i)).le]
  have hRHS_eq : ∑ n : {n : ℕ // n ∈ Finset.Icc 1 N}, ‖a n.1‖ ^ 2 = ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
    Finset.sum_coe_sort (Finset.Icc 1 N) (fun n => ‖a n‖ ^ 2)
  rwa [hLHS_eq, hRHS_eq] at hmain

/-- **Flagship Theorem: Unconditional Holomorphic Deshouillers–Iwaniec Theorem 2 (`Γ₀(q)`, ALL `k ≥ 2`):**
`∑_i ω_{b_i} · ‖∑_{n=1}^N a_n λ_{b_i}(n)‖^2 ≤ Δ_DI(q, N) · ∑_{n=1}^N ‖a_n‖^2`
where `Δ_DI(q, N) = e · (1 + ⌊4π N / q⌋ + (4π N / q) · H_{⌊4π N / q⌋})`.
Proved completely unconditionally in pure Mathlib (zero `sorry`, zero custom axioms, zero Weil input). -/
theorem deshouillers_iwaniec_thm2_gamma0 {q : ℕ} [NeZero q] {k : ℕ} (hk : 2 ≤ k)
    {N : ℕ} (hN : 1 ≤ N)
    {ι : Type*} [Fintype ι] (b : ι → CuspForm (Gamma0 q) (k : ℤ))
    (hne : ∀ i, b i ≠ 0)
    (horth : Pairwise fun i j => peterssonInner (Gamma0 q) (k : ℤ) (b i) (b j) = 0)
    (a : ℕ → ℂ) :
    ∑ i : ι, harmonicWeightGamma0 q k (b i) *
        ‖∑ n ∈ Finset.Icc 1 N, a n * normHeckeCoeff (b i) n‖ ^ 2 ≤
      diConstant q N * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
  deshouillers_iwaniec_gamma0_of_dual hk (diConstant_pos hN).le
    (fun F => dual_holomorphic_large_sieve_gamma0 hk F hN) b hne horth a

/-- **Large-Weight `k`-Aspect Holomorphic Deshouillers–Iwaniec Theorem 2 (`Γ₀(q)`, `k ≥ 9`):**
Achieves the sharp `N / (q (k - 1))` saving in the weight aspect. -/
theorem deshouillers_iwaniec_thm2_gamma0_largeK {q : ℕ} [NeZero q] {k : ℕ} (hk : 9 ≤ k)
    {N : ℕ} (hN : 1 ≤ N)
    {ι : Type*} [Fintype ι] (b : ι → CuspForm (Gamma0 q) (k : ℤ))
    (hne : ∀ i, b i ≠ 0)
    (horth : Pairwise fun i j => peterssonInner (Gamma0 q) (k : ℤ) (b i) (b j) = 0)
    (a : ℕ → ℂ) :
    ∑ i : ι, harmonicWeightGamma0 q k (b i) *
        ‖∑ n ∈ Finset.Icc 1 N, a n * normHeckeCoeff (b i) n‖ ^ 2 ≤
      diConstantLargeK q k N * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
  deshouillers_iwaniec_gamma0_of_dual (by omega) (diConstantLargeK_pos (by omega) hN).le
    (fun F => dual_holomorphic_large_sieve_gamma0_largeK hk F hN) b hne horth a

/-- **Unconditional Holomorphic Deshouillers–Iwaniec Theorem 2 on `nebentypusSubmodule q k χ` (`k ≥ 2`):** -/
theorem deshouillers_iwaniec_thm2_nebentypus {q : ℕ} [NeZero q] {k : ℕ} (hk : 2 ≤ k)
    {χ : DirichletCharacter ℂ q} {N : ℕ} (hN : 1 ≤ N)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ (nebentypusSubmodule q (k : ℤ) χ))
    (a : ℕ → ℂ) :
    (((k - 2).factorial : ℝ) / (4 * π) ^ (k - 1)) * ((Gamma0 q).index : ℝ)⁻¹ *
        (∑ i : ι, ‖∑ n ∈ Finset.Icc 1 N, a n * normHeckeCoeffGamma1 (b i).1 n‖ ^ 2) ≤
      diConstant q N * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  let w : ℝ := (((k - 2).factorial : ℝ) / (4 * π) ^ (k - 1)) * ((Gamma0 q).index : ℝ)⁻¹
  have hw_pos : 0 < w := by
    have hfac : (0 : ℝ) < ((k - 2).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hidx : (0 : ℝ) < ((Gamma0 q).index : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
    positivity
  let M : ι → {n : ℕ // n ∈ Finset.Icc 1 N} → ℂ := fun i n =>
    ((Real.sqrt w : ℝ) : ℂ) * normHeckeCoeffGamma1 (b i).1 n.1
  have hdual_M : ∀ c : ι → ℂ,
      ∑ n : {n : ℕ // n ∈ Finset.Icc 1 N}, ‖∑ i : ι, c i * M i n‖ ^ 2 ≤ diConstant q N * ∑ i : ι, ‖c i‖ ^ 2 := by
    intro c
    let F : nebentypusSubmodule q (k : ℤ) χ := ∑ i : ι, c i • b i
    have hF_norm : (peterssonInnerNorm (Gamma1 q) (k : ℤ) F.1 F.1).re = ∑ i : ι, ‖c i‖ ^ 2 := by
      have hC : ⟪F, F⟫_ℂ = ((∑ i : ι, ‖c i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [F, sum_inner, inner_sum]
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i
          (fun j _ hne => by
            change ⟪c j • (b j).1, c i • (b i).1⟫_ℂ = 0
            rw [inner_smul_left, inner_smul_right]
            have h0 : ⟪(b j).1, (b i).1⟫_ℂ = 0 := b.orthonormal.2 hne
            rw [h0, mul_zero, mul_zero])
          (fun h => absurd (Finset.mem_univ i) h)]
        change ⟪c i • (b i).1, c i • (b i).1⟫_ℂ = ((‖c i‖ ^ 2 : ℝ) : ℂ)
        rw [inner_smul_left, inner_smul_right]
        have h1 : ⟪(b i).1, (b i).1⟫_ℂ = 1 := by
          change ⟪b i, b i⟫_ℂ = 1
          rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
        rw [h1, mul_one, Complex.conj_mul', Complex.ofReal_pow]
      have hre := congrArg Complex.re hC
      rw [Complex.ofReal_re] at hre
      exact hre
    have hcoeff_F : ∀ n : {n : ℕ // n ∈ Finset.Icc 1 N},
        ‖∑ i : ι, c i * M i n‖ ^ 2 =
          ((Gamma0 q).index : ℝ)⁻¹ *
            ((((k - 2).factorial : ℝ) / (4 * π * (n.1 : ℝ)) ^ (k - 1)) *
              ‖RamanujanPeterssonNebentypus.coeff F.1 n.1‖ ^ 2) := by
      intro n
      have hn_pos : (0 : ℝ) < (n.1 : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp n.2).1; omega)
      have hn_ne : n.1 ≠ 0 := by have := (Finset.mem_Icc.mp n.2).1; omega
      have hcoeff_sum : RamanujanPeterssonNebentypus.coeff F.1 n.1 =
          ∑ i : ι, c i * RamanujanPeterssonNebentypus.coeff (b i).1 n.1 := by
        change coeffGamma1LinearMap q (k : ℤ) n.1 F.1 = _
        have hF1 : F.1 = ∑ i : ι, c i • (b i).1 := by
          simp only [F, Submodule.coe_sum, SetLike.val_smul]
        rw [hF1, map_sum]
        exact Finset.sum_congr rfl fun _ _ => by rw [map_smul, smul_eq_mul]; rfl
      have hscale : ∑ i : ι, c i * M i n =
          ((Real.sqrt (((Gamma0 q).index : ℝ)⁻¹ *
            (((k - 2).factorial : ℝ) / (4 * π * (n.1 : ℝ)) ^ (k - 1))) : ℝ) : ℂ) *
            RamanujanPeterssonNebentypus.coeff F.1 n.1 := by
        rw [hcoeff_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [M, normHeckeCoeffGamma1, hn_ne, ↓reduceIte]
        have hsqrt_eq : Real.sqrt w / (n.1 : ℝ) ^ (((k : ℝ) - 1) / 2) =
            Real.sqrt (((Gamma0 q).index : ℝ)⁻¹ *
              (((k - 2).factorial : ℝ) / (4 * π * (n.1 : ℝ)) ^ (k - 1))) := by
          have hn_sqrt : (n.1 : ℝ) ^ (((k : ℝ) - 1) / 2) = Real.sqrt ((n.1 : ℝ) ^ (k - 1)) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
            congr 1; rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring
          rw [hn_sqrt, ← Real.sqrt_div hw_pos.le]; congr 1; simp only [w, mul_pow]; ring
        have hC_eq : ((Real.sqrt w : ℝ) : ℂ) / (((n.1 : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) =
            ((Real.sqrt (((Gamma0 q).index : ℝ)⁻¹ *
              (((k - 2).factorial : ℝ) / (4 * π * (n.1 : ℝ)) ^ (k - 1))) : ℝ) : ℂ) := by
          exact_mod_cast hsqrt_eq
        calc c i * (((Real.sqrt w : ℝ) : ℂ) *
              (RamanujanPeterssonNebentypus.coeff (b i).1 n.1 / (((n.1 : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)))
            = c i * (((Real.sqrt w : ℝ) : ℂ) / (((n.1 : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)) *
                RamanujanPeterssonNebentypus.coeff (b i).1 n.1 := by ring
          _ = _ := by rw [hC_eq]; ring
      rw [hscale, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by positivity), mul_assoc]
    simp_rw [hcoeff_F, ← Finset.mul_sum]
    rw [Finset.sum_coe_sort (Finset.Icc 1 N) (fun n => (((k - 2).factorial : ℝ) / (4 * π * (n : ℝ)) ^ (k - 1)) *
      ‖RamanujanPeterssonNebentypus.coeff F.1 n‖ ^ 2)]
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcore := dual_holomorphic_large_sieve_core hk F (N := N)
      (by positivity : 0 < 1 / (4 * π * (N : ℝ))) (Real.exp_pos (-1)) fun n hn => by
        have hn1 : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2
        have harg_le : 4 * π * (n : ℝ) * (1 / (4 * π * (N : ℝ))) ≤ 1 := by
          rw [mul_one_div, div_le_one (by positivity)]; gcongr
        exact incompleteGamma_tail_ge_exp_neg_one (k - 2) (by positivity) harg_le
    have hinv_exp : (Real.exp (-1))⁻¹ = Real.exp 1 := by rw [Real.exp_neg, inv_inv]
    rw [hinv_exp, hF_norm] at hcore
    have hidx_pos : (0 : ℝ) < ((Gamma0 q).index : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
    calc ((Gamma0 q).index : ℝ)⁻¹ * _
        ≤ ((Gamma0 q).index : ℝ)⁻¹ * (diConstant q N * (((Gamma0 q).index : ℝ) * ∑ i : ι, ‖c i‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hcore (inv_nonneg.mpr hidx_pos.le)
      _ = diConstant q N * ∑ i : ι, ‖c i‖ ^ 2 := by field_simp [hidx_pos.ne']
  have hmain := matrix_l2_duality M (diConstant_pos hN).le hdual_M
    (fun n : {n : ℕ // n ∈ Finset.Icc 1 N} => a n.1)
  have hLHS_eq : ∑ i : ι, ‖∑ n : {n : ℕ // n ∈ Finset.Icc 1 N}, M i n * a n.1‖ ^ 2 =
      w * ∑ i : ι, ‖∑ n ∈ Finset.Icc 1 N, a n * normHeckeCoeffGamma1 (b i).1 n‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsum_i : ∑ n : {n : ℕ // n ∈ Finset.Icc 1 N}, M i n * a n.1 =
        ((Real.sqrt w : ℝ) : ℂ) * ∑ n ∈ Finset.Icc 1 N, a n * normHeckeCoeffGamma1 (b i).1 n := by
      rw [Finset.mul_sum, ← Finset.sum_coe_sort (Finset.Icc 1 N)]
      exact Finset.sum_congr rfl fun _ _ => by simp only [M]; ring
    rw [hsum_i, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hw_pos.le]
  have hRHS_eq : ∑ n : {n : ℕ // n ∈ Finset.Icc 1 N}, ‖a n.1‖ ^ 2 = ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
    Finset.sum_coe_sort (Finset.Icc 1 N) (fun n => ‖a n‖ ^ 2)
  rwa [hLHS_eq, hRHS_eq] at hmain

/-- **Unconditional Holomorphic Deshouillers–Iwaniec Theorem 2 on `Γ₁(q)` (`k ≥ 2`):** -/
theorem deshouillers_iwaniec_thm2_gamma1 {q : ℕ} [NeZero q] {k : ℕ} (hk : 2 ≤ k)
    {N : ℕ} (hN : 1 ≤ N)
    (ι : DirichletCharacter ℂ q → Type*) [∀ χ, Fintype (ι χ)]
    (b : ∀ χ : DirichletCharacter ℂ q, OrthonormalBasis (ι χ) ℂ (nebentypusSubmodule q (k : ℤ) χ))
    (a : ℕ → ℂ) :
    let S_par := Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ (-1) = (-1 : ℂ) ^ k)
    ∑ χ ∈ S_par, (((k - 2).factorial : ℝ) / (4 * π) ^ (k - 1)) * ((Gamma0 q).index : ℝ)⁻¹ *
        (∑ i : ι χ, ‖∑ n ∈ Finset.Icc 1 N, a n * normHeckeCoeffGamma1 (b χ i).1 n‖ ^ 2) ≤
      (S_par.card : ℝ) * diConstant q N * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  dsimp only
  calc ∑ χ ∈ _, _
      ≤ ∑ _χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ (-1) = (-1 : ℂ) ^ k),
          (diConstant q N * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) :=
        Finset.sum_le_sum fun χ _ => deshouillers_iwaniec_thm2_nebentypus hk hN (b χ) a
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-! ## 3. Exact Petersson Harmonic Quadratic Form & 4th-Moment `L(s, f)^2` Large Sieve -/

/-- **Exact Petersson Harmonic Quadratic Form Identity (`Γ₀(q)`, even `k ≥ 4`):** -/
theorem petersson_harmonic_quadratic_form_gamma0 {q : ℕ} [NeZero q] {k : ℕ} (hk : 3 ≤ k)
    (heven : Even k) {N : ℕ}
    {ι : Type*} [Fintype ι] (b : ι → CuspForm (Gamma0 q) (k : ℤ))
    (hne : ∀ i, b i ≠ 0)
    (horth : Pairwise fun i j => peterssonInner (Gamma0 q) (k : ℤ) (b i) (b j) = 0)
    (hspan : Submodule.span ℂ (Set.range b) = ⊤)
    (a : ℕ → ℂ) :
    ((∑ i : ι, harmonicWeightGamma0 q k (b i) *
        ‖∑ n ∈ Finset.Icc 1 N, a n * normHeckeCoeff (b i) n‖ ^ 2 : ℝ) : ℂ) =
      ((∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 : ℝ) : ℂ) +
        2 * π * Complex.I ^ (-(k : ℤ)) *
          ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            conj (a m) * a n *
              ∑' c : PosMult q,
                (kloostermanSum (m : ℤ) (n : ℤ) c.1 / (c.1 : ℂ)) *
                  Complex.besselJ ((k - 1 : ℕ) : ℂ)
                    ((4 * π * Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ) : ℝ) : ℂ) := by
  have hLHS : ((∑ i : ι, harmonicWeightGamma0 q k (b i) *
        ‖∑ n ∈ Finset.Icc 1 N, a n * normHeckeCoeff (b i) n‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        conj (a m) * a n *
          ((((k - 2).factorial : ℂ) / (4 * π * (Real.sqrt ((m * n : ℕ) : ℝ) : ℂ)) ^ (k - 1)) *
            ∑ i : ι, conj (RamanujanPeterssonGeneral.coeff (b i) m) *
              RamanujanPeterssonGeneral.coeff (b i) n /
              peterssonInner (Gamma0 q) (k : ℤ) (b i) (b i)) := by
    rw [Complex.ofReal_sum]
    have hterm_i : ∀ i : ι,
        ((harmonicWeightGamma0 q k (b i) *
            ‖∑ n ∈ Finset.Icc 1 N, a n * normHeckeCoeff (b i) n‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          conj (a m) * a n *
            ((((k - 2).factorial : ℂ) / (4 * π * (Real.sqrt ((m * n : ℕ) : ℝ) : ℂ)) ^ (k - 1)) *
              (conj (RamanujanPeterssonGeneral.coeff (b i) m) *
                RamanujanPeterssonGeneral.coeff (b i) n /
                peterssonInner (Gamma0 q) (k : ℤ) (b i) (b i))) := by
      intro i
      rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul', map_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
      have hm_ne : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
      have hn_ne : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      have hsqrt_pow : ((Real.sqrt ((m * n : ℕ) : ℝ) : ℂ)) ^ (k - 1) =
          (((m : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) * (((n : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) := by
        have hR : (Real.sqrt ((m * n : ℕ) : ℝ)) ^ (k - 1) =
            (m : ℝ) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ (((k : ℝ) - 1) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
            Nat.cast_mul, Real.mul_rpow hm_pos.le hn_pos.le]
          have hexp : (1 / 2 : ℝ) * ((k - 1 : ℕ) : ℝ) = ((k : ℝ) - 1) / 2 := by
            rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring
          rw [hexp]
        exact_mod_cast hR
      simp only [harmonicWeightGamma0, normHeckeCoeff, hm_ne, hn_ne, ↓reduceIte, map_mul, map_div₀,
        Complex.conj_ofReal, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_mul,
        Complex.ofReal_pow, Complex.ofReal_ofNat, Int.cast_natCast]
      rw [← peterssonInner_self_eq_ofReal_re (b i), mul_pow (4 * (π : ℂ)) _, mul_pow (4 : ℂ) _, hsqrt_pow]
      ring
    simp_rw [hterm_i]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => by rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [hLHS]
  have htr : ∀ m ∈ Finset.Icc 1 N, ∀ n ∈ Finset.Icc 1 N,
      (((k - 2).factorial : ℂ) / (4 * π * (Real.sqrt ((m * n : ℕ) : ℝ) : ℂ)) ^ (k - 1)) *
        (∑ i : ι, conj (RamanujanPeterssonGeneral.coeff (b i) m) *
          RamanujanPeterssonGeneral.coeff (b i) n /
          peterssonInner (Gamma0 q) (k : ℤ) (b i) (b i)) =
      (if m = n then (1 : ℂ) else 0) +
        2 * π * Complex.I ^ (-(k : ℤ)) *
          ∑' c : PosMult q,
            (kloostermanSum (m : ℤ) (n : ℤ) c.1 / (c.1 : ℂ)) *
              Complex.besselJ ((k - 1 : ℕ) : ℂ)
                ((4 * π * Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ) : ℝ) : ℂ) :=
    fun m hm n hn => petersson_trace_gamma0_orthogonal q hk heven
      (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hn).1 b hne horth hspan
  have hsplit : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        conj (a m) * a n *
          ((((k - 2).factorial : ℂ) / (4 * π * (Real.sqrt ((m * n : ℕ) : ℝ) : ℂ)) ^ (k - 1)) *
            ∑ i : ι, conj (RamanujanPeterssonGeneral.coeff (b i) m) *
              RamanujanPeterssonGeneral.coeff (b i) n /
              peterssonInner (Gamma0 q) (k : ℤ) (b i) (b i)) =
      (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        conj (a m) * a n * (if m = n then (1 : ℂ) else 0)) +
      2 * π * Complex.I ^ (-(k : ℤ)) *
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          conj (a m) * a n *
            ∑' c : PosMult q,
              (kloostermanSum (m : ℤ) (n : ℤ) c.1 / (c.1 : ℂ)) *
                Complex.besselJ ((k - 1 : ℕ) : ℂ)
                  ((4 * π * Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ) : ℝ) : ℂ) := by
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n hn => by
      rw [← Finset.mul_sum, ← Finset.mul_sum, htr m hm n hn]; ring
  rw [hsplit]; congr 1
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.sum_eq_single m (fun n _ hne => by simp [Ne.symm hne]) (fun h => absurd hm h)]
  simp [Complex.conj_mul']

/-- **Holomorphic 4th-Moment `L(s, f)^2` Dirichlet-Polynomial Large Sieve (this paper Engine):** -/
theorem di_fourth_moment_dirichlet_poly_gamma0 {q : ℕ} [NeZero q] {k : ℕ} (hk : 2 ≤ k)
    {M : ℕ} (hM : 1 ≤ M)
    {ι : Type*} [Fintype ι] (b : ι → CuspForm (Gamma0 q) (k : ℤ))
    (hne : ∀ i, b i ≠ 0)
    (horth : Pairwise fun i j => peterssonInner (Gamma0 q) (k : ℤ) (b i) (b j) = 0)
    (c : ℕ → ℂ) :
    ∑ i : ι, harmonicWeightGamma0 q k (b i) *
        ‖∑ m ∈ Finset.Icc 1 M, ((Nat.divisors m).card : ℂ) * c m * normHeckeCoeff (b i) m‖ ^ 2 ≤
      diConstant q M * ∑ m ∈ Finset.Icc 1 M, ((Nat.divisors m).card : ℝ) ^ 2 * ‖c m‖ ^ 2 := by
  have h := deshouillers_iwaniec_thm2_gamma0 hk hM b hne horth
    (fun m => ((Nat.divisors m).card : ℂ) * c m)
  refine h.trans_eq ?_
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by rw [norm_mul, Complex.norm_natCast, mul_pow]

/-! ## 4. Concrete Non-Vacuity Witness (`non-vacuity witness check`) -/

/-- Witness: Holomorphic Deshouillers–Iwaniec Theorem 2 (`k = 12`, both universal and `k`-aspect
forms) instantiated concretely on Ramanujan's `Δ ∈ S₁₂(Γ₀(1))` at `N = 2`. -/
example :
    harmonicWeightGamma0 1 12 discriminantGamma0 *
        ‖∑ n ∈ Finset.Icc 1 2, (1 : ℂ) * normHeckeCoeff discriminantGamma0 n‖ ^ 2 ≤
      diConstant 1 2 * ∑ _n ∈ Finset.Icc 1 2, ‖(1 : ℂ)‖ ^ 2 ∧
    harmonicWeightGamma0 1 12 discriminantGamma0 *
        ‖∑ n ∈ Finset.Icc 1 2, (1 : ℂ) * normHeckeCoeff discriminantGamma0 n‖ ^ 2 ≤
      diConstantLargeK 1 12 2 * ∑ _n ∈ Finset.Icc 1 2, ‖(1 : ℂ)‖ ^ 2 ∧
    0 < harmonicWeightGamma0 1 12 discriminantGamma0 := by
  let b : Fin 1 → CuspForm (Gamma0 1) 12 := fun _ => discriminantGamma0
  have h1 := deshouillers_iwaniec_thm2_gamma0 (q := 1) (k := 12) (by omega) (N := 2) (by omega)
    b (fun _ => discriminantGamma0_ne_zero) (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ => 1)
  have h2 := deshouillers_iwaniec_thm2_gamma0_largeK (q := 1) (k := 12) (by omega) (N := 2) (by omega)
    b (fun _ => discriminantGamma0_ne_zero) (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ => 1)
  exact ⟨by simpa [b] using h1, by simpa [b] using h2,
    harmonicWeightGamma0_pos 12 discriminantGamma0_ne_zero⟩

end Foundations.LibGL2
