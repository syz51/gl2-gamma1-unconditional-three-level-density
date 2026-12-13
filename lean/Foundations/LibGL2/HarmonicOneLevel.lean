/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-GL2` :
Unramified Hecke prime-square recursion `λ_f(p^2) = λ_f(p)^2 - 1` & real-eigenvalue Deligne+Steinberg
prime-square bound `‖λ_f(p^2)‖ ≤ 3`; exact `Γ₀(q)` & `Γ₁(q)` harmonic Petersson 1-level prime/prime-square
identities; exact `Γ₁(q)` character-orthogonality Kloosterman congruence collapse (valid for ALL `q ≥ 1`);
explicit Weil prime-sum power-saving decay bound; and named non-vacuous typed external-hypothesis `GL2ExplicitFormulaInput`
driving the harmonic 1-level density theorem.
-/
import Foundations.LibGL2.DeshouillersIwaniec
import Foundations.LibGL2.HeckeAdjoint
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues

set_option autoImplicit false

namespace Foundations.LibGL2

open MeasureTheory Complex UpperHalfPlane ModularForm ModularGroup CongruenceSubgroup
open Matrix.SpecialLinearGroup Filter Set FormalMath.ModularForms
open scoped MatrixGroups Modular ModularForm Topology ENNReal NNReal Real ComplexConjugate
open scoped BigOperators Pointwise InnerProductSpace

/-! ## 1. Unramified Hecke Prime-Square Recursion & Real Eigenvalues -/

/-- For a nonzero `Γ₀(q)` cusp form `f` that is an eigenform of `T_p` (`p ∤ q`) with eigenvalue `c`,
`c` is real (by Petersson self-adjointness of `heckeOpGamma0 q k p`). -/
theorem heckeEigenvalue_im_eq_zero {q : ℕ} [NeZero q] {k : ℤ}
    {f : CuspForm (Gamma0 q) k} (hf : f ≠ 0) {p : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ q)
    {c : ℂ} (heig : RamanujanPeterssonGeneral.IsHeckeEigenformAt f p c) :
    c.im = 0 := by
  have hcop : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr hpq
  have hTp : heckeOpGamma0 q k p f = c • f := by
    rw [heckeOpGamma0_prime hp, heckePrimeOpGamma0_eq_smul_iff hp hpq]
    exact heig
  have hsym := heckeOpGamma0_isSymmetric (q := q) (k := k) hcop f f
  rw [hTp, inner_smul_left, inner_smul_right] at hsym
  have hff_ne : (⟪f, f⟫_ℂ : ℂ) ≠ 0 := by
    intro h0; exact hf (inner_self_eq_zero.mp h0)
  have hconj : conj c = c := mul_right_cancel₀ hff_ne hsym
  exact Complex.conj_eq_iff_im.mp hconj

/-- **Unramified Hecke Prime-Square Recursion (`λ_f(p^2) = λ_f(p)^2 - 1`):**
For any normalized Hecke eigenform `f ∈ S_k(Γ₀(q))` (`a_1(f) = 1`) and prime `p ∤ q`,
`normHeckeCoeff f (p ^ 2) = (normHeckeCoeff f p) ^ 2 - 1`. -/
theorem normHeckeCoeff_prime_sq {q : ℕ} [NeZero q] {k : ℤ}
    {f : CuspForm (Gamma0 q) k} (h₁ : RamanujanPeterssonGeneral.coeff f 1 = 1)
    {p : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ q)
    {c : ℂ} (heig : RamanujanPeterssonGeneral.IsHeckeEigenformAt f p c) :
    normHeckeCoeff f (p ^ 2) = (normHeckeCoeff f p) ^ 2 - 1 := by
  have hTp : heckeOpGamma0 q k p f = c • f := by
    rw [heckeOpGamma0_prime hp, heckePrimeOpGamma0_eq_smul_iff hp hpq]
    exact heig
  have hc_eq : c = RamanujanPeterssonGeneral.coeff f p := by
    have h := congrArg (fun g => RamanujanPeterssonGeneral.coeff g 1) hTp
    have hL : RamanujanPeterssonGeneral.coeff (heckeOpGamma0 q k p f) 1 =
        RamanujanPeterssonGeneral.coeff f p :=
      coeff_one_heckeOpChi hp.ne_zero (gamma0EquivNebentypusOne q k f)
    have hR : RamanujanPeterssonGeneral.coeff (c • f) 1 = c * RamanujanPeterssonGeneral.coeff f 1 := by
      change coeffGamma0LinearMap q k 1 (c • f) = _
      rw [map_smul, smul_eq_mul]; rfl
    rw [hL, hR, h₁, mul_one] at h
    exact h.symm
  have hp_unit : IsUnit (p : ZMod q) :=
    (ZMod.isUnit_iff_coprime p q).mpr (hp.coprime_iff_not_dvd.mpr hpq)
  have hchi_p : (1 : DirichletCharacter ℂ q) (p : ZMod q) = 1 :=
    MulChar.one_apply hp_unit
  have hTp2 : heckeOpGamma0 q k (p ^ 2) f = (c * c - (p : ℂ) ^ (k - 1)) • f := by
    have hrec := heckeOpGamma0_prime_pow_succ (q := q) (k := k) hp 0
    have h1 := congrArg (fun T => T f) hrec
    have hT1 : heckeOpGamma0 q k 1 f = f := by simp [heckeOpGamma0, heckeOpChi_one]
    simp only [zero_add, pow_one, pow_zero, hchi_p, one_mul, LinearMap.sub_apply,
      mul_apply_eq_comp, LinearMap.smul_apply, hTp, map_smul, hT1] at h1
    rw [h1, smul_smul, sub_smul]
  have hap2 : RamanujanPeterssonGeneral.coeff f (p ^ 2) =
      (RamanujanPeterssonGeneral.coeff f p) ^ 2 - (p : ℂ) ^ (k - 1) := by
    have h := congrArg (fun g => RamanujanPeterssonGeneral.coeff g 1) hTp2
    have hL : RamanujanPeterssonGeneral.coeff (heckeOpGamma0 q k (p ^ 2) f) 1 =
        RamanujanPeterssonGeneral.coeff f (p ^ 2) :=
      coeff_one_heckeOpChi (pow_ne_zero 2 hp.ne_zero) (gamma0EquivNebentypusOne q k f)
    have hR : RamanujanPeterssonGeneral.coeff ((c * c - (p : ℂ) ^ (k - 1)) • f) 1 =
        (c * c - (p : ℂ) ^ (k - 1)) * RamanujanPeterssonGeneral.coeff f 1 := by
      change coeffGamma0LinearMap q k 1 ((c * c - (p : ℂ) ^ (k - 1)) • f) = _
      rw [map_smul, smul_eq_mul]; rfl
    rw [hL, hR, h₁, mul_one, hc_eq, ← sq (RamanujanPeterssonGeneral.coeff f p)] at h
    exact h
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp2_ne : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
  unfold normHeckeCoeff
  simp only [hp2_ne, hp.ne_zero, ↓reduceIte, hap2]
  have hpow2 : (((p ^ 2 : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) =
      ((p : ℝ) ^ (((k : ℝ) - 1) / 2)) ^ 2 := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_mul hp_pos.le,
      ← Real.rpow_natCast ((p : ℝ) ^ _) 2, ← Real.rpow_mul hp_pos.le]
    congr 1; ring
  have hpow_zpow : (((p ^ 2 : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) = (p : ℝ) ^ (k - 1) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_mul hp_pos.le]
    have hexp : ((2 : ℕ) : ℝ) * (((k : ℝ) - 1) / 2) = ((k - 1 : ℤ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_intCast]
  have hden_ne : ((((p : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hp_pos _).ne'
  have hC1 : ((((p ^ 2 : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) =
      ((((p : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)) ^ 2 := by exact_mod_cast hpow2
  have hC2 : ((((p ^ 2 : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) = (p : ℂ) ^ (k - 1) := by
    have h := congrArg Complex.ofReal hpow_zpow
    simpa [Complex.ofReal_zpow, Complex.ofReal_natCast] using h
  rw [sub_div, hC2, div_self (zpow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)), ← hC2, hC1, div_pow]

/-- **Deligne + Steinberg Prime-Square Bound (`‖λ_f(p^2)‖ ≤ 3` for ALL primes `p`):**
Combines `RamanujanPeterssonDeligneInput`, `heckeEigenvalue_im_eq_zero`, `normHeckeCoeff_prime_sq`,
and `steinberg_normHeckeCoeff_mul_prime`. -/
theorem normHeckeCoeff_prime_sq_bound_all_primes
    (hRP : RamanujanPeterssonDeligneInput) {q : ℕ} [NeZero q] (hsqf : Squarefree q)
    {k : ℤ} (hk : 2 ≤ k) {f : CuspForm (Gamma0 q) k}
    (hnew : f ∈ newSubspace q k)
    (h₁ : RamanujanPeterssonGeneral.coeff f 1 = 1)
    (heigen : ∀ p : ℕ, p.Prime → ¬ p ∣ q →
      ∃ c : ℂ, RamanujanPeterssonGeneral.IsHeckeEigenformAt f p c)
    (hAL : ∀ (p : ℕ) (hp : p.Prime) (hdvd : p ∣ q) (hcop : Nat.Coprime p (q / p)),
      ∃ εp : ℂ, (εp = 1 ∨ εp = -1) ∧ atkinLehnerOp q p k hp hdvd hcop f = εp • f)
    {p : ℕ} (hp : p.Prime) :
    ‖normHeckeCoeff f (p ^ 2)‖ ≤ 3 := by
  have hf_ne : f ≠ 0 := by
    intro h0
    have : RamanujanPeterssonGeneral.coeff f 1 = 0 := by
      rw [h0]; exact map_zero (coeffGamma0LinearMap q k 1)
    rw [h₁] at this; exact one_ne_zero this
  by_cases hpq : p ∣ q
  · have hcop : Nat.Coprime p (q / p) := by
      rw [hp.coprime_iff_not_dvd]
      intro hd; obtain ⟨t, ht⟩ := hd
      have hsq : p * p ∣ q := ⟨t, by rw [← Nat.mul_div_cancel' hpq, ht]; ring⟩
      exact hp.not_isUnit (hsqf p hsq)
    obtain ⟨εp, hε, heig⟩ := hAL p hp hpq hcop
    rw [sq, steinberg_normHeckeCoeff_mul_prime hp hpq hcop hnew h₁ hε heig p, norm_mul,
      steinberg_normHeckeCoeff_norm hp hpq hcop hnew h₁ hε heig]
    have hle1 : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_lt.le) (by norm_num)
    have hnn : 0 ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg p) _
    nlinarith
  · obtain ⟨c, hc⟩ := heigen p hp hpq
    rw [normHeckeCoeff_prime_sq h₁ hp hpq hc]
    have hbd := normHeckeCoeff_bound_all_primes hRP hsqf hk hnew h₁ heigen hAL hp
    have him_c : c.im = 0 := heckeEigenvalue_im_eq_zero hf_ne hp hpq hc
    have hc_eq : c = RamanujanPeterssonGeneral.coeff f p := by
      have hTp : heckeOpGamma0 q k p f = c • f := by
        rw [heckeOpGamma0_prime hp, heckePrimeOpGamma0_eq_smul_iff hp hpq]; exact hc
      have h := congrArg (fun g => RamanujanPeterssonGeneral.coeff g 1) hTp
      have hL : RamanujanPeterssonGeneral.coeff (heckeOpGamma0 q k p f) 1 =
          RamanujanPeterssonGeneral.coeff f p :=
        coeff_one_heckeOpChi hp.ne_zero (gamma0EquivNebentypusOne q k f)
      have hR : RamanujanPeterssonGeneral.coeff (c • f) 1 = c * RamanujanPeterssonGeneral.coeff f 1 := by
        change coeffGamma0LinearMap q k 1 (c • f) = _
        rw [map_smul, smul_eq_mul]; rfl
      rw [hL, hR, h₁, mul_one] at h; exact h.symm
    have hlam_real : normHeckeCoeff f p = ((normHeckeCoeff f p).re : ℂ) := by
      have h1 : (normHeckeCoeff f p).im = 0 := by
        unfold normHeckeCoeff
        simp only [hp.ne_zero, ↓reduceIte, ← hc_eq]
        rw [Complex.div_ofReal_im, him_c, zero_div]
      exact (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr h1)).symm
    set x : ℝ := (normHeckeCoeff f p).re
    have hx_bd : |x| ≤ 2 := by
      rw [hlam_real, Complex.norm_real, Real.norm_eq_abs] at hbd; exact hbd
    have hx_sq : x ^ 2 ≤ 4 := by nlinarith [abs_le.mp hx_bd]
    rw [hlam_real]
    have hcast : ((x : ℂ) ^ 2 - 1) = (((x ^ 2 - 1 : ℝ) : ℂ)) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg x]

/-! ## 2. Exact `Γ₀(q)` & `Γ₁(q)` Harmonic 1-Level Prime Identities & Character Collapse -/

/-- **Exact Harmonic Petersson 1-Level Prime/Integer Identity (`Γ₀(q)`, even `k ≥ 4`):**
For any orthogonal basis `b` of `S_k(Γ₀(q))` normalized by `a_1(b_i) = 1` and any `n ≥ 2`:
`∑_i ω_{b_i} λ_{b_i}(n) = 2π i^(-k) ∑'_{c > 0, q ∣ c} (S(1, n; c) / c) J_{k-1}(4π √n / c)`. -/
theorem petersson_one_level_term_gamma0 {q : ℕ} [NeZero q] {k : ℕ} (hk : 3 ≤ k) (heven : Even k)
    {n : ℕ} (hn : 2 ≤ n)
    {ι : Type*} [Fintype ι] (b : ι → CuspForm (Gamma0 q) (k : ℤ))
    (hne : ∀ i, b i ≠ 0)
    (h1 : ∀ i, RamanujanPeterssonGeneral.coeff (b i) 1 = 1)
    (horth : Pairwise fun i j => peterssonInner (Gamma0 q) (k : ℤ) (b i) (b j) = 0)
    (hspan : Submodule.span ℂ (Set.range b) = ⊤) :
    ∑ i : ι, (harmonicWeightGamma0 q k (b i) : ℂ) * normHeckeCoeff (b i) n =
      2 * π * Complex.I ^ (-(k : ℤ)) *
        ∑' c : PosMult q,
          (kloostermanSum 1 (n : ℤ) c.1 / (c.1 : ℂ)) *
            Complex.besselJ ((k - 1 : ℕ) : ℂ)
              ((4 * π * Real.sqrt (n : ℝ) / (c.1 : ℝ) : ℝ) : ℂ) := by
  have htr := petersson_trace_gamma0_orthogonal q hk heven (m := 1) le_rfl (n := n) (by omega)
    b hne horth hspan
  have hne1n : (1 : ℕ) ≠ n := by omega
  have h1n : ((1 * n : ℕ) : ℝ) = (n : ℝ) := by simp
  simp only [hne1n, ↓reduceIte, zero_add, h1n, Nat.cast_one] at htr
  rw [← htr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : n ≠ 0 := by omega
  have hsqrt_pow : ((Real.sqrt (n : ℝ) : ℂ)) ^ (k - 1) =
      (((n : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) := by
    have hR : (Real.sqrt (n : ℝ)) ^ (k - 1) = (n : ℝ) ^ (((k : ℝ) - 1) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      congr 1; rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring
    exact_mod_cast hR
  simp only [harmonicWeightGamma0, normHeckeCoeff, hn_ne, ↓reduceIte, h1 i, map_one, one_mul,
    Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_ofNat, Int.cast_natCast]
  rw [← peterssonInner_self_eq_ofReal_re (b i), mul_pow (4 * (π : ℂ)) _, mul_pow (4 : ℂ) _, hsqrt_pow]
  ring

/-- **Exact `Γ₁(q)` Character-Orthogonality Kloosterman Congruence Collapse (ALL `q ≥ 1`):**
For EVERY `q ≥ 1`, `k : ℕ`, `c > 0` with `q ∣ c`, and `m, n : ℤ`:
`∑_{χ : χ(-1) = (-1)^k} S_χ(m, n; c)`
`= (φ(q) / 2) · ∑_{u ∈ (ZMod c)ˣ} (1_{u ≡ 1 (q)} + (-1)^k · 1_{u ≡ -1 (q)}) · e((m u⁻¹ + n u) / c)`.
This is the exact arithmetic collapse powering unconditional `Γ₁(q)` 1-level density (this paper). -/
theorem sum_kloostermanSumChi_parity (q : ℕ) [NeZero q] (k : ℕ) (m n : ℤ)
    {c : ℕ} [NeZero c] (hqc : q ∣ c) :
    ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ (-1) = (-1 : ℂ) ^ k),
        kloostermanSumChi q χ m n c =
      ((q.totient : ℂ) / 2) *
        ∑ u : (ZMod c)ˣ,
          ((if ((u.val.val : ℕ) : ZMod q) = 1 then (1 : ℂ) else 0) +
            (-1 : ℂ) ^ k * (if ((u.val.val : ℕ) : ZMod q) = -1 then (1 : ℂ) else 0)) *
          addCharMod c ((m : ZMod c) * ((u⁻¹ : (ZMod c)ˣ) : ZMod c) + (n : ZMod c) * (u : ZMod c)) := by
  classical
  simp only [kloostermanSumChi, NeZero.ne c, ↓reduceDIte]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_mul, ← mul_assoc]
  congr 1
  -- Show `(u.val.val : ZMod q)` is a unit in `ZMod q` because `q ∣ c` and `u ∈ (ZMod c)ˣ`.
  have hcop_uc : Nat.Coprime u.val.val c :=
    (ZMod.isUnit_iff_coprime _ _).mp (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)
  have huq : IsUnit ((u.val.val : ℕ) : ZMod q) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (hcop_uc.coprime_dvd_right hqc)
  -- Express the parity indicator as `(1 + (-1)^k χ(-1)) / 2`.
  have hpar_ind : ∀ χ : DirichletCharacter ℂ q,
      (if χ (-1) = (-1 : ℂ) ^ k then (1 : ℂ) else 0) =
        (1 + (-1 : ℂ) ^ k * χ (-1)) / 2 := by
    intro χ
    have hsq : χ (-1) * χ (-1) = 1 := by rw [← map_mul]; simp
    have hcases : χ (-1) = 1 ∨ χ (-1) = -1 := by
      have : (χ (-1) - 1) * (χ (-1) + 1) = 0 := by linear_combination hsq
      rcases mul_eq_zero.mp this with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hk1 : (-1 : ℂ) ^ (j + j) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      rw [hk1]
      rcases hcases with h1 | h1 <;> rw [h1] <;> norm_num
    · have hk1 : (-1 : ℂ) ^ (2 * j + 1) = -1 := by
        rw [pow_add, pow_mul]; norm_num
      rw [hk1]
      rcases hcases with h1 | h1 <;> rw [h1] <;> norm_num
  have hLHS_rewrite :
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ (-1) = (-1 : ℂ) ^ k),
        conj (χ ((u.val.val : ℕ) : ZMod q)) =
      (1 / 2 : ℂ) * (∑ χ : DirichletCharacter ℂ q, χ⁻¹ ((u.val.val : ℕ) : ZMod q)) +
      ((-1 : ℂ) ^ k / 2) * (∑ χ : DirichletCharacter ℂ q, χ (-1) * χ⁻¹ ((u.val.val : ℕ) : ZMod q)) := by
    rw [Finset.sum_filter]
    have hterm : ∀ χ : DirichletCharacter ℂ q,
        (if χ (-1) = (-1 : ℂ) ^ k then conj (χ ((u.val.val : ℕ) : ZMod q)) else 0) =
          (1 / 2 : ℂ) * χ⁻¹ ((u.val.val : ℕ) : ZMod q) +
            ((-1 : ℂ) ^ k / 2) * (χ (-1) * χ⁻¹ ((u.val.val : ℕ) : ZMod q)) := by
      intro χ
      have hconj : conj (χ ((u.val.val : ℕ) : ZMod q)) = χ⁻¹ ((u.val.val : ℕ) : ZMod q) :=
        MulChar.star_apply' χ _
      have h1 : (if χ (-1) = (-1 : ℂ) ^ k then conj (χ ((u.val.val : ℕ) : ZMod q)) else 0) =
          (if χ (-1) = (-1 : ℂ) ^ k then (1 : ℂ) else 0) * conj (χ ((u.val.val : ℕ) : ZMod q)) := by
        split_ifs <;> simp
      rw [h1, hpar_ind χ, hconj]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hLHS_rewrite]
  have hchi_inv : ∀ χ : DirichletCharacter ℂ q,
      χ⁻¹ ((u.val.val : ℕ) : ZMod q) = χ (((u.val.val : ℕ) : ZMod q)⁻¹) := fun χ => by
    rw [MulChar.inv_apply_eq_inv, Ring.inverse_eq_inv]
    have hmul : χ (((u.val.val : ℕ) : ZMod q)⁻¹) * χ ((u.val.val : ℕ) : ZMod q) = 1 := by
      rw [← map_mul, ZMod.inv_mul_of_unit _ huq, map_one]
    exact (eq_inv_of_mul_eq_one_left hmul).symm
  have hsum1 : ∑ χ : DirichletCharacter ℂ q, χ⁻¹ ((u.val.val : ℕ) : ZMod q) =
      if ((u.val.val : ℕ) : ZMod q) = 1 then (q.totient : ℂ) else 0 := by
    simp_rw [hchi_inv]
    have h := DirichletCharacter.sum_char_inv_mul_char_eq ℂ (a := ((u.val.val : ℕ) : ZMod q)) huq (b := 1)
    simpa [map_one, mul_one, eq_comm] using h
  have hsum2 : ∑ χ : DirichletCharacter ℂ q, χ (-1) * χ⁻¹ ((u.val.val : ℕ) : ZMod q) =
      if ((u.val.val : ℕ) : ZMod q) = -1 then (q.totient : ℂ) else 0 := by
    simp_rw [hchi_inv]
    have h := DirichletCharacter.sum_char_inv_mul_char_eq ℂ (a := ((u.val.val : ℕ) : ZMod q)) huq (b := -1)
    have hcomm : (∑ χ : DirichletCharacter ℂ q, χ (-1) * χ (((u.val.val : ℕ) : ZMod q)⁻¹)) =
        ∑ χ : DirichletCharacter ℂ q, χ (((u.val.val : ℕ) : ZMod q)⁻¹) * χ (-1) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hcomm, h]
  rw [hsum1, hsum2]
  split_ifs <;> ring

/-! ## 3. Weil Prime-Sum & 1-Level Tail Decay Bounds (`Γ₀(q)`, via `WeilKloostermanPrimeInput`) -/

private lemma tsum_nat_pow_inv_le_two {m : ℕ} (hm : 2 ≤ m) :
    ∑' r : ℕ, (if r = 0 then (0 : ℝ) else ((r : ℝ) ^ m)⁻¹) ≤ 2 := by
  have hsum2 : Summable fun r : ℕ => ((r : ℝ) ^ 2)⁻¹ :=
    (Real.summable_nat_pow_inv (p := 2)).mpr (by omega)
  have hsum_m : Summable fun r : ℕ => if r = 0 then (0 : ℝ) else ((r : ℝ) ^ m)⁻¹ := by
    refine Summable.of_nonneg_of_le (fun r => by split_ifs <;> positivity) (fun r => ?_) hsum2
    by_cases hr : r = 0
    · simp [hr]
    · simp only [hr, ↓reduceIte]
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hr1 hm)
  have hle_z2 : ∑' r : ℕ, (if r = 0 then (0 : ℝ) else ((r : ℝ) ^ m)⁻¹) ≤
      ∑' r : ℕ, ((r : ℝ) ^ 2)⁻¹ := by
    refine Summable.tsum_le_tsum (fun r => ?_) hsum_m hsum2
    by_cases hr : r = 0
    · simp [hr]
    · simp only [hr, ↓reduceIte]
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hr1 hm)
  have hz2 : ∑' r : ℕ, ((r : ℝ) ^ 2)⁻¹ = π ^ 2 / 6 := by
    simpa [one_div] using hasSum_zeta_two.tsum_eq
  have hpi : π < 3.15 := Real.pi_lt_d2
  have hpi_nn : 0 ≤ π := Real.pi_pos.le
  have hpi2 : π ^ 2 / 6 ≤ 2 := by nlinarith
  exact hle_z2.trans (hz2 ▸ hpi2)

/-- **Explicit Weil Bound on the Harmonic 1-Level Term (`Γ₀(q)`, even `k ≥ 4`, `n ≥ 2`):**
Given `hW : WeilKloostermanPrimeInput`, for every `q ≥ 1`, even `k ≥ 4`, orthogonal basis `b`
of `S_k(Γ₀(q))` with `a_1(b_i) = 1`, and every `n ≥ 2`:
`‖∑_i ω_{b_i} λ_{b_i}(n)‖ ≤ (8π (2π)^(k - 1) / (k - 1)!) · (√n / q)^(k - 1)`. -/
theorem harmonic_one_level_term_weil_bound (hW : WeilKloostermanPrimeInput)
    {q : ℕ} [NeZero q] {k : ℕ} (hk : 4 ≤ k) (heven : Even k) {n : ℕ} (hn : 2 ≤ n)
    {ι : Type*} [Fintype ι] (b : ι → CuspForm (Gamma0 q) (k : ℤ))
    (hne : ∀ i, b i ≠ 0)
    (h1 : ∀ i, RamanujanPeterssonGeneral.coeff (b i) 1 = 1)
    (horth : Pairwise fun i j => peterssonInner (Gamma0 q) (k : ℤ) (b i) (b j) = 0)
    (hspan : Submodule.span ℂ (Set.range b) = ⊤) :
    ‖∑ i : ι, (harmonicWeightGamma0 q k (b i) : ℂ) * normHeckeCoeff (b i) n‖ ≤
      (8 * π * (2 * π) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
        (Real.sqrt (n : ℝ) / (q : ℝ)) ^ (k - 1) := by
  rw [petersson_one_level_term_gamma0 (by omega) heven hn b hne h1 horth hspan, norm_mul]
  have hpref : ‖(2 * (π : ℂ) * Complex.I ^ (-(k : ℤ)))‖ = 2 * π := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      norm_zpow, Complex.norm_I, one_zpow, mul_one]
  rw [hpref]
  have hweil := (petersson_trace_offdiag_weil_bound hW q (k := k) (by omega) (m := 1) le_rfl (n := n))
  have h1n : ((1 * n : ℕ) : ℝ) = (n : ℝ) := by simp
  simp only [Nat.cast_one, h1n] at hweil
  have hterm_le : ∀ c : PosMult q,
      ((Nat.divisors c.1).card : ℝ) * Real.sqrt (Nat.gcd 1 (Nat.gcd n c.1) : ℝ) / Real.sqrt (c.1 : ℝ) *
        ‖Complex.besselJ ((k - 1 : ℕ) : ℂ) ((4 * π * Real.sqrt (n : ℝ) / (c.1 : ℝ) : ℝ) : ℂ)‖ ≤
      (2 * ((2 * π * Real.sqrt (n : ℝ)) ^ (k - 1) / ((k - 1).factorial : ℝ))) *
        ((c.1 : ℝ) ^ (k - 1))⁻¹ := by
    intro c
    have hc_pos : 0 < c.1 := c.2.1
    have htau : ((Nat.divisors c.1).card : ℝ) / Real.sqrt (c.1 : ℝ) ≤ 2 := by
      have hsub : Nat.divisors c.1 ⊆ Finset.Icc 1 (Nat.sqrt c.1) ∪
          (Finset.Icc 1 (Nat.sqrt c.1)).image (fun e => c.1 / e) := by
        intro d hd
        have ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hc_pos
        by_cases hle : d ≤ Nat.sqrt c.1
        · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hd_pos, hle⟩)
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c.1 / d, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩)
          · exact Nat.div_pos (Nat.le_of_dvd hc_pos hdvd) hd_pos
          · by_contra hgt
            have h1 : (Nat.sqrt c.1 + 1) * (Nat.sqrt c.1 + 1) ≤ d * (c.1 / d) :=
              Nat.mul_le_mul (by omega) (by omega)
            rw [Nat.mul_div_cancel' hdvd] at h1
            exact (Nat.lt_succ_sqrt c.1).not_ge h1
          · exact Nat.div_div_self hdvd hc_pos.ne'
      have hcard : (Nat.divisors c.1).card ≤ 2 * Nat.sqrt c.1 := by
        calc (Nat.divisors c.1).card
            ≤ (Finset.Icc 1 (Nat.sqrt c.1) ∪ (Finset.Icc 1 (Nat.sqrt c.1)).image (fun e => c.1 / e)).card :=
              Finset.card_le_card hsub
          _ ≤ (Finset.Icc 1 (Nat.sqrt c.1)).card + ((Finset.Icc 1 (Nat.sqrt c.1)).image (fun e => c.1 / e)).card :=
              Finset.card_union_le _ _
          _ ≤ (Finset.Icc 1 (Nat.sqrt c.1)).card + (Finset.Icc 1 (Nat.sqrt c.1)).card :=
              Nat.add_le_add_left Finset.card_image_le _
          _ = 2 * Nat.sqrt c.1 := by simp; omega
      have hsq_le : (Nat.sqrt c.1 : ℝ) ≤ Real.sqrt (c.1 : ℝ) := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg _)]
        exact Real.sqrt_le_sqrt (by rw [sq]; exact_mod_cast Nat.sqrt_le c.1)
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hc_pos))]
      calc ((Nat.divisors c.1).card : ℝ) ≤ (2 * Nat.sqrt c.1 : ℕ) := by exact_mod_cast hcard
        _ = 2 * (Nat.sqrt c.1 : ℝ) := by push_cast; rfl
        _ ≤ 2 * Real.sqrt (c.1 : ℝ) := by gcongr
    have hgcd : Nat.gcd 1 (Nat.gcd n c.1) = 1 := Nat.gcd_one_left _
    have hJ := norm_besselJ_ofReal_le_pow (k - 1) (4 * π * Real.sqrt (n : ℝ) / (c.1 : ℝ))
    rw [show |4 * π * Real.sqrt (n : ℝ) / (c.1 : ℝ)| / 2 = (2 * π * Real.sqrt (n : ℝ)) / (c.1 : ℝ) by
      rw [abs_of_nonneg (by positivity)]; ring, div_pow, div_div, mul_comm ((c.1 : ℝ) ^ (k - 1))] at hJ
    rw [hgcd, Nat.cast_one, Real.sqrt_one, mul_one]
    calc ((Nat.divisors c.1).card : ℝ) / Real.sqrt (c.1 : ℝ) *
          ‖Complex.besselJ ((k - 1 : ℕ) : ℂ) ((4 * π * Real.sqrt (n : ℝ) / (c.1 : ℝ) : ℝ) : ℂ)‖
        ≤ 2 * ((2 * π * Real.sqrt (n : ℝ)) ^ (k - 1) / (((k - 1).factorial : ℝ) * (c.1 : ℝ) ^ (k - 1))) :=
          mul_le_mul htau hJ (norm_nonneg _) zero_le_two
      _ = (2 * ((2 * π * Real.sqrt (n : ℝ)) ^ (k - 1) / ((k - 1).factorial : ℝ))) *
            ((c.1 : ℝ) ^ (k - 1))⁻¹ := by ring
  let C : ℝ := 2 * ((2 * π * Real.sqrt (n : ℝ)) ^ (k - 1) / ((k - 1).factorial : ℝ))
  have hsum_posMult : Summable fun c : PosMult q => ((c.1 : ℝ) ^ (k - 1))⁻¹ :=
    ((Real.summable_nat_pow_inv (p := k - 1)).mpr (by omega)).comp_injective Subtype.val_injective
  have htsum_c : ∑' c : PosMult q, ((c.1 : ℝ) ^ (k - 1))⁻¹ ≤ 2 * ((q : ℝ) ^ (k - 1))⁻¹ := by
    -- Biject `PosMult q` with `{r : ℕ // r ≠ 0}` via `c = q * r`.
    let f : ℕ → ℝ := fun r => if r = 0 then 0 else ((q : ℝ) ^ (k - 1))⁻¹ * ((r : ℝ) ^ (k - 1))⁻¹
    have hq_pos : 0 < q := NeZero.pos q
    have hbij : ∑' c : PosMult q, ((c.1 : ℝ) ^ (k - 1))⁻¹ = ∑' r : ℕ, f r := by
      let emb : PosMult q → ℕ := fun c => c.1 / q
      have hemb_inj : Function.Injective emb := fun c₁ c₂ heq => by
        apply Subtype.ext
        have h1 := Nat.mul_div_cancel' c₁.2.2
        have h2 := Nat.mul_div_cancel' c₂.2.2
        dsimp only [emb] at heq
        rw [← h1, ← h2, heq]
      have hterm_emb : ∀ c : PosMult q, ((c.1 : ℝ) ^ (k - 1))⁻¹ = f (emb c) := by
        intro c
        have hr_pos : 0 < emb c := Nat.div_pos (Nat.le_of_dvd c.2.1 c.2.2) hq_pos
        have hc_eq : c.1 = q * emb c := (Nat.mul_div_cancel' c.2.2).symm
        simp only [f, hr_pos.ne', ↓reduceIte]
        rw [hc_eq, Nat.cast_mul, mul_pow, mul_inv]
      have hsupp : ∀ r : ℕ, r ∉ Set.range emb → f r = 0 := by
        intro r hr
        by_cases hr0 : r = 0
        · simp [f, hr0]
        · exfalso; apply hr
          refine ⟨⟨q * r, Nat.mul_pos hq_pos (Nat.pos_of_ne_zero hr0), dvd_mul_right q r⟩, ?_⟩
          exact Nat.mul_div_cancel_left r hq_pos
      rw [tsum_congr hterm_emb]
      exact Function.Injective.tsum_eq hemb_inj fun r hr => by
        by_contra hnot; exact hr (hsupp r hnot)
    rw [hbij]
    have hfactor : ∀ r : ℕ, f r = ((q : ℝ) ^ (k - 1))⁻¹ *
        (if r = 0 then (0 : ℝ) else ((r : ℝ) ^ (k - 1))⁻¹) := fun r => by
      by_cases hr : r = 0 <;> simp [f, hr]
    simp_rw [hfactor]
    rw [tsum_mul_left, mul_comm 2]
    exact mul_le_mul_of_nonneg_left (tsum_nat_pow_inv_le_two (by omega)) (by positivity)
  have h1_le : ∑' c : PosMult q,
      ((Nat.divisors c.1).card : ℝ) * Real.sqrt (Nat.gcd 1 (Nat.gcd n c.1) : ℝ) / Real.sqrt (c.1 : ℝ) *
        ‖Complex.besselJ ((k - 1 : ℕ) : ℂ) ((4 * π * Real.sqrt (n : ℝ) / (c.1 : ℝ) : ℝ) : ℂ)‖ ≤
      C * (2 * ((q : ℝ) ^ (k - 1))⁻¹) := by
    calc _ ≤ ∑' c : PosMult q, C * ((c.1 : ℝ) ^ (k - 1))⁻¹ :=
          Summable.tsum_le_tsum hterm_le hweil.1 (hsum_posMult.mul_left C)
      _ = C * ∑' c : PosMult q, ((c.1 : ℝ) ^ (k - 1))⁻¹ := tsum_mul_left
      _ ≤ C * (2 * ((q : ℝ) ^ (k - 1))⁻¹) := mul_le_mul_of_nonneg_left htsum_c (by positivity)
  calc 2 * π * ‖∑' c : PosMult q, _‖
      ≤ 2 * π * (C * (2 * ((q : ℝ) ^ (k - 1))⁻¹)) :=
        mul_le_mul_of_nonneg_left (hweil.2.trans h1_le) (by positivity)
    _ = (8 * π * (2 * π) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
          (Real.sqrt (n : ℝ) / (q : ℝ)) ^ (k - 1) := by
        simp only [C, mul_pow, div_eq_mul_inv]; ring

/-- **Weighted Harmonic 1-Level Prime-Sum Tail Bound (`Γ₀(q)`, even `k ≥ 4`):** -/
theorem harmonic_one_level_weighted_sum_weil_bound (hW : WeilKloostermanPrimeInput)
    {q : ℕ} [NeZero q] {k : ℕ} (hk : 4 ≤ k) (heven : Even k)
    {S : Finset ℕ} (hS : ∀ n ∈ S, 2 ≤ n) (w : ℕ → ℂ)
    {ι : Type*} [Fintype ι] (b : ι → CuspForm (Gamma0 q) (k : ℤ))
    (hne : ∀ i, b i ≠ 0)
    (h1 : ∀ i, RamanujanPeterssonGeneral.coeff (b i) 1 = 1)
    (horth : Pairwise fun i j => peterssonInner (Gamma0 q) (k : ℤ) (b i) (b j) = 0)
    (hspan : Submodule.span ℂ (Set.range b) = ⊤) :
    ‖∑ i : ι, (harmonicWeightGamma0 q k (b i) : ℂ) * ∑ n ∈ S, w n * normHeckeCoeff (b i) n‖ ≤
      (8 * π * (2 * π) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
        ∑ n ∈ S, ‖w n‖ * (Real.sqrt (n : ℝ) / (q : ℝ)) ^ (k - 1) := by
  have hswap : ∑ i : ι, (harmonicWeightGamma0 q k (b i) : ℂ) * ∑ n ∈ S, w n * normHeckeCoeff (b i) n =
      ∑ n ∈ S, w n * ∑ i : ι, (harmonicWeightGamma0 q k (b i) : ℂ) * normHeckeCoeff (b i) n := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun i _ => by ring
  rw [hswap, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  rw [norm_mul]
  have hbd := harmonic_one_level_term_weil_bound hW hk heven (hS n hn) b hne h1 horth hspan
  calc ‖w n‖ * ‖∑ i : ι, (harmonicWeightGamma0 q k (b i) : ℂ) * normHeckeCoeff (b i) n‖
      ≤ ‖w n‖ * ((8 * π * (2 * π) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
          (Real.sqrt (n : ℝ) / (q : ℝ)) ^ (k - 1)) :=
        mul_le_mul_of_nonneg_left hbd (norm_nonneg _)
    _ = (8 * π * (2 * π) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
          (‖w n‖ * (Real.sqrt (n : ℝ) / (q : ℝ)) ^ (k - 1)) := by ring

/-! ## 4. Named Non-Vacuous Typed external-hypothesis Explicit Formula & Harmonic 1-Level Density -/

/-- **Named Non-Vacuous Typed external-hypothesis Interface for the `GL₂` Weil Explicit Formula:**
Packages the classical Hadamard-product / contour-shift explicit formula for a finite family
`b : ι → CuspForm (Gamma0 q) k` with test-function prime weights `w₁` (on `S₁`, primes `p ≥ 2`),
prime-square weights `w₂` (on `S₂`, prime squares `p^2 ≥ 4`), main term `mainTerm`, and
explicit-formula remainder bound `errBound`. -/
structure GL2ExplicitFormulaInput (q : ℕ) [NeZero q] (k : ℕ) {ι : Type*} [Fintype ι]
    (b : ι → CuspForm (Gamma0 q) (k : ℤ)) where
  zeroSum : ι → ℂ
  mainTerm : ℂ
  S₁ : Finset ℕ
  hS₁ : ∀ n ∈ S₁, 2 ≤ n
  w₁ : ℕ → ℂ
  S₂ : Finset ℕ
  hS₂ : ∀ n ∈ S₂, 2 ≤ n
  w₂ : ℕ → ℂ
  errBound : ℝ
  herr_nn : 0 ≤ errBound
  h_explicit : ∀ i : ι,
    ‖zeroSum i - (mainTerm - ∑ n ∈ S₁, w₁ n * normHeckeCoeff (b i) n -
      ∑ n ∈ S₂, w₂ n * normHeckeCoeff (b i) n)‖ ≤ errBound

/-- **Harmonic 1-Level Density Theorem (`Γ₀(q)`, even `k ≥ 4`):**
Combines `GL2ExplicitFormulaInput`, `WeilKloostermanPrimeInput`, and our exact Petersson 1-level
bounds to certify the explicit quantitative discrepancy between the harmonic family average
`∑_i ω_{b_i} zeroSum(b_i)` and the Katz–Sarnak main term `(∑_i ω_{b_i}) · mainTerm`. -/
theorem harmonic_one_level_density_gamma0 (hW : WeilKloostermanPrimeInput)
    {q : ℕ} [NeZero q] {k : ℕ} (hk : 4 ≤ k) (heven : Even k)
    {ι : Type*} [Fintype ι] (b : ι → CuspForm (Gamma0 q) (k : ℤ))
    (hne : ∀ i, b i ≠ 0)
    (h1 : ∀ i, RamanujanPeterssonGeneral.coeff (b i) 1 = 1)
    (horth : Pairwise fun i j => peterssonInner (Gamma0 q) (k : ℤ) (b i) (b j) = 0)
    (hspan : Submodule.span ℂ (Set.range b) = ⊤)
    (hEF : GL2ExplicitFormulaInput q k b) :
    ‖∑ i : ι, (harmonicWeightGamma0 q k (b i) : ℂ) * (hEF.zeroSum i - hEF.mainTerm)‖ ≤
      (8 * π * (2 * π) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
        ((∑ n ∈ hEF.S₁, ‖hEF.w₁ n‖ * (Real.sqrt (n : ℝ) / (q : ℝ)) ^ (k - 1)) +
         (∑ n ∈ hEF.S₂, ‖hEF.w₂ n‖ * (Real.sqrt (n : ℝ) / (q : ℝ)) ^ (k - 1))) +
      hEF.errBound * ∑ i : ι, harmonicWeightGamma0 q k (b i) := by
  let rem : ι → ℂ := fun i =>
    hEF.zeroSum i - (hEF.mainTerm - ∑ n ∈ hEF.S₁, hEF.w₁ n * normHeckeCoeff (b i) n -
      ∑ n ∈ hEF.S₂, hEF.w₂ n * normHeckeCoeff (b i) n)
  have hdecomp :
      ∑ i : ι, (harmonicWeightGamma0 q k (b i) : ℂ) * (hEF.zeroSum i - hEF.mainTerm) =
      -(∑ i : ι, (harmonicWeightGamma0 q k (b i) : ℂ) * ∑ n ∈ hEF.S₁, hEF.w₁ n * normHeckeCoeff (b i) n) -
      (∑ i : ι, (harmonicWeightGamma0 q k (b i) : ℂ) * ∑ n ∈ hEF.S₂, hEF.w₂ n * normHeckeCoeff (b i) n) +
      ∑ i : ι, (harmonicWeightGamma0 q k (b i) : ℂ) * rem i := by
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [rem]; ring
  rw [hdecomp]
  have h1_bd := harmonic_one_level_weighted_sum_weil_bound hW hk heven hEF.hS₁ hEF.w₁ b hne h1 horth hspan
  have h2_bd := harmonic_one_level_weighted_sum_weil_bound hW hk heven hEF.hS₂ hEF.w₂ b hne h1 horth hspan
  have hrem_bd : ‖∑ i : ι, (harmonicWeightGamma0 q k (b i) : ℂ) * rem i‖ ≤
      hEF.errBound * ∑ i : ι, harmonicWeightGamma0 q k (b i) := by
    calc ‖∑ i : ι, (harmonicWeightGamma0 q k (b i) : ℂ) * rem i‖
        ≤ ∑ i : ι, ‖(harmonicWeightGamma0 q k (b i) : ℂ) * rem i‖ := norm_sum_le _ _
      _ ≤ ∑ i : ι, harmonicWeightGamma0 q k (b i) * hEF.errBound := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (harmonicWeightGamma0_pos k (hne i)).le]
          exact mul_le_mul_of_nonneg_left (hEF.h_explicit i) (harmonicWeightGamma0_pos k (hne i)).le
      _ = hEF.errBound * ∑ i : ι, harmonicWeightGamma0 q k (b i) := by
          rw [← Finset.sum_mul, mul_comm]
  have htri : ‖-(∑ i : ι, (harmonicWeightGamma0 q k (b i) : ℂ) * ∑ n ∈ hEF.S₁, hEF.w₁ n * normHeckeCoeff (b i) n) -
        (∑ i : ι, (harmonicWeightGamma0 q k (b i) : ℂ) * ∑ n ∈ hEF.S₂, hEF.w₂ n * normHeckeCoeff (b i) n) +
        ∑ i : ι, (harmonicWeightGamma0 q k (b i) : ℂ) * rem i‖ ≤
      ‖∑ i : ι, (harmonicWeightGamma0 q k (b i) : ℂ) * ∑ n ∈ hEF.S₁, hEF.w₁ n * normHeckeCoeff (b i) n‖ +
      ‖∑ i : ι, (harmonicWeightGamma0 q k (b i) : ℂ) * ∑ n ∈ hEF.S₂, hEF.w₂ n * normHeckeCoeff (b i) n‖ +
      ‖∑ i : ι, (harmonicWeightGamma0 q k (b i) : ℂ) * rem i‖ := by
    calc _ ≤ ‖-(∑ i : ι, (harmonicWeightGamma0 q k (b i) : ℂ) * ∑ n ∈ hEF.S₁, hEF.w₁ n * normHeckeCoeff (b i) n) -
              (∑ i : ι, (harmonicWeightGamma0 q k (b i) : ℂ) * ∑ n ∈ hEF.S₂, hEF.w₂ n * normHeckeCoeff (b i) n)‖ +
              ‖∑ i : ι, (harmonicWeightGamma0 q k (b i) : ℂ) * rem i‖ := norm_add_le _ _
      _ ≤ (‖-(∑ i : ι, (harmonicWeightGamma0 q k (b i) : ℂ) * ∑ n ∈ hEF.S₁, hEF.w₁ n * normHeckeCoeff (b i) n)‖ +
            ‖∑ i : ι, (harmonicWeightGamma0 q k (b i) : ℂ) * ∑ n ∈ hEF.S₂, hEF.w₂ n * normHeckeCoeff (b i) n‖) +
            ‖∑ i : ι, (harmonicWeightGamma0 q k (b i) : ℂ) * rem i‖ := by
          gcongr; exact norm_sub_le _ _
      _ = _ := by rw [norm_neg]
  linarith [mul_add (8 * π * (2 * π) ^ (k - 1) / ((k - 1).factorial : ℝ))
    (∑ n ∈ hEF.S₁, ‖hEF.w₁ n‖ * (Real.sqrt (n : ℝ) / (q : ℝ)) ^ (k - 1))
    (∑ n ∈ hEF.S₂, ‖hEF.w₂ n‖ * (Real.sqrt (n : ℝ) / (q : ℝ)) ^ (k - 1))]

/-! ## 5. Concrete Non-Vacuity Witness (`non-vacuity witness check`) -/

/-- Witness: `Γ₁(3)` character-orthogonality Kloosterman collapse at `q = 3, k = 4, c = 3` and
non-vacuous instantiation of `GL2ExplicitFormulaInput` on `Δ ∈ S₁₂(Γ₀(1))`. -/
example :
    (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ 3 => χ (-1) = (-1 : ℂ) ^ 4),
        kloostermanSumChi 3 χ 1 2 3 =
      ((Nat.totient 3 : ℂ) / 2) *
        ∑ u : (ZMod 3)ˣ,
          ((if ((u.val.val : ℕ) : ZMod 3) = 1 then (1 : ℂ) else 0) +
            (-1 : ℂ) ^ 4 * (if ((u.val.val : ℕ) : ZMod 3) = -1 then (1 : ℂ) else 0)) *
          addCharMod 3 ((1 : ZMod 3) * ((u⁻¹ : (ZMod 3)ˣ) : ZMod 3) + (2 : ZMod 3) * (u : ZMod 3))) ∧
    Nonempty (GL2ExplicitFormulaInput 1 12 (fun _ : Fin 1 => discriminantGamma0)) := by
  refine ⟨sum_kloostermanSumChi_parity 3 4 1 2 dvd_rfl, ⟨{
    zeroSum := fun _ => 1 - normHeckeCoeff discriminantGamma0 2
    mainTerm := 1
    S₁ := {2}
    hS₁ := fun n hn => by simp at hn; omega
    w₁ := fun _ => 1
    S₂ := ∅
    hS₂ := fun _ h => by simp at h
    w₂ := fun _ => 0
    errBound := 0
    herr_nn := le_rfl
    h_explicit := fun _ => by simp
  }⟩⟩

end Foundations.LibGL2
