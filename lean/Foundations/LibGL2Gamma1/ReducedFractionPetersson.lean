/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-GL2 Gamma1` :
1. Pure-Mathlib Atkin–Lehner–Li oldform vanishing (`atkin_lehner_li_primitive_no_oldforms`):
   for every primitive `χ mod q`, no nonzero oldform `B_d g` from any proper divisor `M ∣ q`
   (`d * M ∣ q`, `M < q`) can lie in `S_k(Γ₁(q), χ)`.
2. Orthogonal-basis Petersson trace formula & 1-level prime identity on `nebentypusSubmodule q k χ`
   (`k ≥ 3`, directly atop `LibGL2.PeterssonTrace.petersson_trace_nebentypus`).
3. Pure-Mathlib multi-divisor primitive-character orthogonality on `(ZMod q')ˣ`, exact zero-`τ(q')`-loss
   Parseval identity for `c_W(q', y)` (and its Track-2B `χ(m)` twisted form) feeding directly into
   `gamma1_reduced_fraction_parseval`, uniform dyadic-shell `ℓ²` bound
   `L₂(W, Q') ≤ 2 ∑_q |W(q)|²`, and exact reduced-fraction regrouping of the `q`-averaged primitive-`χ`
   Petersson Kloosterman–Bessel sum.
-/
import Foundations.LibGL2.DeshouillersIwaniec
import Foundations.LibGL2.HeckeNewforms
import Foundations.LibGL2Gamma1.Gamma1PolytopeAndParseval
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

set_option autoImplicit false

namespace Foundations.LibGL2Gamma1

open Complex Real Finset UpperHalfPlane ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open FormalMath.ModularForms Foundations.LibGL2
open scoped MatrixGroups Modular ModularForm BigOperators Classical ComplexConjugate InnerProductSpace

/-! ## 1. Pure-Mathlib Atkin–Lehner–Li Oldform Vanishing for Primitive `χ mod q` -/

/-- **Atkin–Lehner–Li Oldform Vanishing (`S_k^{old}(q, χ) = {0}` for Primitive `χ mod q`):** -/
theorem atkin_lehner_li_primitive_no_oldforms {d M q : ℕ} [NeZero M] [NeZero q]
    (hd : d ≠ 0) (hdiv : d * M ∣ q) (hMlt : M < q) {k : ℤ}
    {χM : DirichletCharacter ℂ M} {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive)
    (g : ℍ → ℂ)
    (hg : ∀ δ ∈ Gamma0 M, (g ∣[k] δ) = χM ((δ 1 1 : ℤ) : ZMod M) • g)
    (hBd : ∀ γ ∈ Gamma0 q,
      (degeneracyFun d hd k g ∣[k] γ) = χ ((γ 1 1 : ℤ) : ZMod q) • degeneracyFun d hd k g) :
    degeneracyFun d hd k g = 0 := by
  by_contra hne
  have hex : ∃ τ : ℍ, degeneracyFun d hd k g τ ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨τ₀, hτ₀⟩ := hex
  have hMq : M ∣ q := dvd_trans (dvd_mul_left M d) hdiv
  have hchar_eq : χ = DirichletCharacter.changeLevel hMq χM := by
    ext u
    let γ : SL(2, ℤ) := liftDiamondMatrix q u
    have hγ : γ ∈ Gamma0 q := liftDiamondMatrix_mem_gamma0 q u
    have hdetγ : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      have h := γ.2; rw [Matrix.det_fin_two] at h; exact h
    have hq_c : (q : ℤ) ∣ γ 1 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)
    have hdM_c : ((d * M : ℕ) : ℤ) ∣ γ 1 0 := dvd_trans (by exact_mod_cast hdiv) hq_c
    obtain ⟨c', hc'⟩ := dvd_trans (by exact_mod_cast dvd_mul_right d M : (d : ℤ) ∣ ((d * M : ℕ) : ℤ)) hdM_c
    have hM_c' : (M : ℤ) ∣ c' := by
      obtain ⟨t, ht⟩ := hdM_c
      refine ⟨t, ?_⟩
      have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast hd
      exact mul_left_cancel₀ hd0 (by push_cast at ht; linarith)
    let δ : SL(2, ℤ) := ⟨!![γ 0 0, (d : ℤ) * γ 0 1; c', γ 1 1], by
      rw [Matrix.det_fin_two_of]; linear_combination hdetγ + γ 0 1 * hc'⟩
    have hδ : δ ∈ Gamma0 M := by
      rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hM_c'
    have hGL : ((heckeMatInf d hd).map (Rat.castHom ℝ)) * (γ : GL (Fin 2) ℝ) =
        (δ : GL (Fin 2) ℝ) * ((heckeMatInf d hd).map (Rat.castHom ℝ)) := by
      have hval : ∀ (σ : SL(2, ℤ)) i j, ((σ : GL (Fin 2) ℝ).val) i j = (σ.1 i j : ℝ) := fun _ _ _ => rfl
      apply Units.ext; ext i j
      simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hval]
      fin_cases i <;> fin_cases j <;>
        simp [heckeMatInf, upperTriGL, δ] <;>
        exact_mod_cast (by linarith [hc'] : _)
    have hdet_γ : 0 < (γ : GL (Fin 2) ℝ).val.det := by
      have : ((γ : GL (Fin 2) ℝ).val).det = 1 :=
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).2
      linarith
    have hσ_γ : UpperHalfPlane.σ (γ : GL (Fin 2) ℝ) = ContinuousAlgEquiv.refl ℝ ℂ := by
      unfold UpperHalfPlane.σ; exact ite_eq_left_iff.mpr fun h => absurd hdet_γ h
    have hdet_mat : 0 < ((heckeMatInf d hd).map (Rat.castHom ℝ)).val.det := by
      have : (((heckeMatInf d hd).map (Rat.castHom ℝ)).val).det = (d : ℝ) := by
        rw [Matrix.det_fin_two]; simp [heckeMatInf, upperTriGL]
      have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
      linarith
    have hσ_mat : UpperHalfPlane.σ ((heckeMatInf d hd).map (Rat.castHom ℝ)) = ContinuousAlgEquiv.refl ℝ ℂ := by
      unfold UpperHalfPlane.σ; exact ite_eq_left_iff.mpr fun h => absurd hdet_mat h
    have hslash_M : (degeneracyFun d hd k g ∣[k] γ) =
        χM ((γ 1 1 : ℤ) : ZMod M) • degeneracyFun d hd k g := by
      change (degeneracyFun d hd k g) ∣[k] (γ : GL (Fin 2) ℝ) = _
      unfold degeneracyFun
      rw [ModularForm.smul_slash, hσ_γ, ContinuousAlgEquiv.refl_apply,
        ← SlashAction.slash_mul, hGL, SlashAction.slash_mul]
      have hδ11 : ((δ 1 1 : ℤ) : ZMod M) = ((γ 1 1 : ℤ) : ZMod M) := by simp [δ]
      have hgδ : (g ∣[k] (δ : GL (Fin 2) ℝ)) = χM ((γ 1 1 : ℤ) : ZMod M) • g := by
        rw [← hδ11]; exact hg δ hδ
      rw [hgδ, ModularForm.smul_slash, hσ_mat, ContinuousAlgEquiv.refl_apply, smul_comm]
    have h1 := congrFun ((hBd γ hγ).symm.trans hslash_M) τ₀
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    have hval_eq : χ ((γ 1 1 : ℤ) : ZMod q) = χM ((γ 1 1 : ℤ) : ZMod M) :=
      mul_right_cancel₀ hτ₀ h1
    have h11q : ((γ 1 1 : ℤ) : ZMod q) = u.val := liftDiamondMatrix_11 q u
    have h11M : ((γ 1 1 : ℤ) : ZMod M) = ZMod.castHom hMq (ZMod M) u.val := by
      have hcast : ZMod.castHom hMq (ZMod M) ((γ 1 1 : ℤ) : ZMod q) = ((γ 1 1 : ℤ) : ZMod M) := by simp
      rw [← hcast, h11q]
    calc χ u.val = χ ((γ 1 1 : ℤ) : ZMod q) := by rw [h11q]
      _ = χM ((γ 1 1 : ℤ) : ZMod M) := hval_eq
      _ = χM u.val.cast := by rw [h11M, ZMod.castHom_apply]
      _ = (DirichletCharacter.changeLevel hMq χM) u.val :=
          (DirichletCharacter.changeLevel_eq_cast_of_dvd χM hMq u).symm
  have hcond : χ.conductor ∣ M := by
    rw [hchar_eq, DirichletCharacter.conductor_changeLevel χM hMq]
    exact χM.conductor_dvd_level
  have hq_dvd_M : q ∣ M := by rwa [show χ.conductor = q from hprim] at hcond
  have hq_le_M : q ≤ M := Nat.le_of_dvd (NeZero.pos M) hq_dvd_M
  omega

/-! ## 2. Orthogonal-Basis Petersson Trace & 1-Level Prime Identity on `nebentypusSubmodule` -/

/-- Exact real harmonic Petersson weight on `S_k(Γ₁(q), χ)`. -/
noncomputable def harmonicWeightNebentypus (q : ℕ) [NeZero q] (k : ℕ)
    (χ : DirichletCharacter ℂ q) (f : nebentypusSubmodule q (k : ℤ) χ) : ℝ :=
  ((k - 2).factorial : ℝ) /
    ((4 * π) ^ (k - 1) * ((Gamma0 q).index : ℝ) * (peterssonInnerNorm (Gamma1 q) (k : ℤ) f.1 f.1).re)

lemma harmonicWeightNebentypus_pos {q : ℕ} [NeZero q] (k : ℕ)
    {χ : DirichletCharacter ℂ q} {f : nebentypusSubmodule q (k : ℤ) χ} (hf : f ≠ 0) :
    0 < harmonicWeightNebentypus q k χ f := by
  unfold harmonicWeightNebentypus
  have hfac : (0 : ℝ) < ((k - 2).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h4pi : (0 : ℝ) < (4 * π) ^ (k - 1) := by positivity
  have hidx : (0 : ℝ) < ((Gamma0 q).index : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
  have hf1 : f.1 ≠ 0 := fun h => hf (Subtype.ext h)
  have hnorm : 0 < (peterssonInnerNorm (Gamma1 q) (k : ℤ) f.1 f.1).re :=
    lt_of_le_of_ne (peterssonInnerNorm_self_re_nonneg f.1)
      (Ne.symm fun h0 => hf1 (peterssonInnerNorm_self_re_eq_zero f.1 h0))
  exact div_pos hfac (mul_pos (mul_pos h4pi hidx) hnorm)

/-- **Orthogonal-Basis Petersson Trace Formula on `nebentypusSubmodule q k χ` (`k ≥ 3`):** -/
theorem petersson_trace_nebentypus_orthogonal (q : ℕ) [NeZero q] {k : ℕ} (hk : 3 ≤ k)
    {χ : DirichletCharacter ℂ q} (hχ : χ (-1) = (-1 : ℂ) ^ k) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] (b : ι → nebentypusSubmodule q (k : ℤ) χ)
    (hne : ∀ i, b i ≠ 0)
    (horth : Pairwise fun i j => ⟪b i, b j⟫_ℂ = 0)
    (hspan : Submodule.span ℂ (Set.range b) = ⊤) :
    (((k - 2).factorial : ℂ) / (4 * π * (Real.sqrt ((m * n : ℕ) : ℝ) : ℂ)) ^ (k - 1)) *
        ((Gamma0 q).index : ℂ)⁻¹ *
        (∑ i : ι, conj (RamanujanPeterssonNebentypus.coeff (b i).1 m) *
          RamanujanPeterssonNebentypus.coeff (b i).1 n /
          ((peterssonInnerNorm (Gamma1 q) (k : ℤ) (b i).1 (b i).1).re : ℂ)) =
      (if m = n then (1 : ℂ) else 0) +
        2 * π * Complex.I ^ (-(k : ℤ)) *
          ∑' c : PosMult q,
            (kloostermanSumChi q χ (m : ℤ) (n : ℤ) c.1 / (c.1 : ℂ)) *
              Complex.besselJ ((k - 1 : ℕ) : ℂ)
                ((4 * π * Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ) : ℝ) : ℂ) := by
  have hnorm_pos : ∀ i : ι, 0 < ‖b i‖ := fun i => norm_pos_iff.mpr (hne i)
  let e : ι → nebentypusSubmodule q (k : ℤ) χ := fun i => ((‖b i‖ : ℂ)⁻¹) • b i
  have hon : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪((‖b i‖ : ℂ)⁻¹) • (b i).1, ((‖b j‖ : ℂ)⁻¹) • (b j).1⟫_ℂ = if i = j then 1 else 0
    rw [inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal]
    by_cases hij : i = j
    · subst hij
      have hsq : ⟪(b i).1, (b i).1⟫_ℂ = (‖b i‖ : ℂ) ^ 2 := by
        change ⟪b i, b i⟫_ℂ = _; rw [inner_self_eq_norm_sq_to_K]; simp
      have hn0 : (‖b i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hnorm_pos i).ne'
      rw [ite_eq_left rfl, hsq]; field_simp [hn0]
    · have h0 : ⟪(b i).1, (b j).1⟫_ℂ = 0 := horth hij
      rw [ite_eq_right hij, h0, mul_zero, mul_zero]
  have hspan_e : ⊤ ≤ Submodule.span ℂ (Set.range e) := by
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hb_eq : b i = (‖b i‖ : ℂ) • e i := by
      simp only [e, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hnorm_pos i).ne'), one_smul]
    rw [hb_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let ob : OrthonormalBasis ι ℂ (nebentypusSubmodule q (k : ℤ) χ) :=
    OrthonormalBasis.mkOfOrthogonalEqBot hon
      ((Submodule.eq_bot_iff _).mpr fun x hx => inner_self_eq_zero.mp (hx x (hspan_e trivial)))
  have htr := petersson_trace_nebentypus q hk hχ hm hn ob
  rw [← htr]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hob_i : ob i = e i := by simp [ob]
  have hsmul_m := map_smul (coeffGamma1LinearMap q (k : ℤ) m) ((‖b i‖ : ℂ)⁻¹) (b i).1
  have hsmul_n := map_smul (coeffGamma1LinearMap q (k : ℤ) n) ((‖b i‖ : ℂ)⁻¹) (b i).1
  have hsq_re : ((peterssonInnerNorm (Gamma1 q) (k : ℤ) (b i).1 (b i).1).re : ℂ) = (‖b i‖ : ℂ) ^ 2 := by
    have h1 : ⟪b i, b i⟫_ℂ = (‖b i‖ : ℂ) ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; simp
    have h2 : peterssonInnerNorm (Gamma1 q) (k : ℤ) (b i).1 (b i).1 = ⟪b i, b i⟫_ℂ := rfl
    have hre := congrArg Complex.re (h2.trans h1)
    have hreal : ((‖b i‖ : ℂ) ^ 2).re = ‖b i‖ ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hreal] at hre; rw [hre, Complex.ofReal_pow]
  rw [hsq_re, hob_i]
  change conj (RamanujanPeterssonNebentypus.coeff (b i).1 m) *
      RamanujanPeterssonNebentypus.coeff (b i).1 n / (‖b i‖ : ℂ) ^ 2 =
    conj (coeffGamma1LinearMap q (k : ℤ) m (((‖b i‖ : ℂ)⁻¹) • (b i).1)) *
      coeffGamma1LinearMap q (k : ℤ) n (((‖b i‖ : ℂ)⁻¹) • (b i).1)
  rw [hsmul_m, hsmul_n, smul_eq_mul, smul_eq_mul, map_mul, map_inv₀, Complex.conj_ofReal]
  change conj (RamanujanPeterssonNebentypus.coeff (b i).1 m) *
      RamanujanPeterssonNebentypus.coeff (b i).1 n / (‖b i‖ : ℂ) ^ 2 =
    ((‖b i‖ : ℂ)⁻¹ * conj (RamanujanPeterssonNebentypus.coeff (b i).1 m)) *
      ((‖b i‖ : ℂ)⁻¹ * RamanujanPeterssonNebentypus.coeff (b i).1 n)
  rw [div_eq_mul_inv, sq, mul_inv]; ring

/-- **Exact General Off-Diagonal Petersson Identity on `S_k(Γ₁(q), χ)` (`k ≥ 3`, `1 ≤ m`, `1 ≤ n`, `m ≠ n`):** -/
theorem petersson_offdiag_term_nebentypus (q : ℕ) [NeZero q] {k : ℕ} (hk : 3 ≤ k)
    {χ : DirichletCharacter ℂ q} (hχ : χ (-1) = (-1 : ℂ) ^ k) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hne_mn : m ≠ n) {ι : Type*} [Fintype ι] (b : ι → nebentypusSubmodule q (k : ℤ) χ)
    (hne : ∀ i, b i ≠ 0) (horth : Pairwise fun i j => ⟪b i, b j⟫_ℂ = 0)
    (hspan : Submodule.span ℂ (Set.range b) = ⊤) :
    ∑ i : ι, (harmonicWeightNebentypus q k χ (b i) : ℂ) *
        conj (normHeckeCoeffGamma1 (b i).1 m) * normHeckeCoeffGamma1 (b i).1 n =
      2 * π * Complex.I ^ (-(k : ℤ)) *
        ∑' c : PosMult q,
          (kloostermanSumChi q χ (m : ℤ) (n : ℤ) c.1 / (c.1 : ℂ)) *
            Complex.besselJ ((k - 1 : ℕ) : ℂ)
              ((4 * π * Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ) : ℝ) : ℂ) := by
  have htr := petersson_trace_nebentypus_orthogonal q hk hχ hm hn b hne horth hspan
  simp only [hne_mn, ↓reduceIte, zero_add] at htr
  rw [← htr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ne : m ≠ 0 := by omega
  have hn_ne : n ≠ 0 := by omega
  have hsqrt_pow : ((Real.sqrt ((m * n : ℕ) : ℝ) : ℂ)) ^ (k - 1) =
      (((m : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) * (((n : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) := by
    have hR : (Real.sqrt ((m * n : ℕ) : ℝ)) ^ (k - 1) =
        (m : ℝ) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ (((k : ℝ) - 1) / 2) := by
      rw [Nat.cast_mul, Real.sqrt_mul hm_pos.le, mul_pow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le, ← Real.rpow_mul hn_pos.le]
      congr 2 <;> (rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring)
    exact_mod_cast hR
  simp only [harmonicWeightNebentypus, normHeckeCoeffGamma1, hm_ne, hn_ne, ↓reduceIte, map_div₀,
    Complex.conj_ofReal, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_ofNat, Int.cast_natCast]
  rw [mul_pow (4 * (π : ℂ)) _, mul_pow (4 : ℂ) _, hsqrt_pow, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    div_eq_mul_inv, mul_inv]; ring

/-- **Exact Harmonic 1-Level Prime/Integer Identity on `S_k(Γ₁(q), χ)` (`k ≥ 3`, `n ≥ 2`):** -/
theorem petersson_one_level_term_nebentypus (q : ℕ) [NeZero q] {k : ℕ} (hk : 3 ≤ k)
    {χ : DirichletCharacter ℂ q} (hχ : χ (-1) = (-1 : ℂ) ^ k) {n : ℕ} (hn : 2 ≤ n)
    {ι : Type*} [Fintype ι] (b : ι → nebentypusSubmodule q (k : ℤ) χ)
    (hne : ∀ i, b i ≠ 0) (h1 : ∀ i, RamanujanPeterssonNebentypus.coeff (b i).1 1 = 1)
    (horth : Pairwise fun i j => ⟪b i, b j⟫_ℂ = 0) (hspan : Submodule.span ℂ (Set.range b) = ⊤) :
    ∑ i : ι, (harmonicWeightNebentypus q k χ (b i) : ℂ) * normHeckeCoeffGamma1 (b i).1 n =
      2 * π * Complex.I ^ (-(k : ℤ)) *
        ∑' c : PosMult q,
          (kloostermanSumChi q χ 1 (n : ℤ) c.1 / (c.1 : ℂ)) *
            Complex.besselJ ((k - 1 : ℕ) : ℂ) ((4 * π * Real.sqrt (n : ℝ) / (c.1 : ℝ) : ℝ) : ℂ) := by
  have h := petersson_offdiag_term_nebentypus q hk hχ (m := 1) le_rfl (n := n) (by omega) (by omega) b hne horth hspan
  have h1c : ∀ i, normHeckeCoeffGamma1 (b i).1 1 = 1 := fun i => by simp [normHeckeCoeffGamma1, h1 i]
  simpa only [h1c, map_one, mul_one, one_mul, Nat.cast_one] using h

/-! ## 3. Multi-Divisor Primitive-Character Orthogonality & Exact Zero-`τ(q')`-Loss Parseval -/

/-- Finset of primitive Dirichlet characters mod `q` with parity `χ(-1) = (-1)^k`. -/
noncomputable def primParityChars (q k : ℕ) : Finset (DirichletCharacter ℂ q) :=
  (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
    fun χ => χ.IsPrimitive ∧ χ (-1) = (-1 : ℂ) ^ k

/-- Count of primitive Dirichlet characters mod `q` with parity `χ(-1) = (-1)^k`: `φ^*_{par}(q, k)`. -/
noncomputable def primParityCount (q k : ℕ) : ℕ := (primParityChars q k).card

/-- Cardinality of `DirichletCharacter ℂ q` equals `q.totient` (for `q ≥ 1`). -/
lemma card_dirichletCharacter_eq_totient (q : ℕ) [NeZero q] :
    Fintype.card (DirichletCharacter ℂ q) = q.totient := by
  have h := DirichletCharacter.sum_characters_eq ℂ (1 : ZMod q)
  simp only [map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ↓reduceIte] at h
  exact Nat.cast_injective (R := ℂ) h

lemma primParityCount_le_totient (q k : ℕ) [NeZero q] : primParityCount q k ≤ q.totient :=
  (Finset.card_le_univ _).trans (le_of_eq (card_dirichletCharacter_eq_totient q))

/-- Index type of all `(q, χ)` pairs with `q ∈ Qset.filter (· ∣ q')` and `χ ∈ primParityChars q k`. -/
abbrev PrimDivChar (Qset : Finset ℕ) (q' k : ℕ) :=
  Σ q : {d : ℕ // d ∈ Qset.filter (fun q => q ∣ q')},
    {χ : DirichletCharacter ℂ q.1 // χ ∈ primParityChars q.1 k}

/-- The Dirichlet character mod `q'` induced by `p : PrimDivChar Qset q' k`. -/
noncomputable def inducedCharOfPrim {Qset : Finset ℕ} {q' k : ℕ}
    (p : PrimDivChar Qset q' k) : DirichletCharacter ℂ q' :=
  DirichletCharacter.changeLevel (Finset.mem_filter.mp p.1.2).2 p.2.1

/-- **Pure-Mathlib Conductor-Uniqueness Injectivity:**
Distinct primitive pairs `(q₁, χ₁) ≠ (q₂, χ₂)` with `q₁, q₂ ∣ q'` induce **distinct** characters
on `(ZMod q')ˣ`. -/
theorem inducedCharOfPrim_injective {Qset : Finset ℕ} {q' k : ℕ} [NeZero q'] :
    Function.Injective (inducedCharOfPrim (Qset := Qset) (q' := q') (k := k)) := by
  rintro ⟨⟨q₁, hQ₁⟩, ⟨χ₁, hχ₁⟩⟩ ⟨⟨q₂, hQ₂⟩, ⟨χ₂, hχ₂⟩⟩ heq
  have hprim₁ : χ₁.IsPrimitive := (Finset.mem_filter.mp hχ₁).2.1
  have hprim₂ : χ₂.IsPrimitive := (Finset.mem_filter.mp hχ₂).2.1
  have hcond : q₁ = q₂ := by
    have h := congrArg DirichletCharacter.conductor heq
    simp only [inducedCharOfPrim, DirichletCharacter.conductor_changeLevel] at h
    rwa [show χ₁.conductor = q₁ from hprim₁, show χ₂.conductor = q₂ from hprim₂] at h
  subst hcond
  have hχ : χ₁ = χ₂ := DirichletCharacter.changeLevel_injective (Finset.mem_filter.mp hQ₁).2 heq
  subst hχ
  rfl

/-- Evaluation of `conj (inducedCharOfPrim p y)` equals `conj (χ (y.val.val : ZMod q))`. -/
lemma conj_inducedCharOfPrim_apply {Qset : Finset ℕ} {q' k : ℕ} [NeZero q']
    (p : PrimDivChar Qset q' k) (y : (ZMod q')ˣ) :
    conj (inducedCharOfPrim p (y : ZMod q')) = conj (p.2.1 ((y.val.val : ℕ) : ZMod p.1.1)) := by
  congr 1
  unfold inducedCharOfPrim
  have hdvd : p.1.1 ∣ q' := (Finset.mem_filter.mp p.1.2).2
  rw [DirichletCharacter.changeLevel_eq_cast_of_dvd _ hdvd y]
  congr 1
  have hcast : ZMod.castHom hdvd (ZMod p.1.1) (y : ZMod q') = ((y.val.val : ℕ) : ZMod p.1.1) := by
    rw [← map_natCast (ZMod.castHom hdvd (ZMod p.1.1)), ZMod.natCast_zmod_val]
  rw [← hcast, ZMod.castHom_apply]

/-- **Pure-Mathlib Multi-Divisor Orthogonality on `(ZMod q')ˣ`:** -/
theorem inducedCharOfPrim_orthogonal {Qset : Finset ℕ} {q' k : ℕ} [NeZero q']
    (i j : PrimDivChar Qset q' k) :
    ∑ y : (ZMod q')ˣ,
        conj (inducedCharOfPrim i (y : ZMod q')) *
          conj (conj (inducedCharOfPrim j (y : ZMod q'))) =
      if i = j then (Fintype.card (ZMod q')ˣ : ℂ) else 0 := by
  have hrew : ∀ y : (ZMod q')ˣ,
      conj (inducedCharOfPrim i (y : ZMod q')) * conj (conj (inducedCharOfPrim j (y : ZMod q'))) =
        ((inducedCharOfPrim i)⁻¹ * inducedCharOfPrim j) (y : ZMod q') := fun y => by
    rw [RingHomCompTriple.comp_apply, RingHom.id_apply, MulChar.mul_apply,
      ← RCLike.star_def, MulChar.star_apply' (inducedCharOfPrim i)]
  simp_rw [hrew]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, inv_mul_cancel]
    calc ∑ y : (ZMod q')ˣ, (1 : DirichletCharacter ℂ q') (y : ZMod q')
        = ∑ _y : (ZMod q')ˣ, (1 : ℂ) := Finset.sum_congr rfl fun y _ => MulChar.one_apply y.isUnit
      _ = (Fintype.card (ZMod q')ˣ : ℂ) := by simp
  · simp only [hij, ↓reduceIte]
    have hne : (inducedCharOfPrim i)⁻¹ * inducedCharOfPrim j ≠ 1 := fun h1 =>
      hij (inducedCharOfPrim_injective (inv_mul_eq_one.mp h1))
    let ψ : DirichletCharacter ℂ q' := (inducedCharOfPrim i)⁻¹ * inducedCharOfPrim j
    have hsum_zmod : ∑ x : ZMod q', ψ x = 0 := MulChar.sum_eq_zero_of_ne_one hne
    have hsum_units : ∑ x : ZMod q', ψ x = ∑ y : (ZMod q')ˣ, ψ (y : ZMod q') := by
      have hfilt : ∑ x : ZMod q', ψ x = ∑ x ∈ Finset.univ.filter IsUnit, ψ x := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx => ψ.map_nonunit (by simpa using hx)
      rw [hfilt]; symm
      refine Finset.sum_bij (fun (y : (ZMod q')ˣ) _ => (y : ZMod q')) ?_ ?_ ?_ ?_
      · intro y _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.isUnit⟩
      · intro _ _ _ _ h; exact Units.ext h
      · intro x hx; obtain ⟨u, rfl⟩ := (Finset.mem_filter.mp hx).2; exact ⟨u, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [← hsum_units, hsum_zmod]

/-- Reduced-fraction coefficient `c_{W,m_pet,m_chi}(q', y)` (`m_pet = 1, m_chi = 1` gives Track 1;
`m_pet = m, m_chi = 1` gives Track 2A; `m_pet = m², m_chi = m` gives Track 2B):
`(e(m_pet · y⁻¹ / q') / q') ∑_{q ∈ Qset, q ∣ q'} W(q) ∑_{χ ∈ primParityChars q k} χ(m_chi) conj(χ(y))`. -/
noncomputable def reducedFractionCoeff (Qset : Finset ℕ) (k m_pet m_chi : ℕ) (W : ℕ → ℂ)
    {q' : ℕ} [NeZero q'] (y : (ZMod q')ˣ) : ℂ :=
  (addCharMod q' ((m_pet : ZMod q') * ((y⁻¹ : (ZMod q')ˣ) : ZMod q')) / (q' : ℂ)) *
    ∑ q ∈ Qset.filter (fun q => q ∣ q'), W q *
      ∑ χ ∈ primParityChars q k, χ (m_chi : ZMod q) * conj (χ ((y.val.val : ℕ) : ZMod q))

/-- **Exact Zero-`τ(q')`-Loss Multi-Divisor Parseval Identity (this paper Step 2 + General `(m_pet, m_chi)`):** -/
theorem gamma1_exact_multi_divisor_parseval (Qset : Finset ℕ) (k m_pet m_chi : ℕ) (W : ℕ → ℂ)
    {q' : ℕ} [NeZero q'] :
    (∑ y : (ZMod q')ˣ, ‖reducedFractionCoeff Qset k m_pet m_chi W y‖ ^ 2 =
      ((q'.totient : ℝ) / (q' : ℝ) ^ 2) *
        ∑ q ∈ Qset.filter (fun q => q ∣ q'), ‖W q‖ ^ 2 *
          ∑ χ ∈ primParityChars q k, ‖χ (m_chi : ZMod q)‖ ^ 2) ∧
    (∑ y : (ZMod q')ˣ, ‖reducedFractionCoeff Qset k m_pet m_chi W y‖ ^ 2 ≤
      ((q'.totient : ℝ) / (q' : ℝ) ^ 2) *
        ∑ q ∈ Qset.filter (fun q => q ∣ q'), ‖W q‖ ^ 2 * (primParityCount q k : ℝ)) ∧
    (m_chi = 1 → ∑ y : (ZMod q')ˣ, ‖reducedFractionCoeff Qset k m_pet m_chi W y‖ ^ 2 =
      ((q'.totient : ℝ) / (q' : ℝ) ^ 2) *
        ∑ q ∈ Qset.filter (fun q => q ∣ q'), ‖W q‖ ^ 2 * (primParityCount q k : ℝ)) := by
  let ψ : PrimDivChar Qset q' k → (ZMod q')ˣ → ℂ := fun p y => conj (inducedCharOfPrim p (y : ZMod q'))
  let w : PrimDivChar Qset q' k → ℂ := fun p => W p.1.1 * p.2.1 (m_chi : ZMod p.1.1)
  let u : (ZMod q')ˣ → ℂ := fun y => addCharMod q' ((m_pet : ZMod q') * ((y⁻¹ : (ZMod q')ˣ) : ZMod q'))
  have hparseval := (gamma1_reduced_fraction_parseval ψ w u
    (fun i j => inducedCharOfPrim_orthogonal i j)
    (fun y => norm_addCharMod q' _)).1
  have hsum_inner : ∀ y : (ZMod q')ˣ,
      ∑ p : PrimDivChar Qset q' k, w p * ψ p y =
        ∑ q ∈ Qset.filter (fun q => q ∣ q'), W q *
          ∑ χ ∈ primParityChars q k, χ (m_chi : ZMod q) * conj (χ ((y.val.val : ℕ) : ZMod q)) := fun y => by
    rw [Fintype.sum_sigma]
    have hq_step : ∀ q : {d : ℕ // d ∈ Qset.filter (fun q => q ∣ q')},
        (∑ χ : {χ : DirichletCharacter ℂ q.1 // χ ∈ primParityChars q.1 k},
            w ⟨q, χ⟩ * ψ ⟨q, χ⟩ y) =
          W q.1 * ∑ χ ∈ primParityChars q.1 k, χ (m_chi : ZMod q.1) * conj (χ ((y.val.val : ℕ) : ZMod q.1)) := fun q => by
      rw [Finset.mul_sum, ← Finset.sum_coe_sort (primParityChars q.1 k)
        (fun χ => W q.1 * (χ (m_chi : ZMod q.1) * conj (χ ((y.val.val : ℕ) : ZMod q.1))))]
      refine Finset.sum_congr rfl fun χ _ => ?_
      simp only [w, ψ, conj_inducedCharOfPrim_apply, mul_assoc]
    simp_rw [hq_step]
    exact Finset.sum_coe_sort (Qset.filter (fun q => q ∣ q'))
      (fun q => W q * ∑ χ ∈ primParityChars q k, χ (m_chi : ZMod q) * conj (χ ((y.val.val : ℕ) : ZMod q)))
  have hsum_w : ∑ p : PrimDivChar Qset q' k, ‖w p‖ ^ 2 =
      ∑ q ∈ Qset.filter (fun q => q ∣ q'), ‖W q‖ ^ 2 *
        ∑ χ ∈ primParityChars q k, ‖χ (m_chi : ZMod q)‖ ^ 2 := by
    rw [Fintype.sum_sigma]
    have hq_step : ∀ q : {d : ℕ // d ∈ Qset.filter (fun q => q ∣ q')},
        (∑ χ : {χ : DirichletCharacter ℂ q.1 // χ ∈ primParityChars q.1 k}, ‖w ⟨q, χ⟩‖ ^ 2) =
          ‖W q.1‖ ^ 2 * ∑ χ ∈ primParityChars q.1 k, ‖χ (m_chi : ZMod q.1)‖ ^ 2 := fun q => by
      rw [Finset.mul_sum, ← Finset.sum_coe_sort (primParityChars q.1 k) (fun χ => ‖W q.1‖ ^ 2 * ‖χ (m_chi : ZMod q.1)‖ ^ 2)]
      exact Finset.sum_congr rfl fun χ _ => by simp only [w, norm_mul, mul_pow]
    simp_rw [hq_step]
    exact Finset.sum_coe_sort (Qset.filter (fun q => q ∣ q'))
      (fun q => ‖W q‖ ^ 2 * ∑ χ ∈ primParityChars q k, ‖χ (m_chi : ZMod q)‖ ^ 2)
  have hEq : ∑ y : (ZMod q')ˣ, ‖reducedFractionCoeff Qset k m_pet m_chi W y‖ ^ 2 =
      ((q'.totient : ℝ) / (q' : ℝ) ^ 2) *
        ∑ q ∈ Qset.filter (fun q => q ∣ q'), ‖W q‖ ^ 2 *
          ∑ χ ∈ primParityChars q k, ‖χ (m_chi : ZMod q)‖ ^ 2 := by
    have hnorm : ∀ y : (ZMod q')ˣ,
        ‖reducedFractionCoeff Qset k m_pet m_chi W y‖ ^ 2 =
          ((q' : ℝ) ^ 2)⁻¹ * ‖u y * ∑ p : PrimDivChar Qset q' k, w p * ψ p y‖ ^ 2 := fun y => by
      unfold reducedFractionCoeff
      rw [← hsum_inner y, show (u y / (q' : ℂ)) * ∑ p : PrimDivChar Qset q' k, w p * ψ p y =
        ((q' : ℂ)⁻¹) * (u y * ∑ p : PrimDivChar Qset q' k, w p * ψ p y) by rw [div_eq_mul_inv]; ring,
        norm_mul, mul_pow, norm_inv, Complex.norm_natCast, inv_pow]
    simp_rw [hnorm]
    rw [← Finset.mul_sum, hparseval, hsum_w, ZMod.card_units_eq_totient, div_eq_mul_inv]
    ring
  refine ⟨hEq, ?_, ?_⟩
  · rw [hEq]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (by positivity)
    calc ∑ χ ∈ primParityChars q k, ‖χ (m_chi : ZMod q)‖ ^ 2
        ≤ ∑ _χ ∈ primParityChars q k, (1 : ℝ) := Finset.sum_le_sum fun χ _ => by
          have h1 : ‖χ (m_chi : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
          nlinarith [norm_nonneg (χ (m_chi : ZMod q))]
      _ = (primParityCount q k : ℝ) := by simp [primParityCount]
  · intro hm1; subst hm1; rw [hEq]
    congr 1; refine Finset.sum_congr rfl fun q _ => ?_
    congr 1
    calc ∑ χ ∈ primParityChars q k, ‖χ ((1 : ℕ) : ZMod q)‖ ^ 2
        = ∑ _χ ∈ primParityChars q k, (1 : ℝ) := Finset.sum_congr rfl fun χ _ => by simp
      _ = (primParityCount q k : ℝ) := by simp [primParityCount]

/-! ## 4. Uniform Dyadic-Shell `ℓ²` Bound `L₂(W, Q') ≤ 2 ∑_q |W(q)|²` -/

/-- Elementary divisor-free multiple bound: `∀ Q' ≥ 1, ∀ q ≥ 1, ∑_{q' ∈ [Q', 2Q'), q ∣ q'} (q / q') ≤ 2`. -/
lemma sum_div_multiples_dyadic_le_two {Q' q : ℕ} (hQ' : 1 ≤ Q') (hq : 1 ≤ q) :
    ∑ q' ∈ (Finset.Ico Q' (2 * Q')).filter (fun q' => q ∣ q'), (q : ℝ) / (q' : ℝ) ≤ 2 := by
  by_cases hbig : Q' ≤ q
  · -- At most 1 multiple of `q` lies in `[Q', 2Q')`, and each term is `≤ 1`.
    have hcard : ((Finset.Ico Q' (2 * Q')).filter (fun q' => q ∣ q')).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      have ⟨haI, ⟨ka, hka⟩⟩ := Finset.mem_filter.mp ha
      have ⟨hbI, ⟨kb, hkb⟩⟩ := Finset.mem_filter.mp hb
      rw [Finset.mem_Ico] at haI hbI
      have hka1 : ka = 1 := by nlinarith
      have hkb1 : kb = 1 := by nlinarith
      rw [hka, hkb, hka1, hkb1]
    calc ∑ q' ∈ (Finset.Ico Q' (2 * Q')).filter (fun q' => q ∣ q'), (q : ℝ) / (q' : ℝ)
        ≤ ∑ _q' ∈ (Finset.Ico Q' (2 * Q')).filter (fun q' => q ∣ q'), (1 : ℝ) := by
          refine Finset.sum_le_sum fun q' hq' => ?_
          have hq'I := (Finset.mem_Ico.mp (Finset.mem_filter.mp hq').1)
          have hq'pos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast (by omega : 0 < q')
          have hdvd := (Finset.mem_filter.mp hq').2
          have hle : q ≤ q' := Nat.le_of_dvd (by omega) hdvd
          exact (div_le_one hq'pos).mpr (by exact_mod_cast hle)
      _ = (((Finset.Ico Q' (2 * Q')).filter (fun q' => q ∣ q')).card : ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast hcard
      _ ≤ 2 := by norm_num
  · -- `q < Q'`: map `q' ↦ q' / q` injectively into `Ico (Q' / q) (2 * Q' / q + 1)` of size `≤ 2Q' / q`.
    have hcard : ((Finset.Ico Q' (2 * Q')).filter (fun q' => q ∣ q')).card ≤ Q' / q + 1 := by
      let S := (Finset.Ico Q' (2 * Q')).filter (fun q' => q ∣ q')
      let T := Finset.Ioc ((Q' - 1) / q) ((2 * Q' - 1) / q)
      have hinj : Set.InjOn (fun q' => q' / q) S := fun a ha b hb heq => by
        dsimp only at heq
        have da := (Finset.mem_filter.mp ha).2
        have db := (Finset.mem_filter.mp hb).2
        rw [← Nat.mul_div_cancel' da, ← Nat.mul_div_cancel' db, heq]
      have hmaps : ∀ q' ∈ S, q' / q ∈ T := fun q' hq' => by
        have ⟨h1, h2⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hq').1
        have hdvd := (Finset.mem_filter.mp hq').2
        refine Finset.mem_Ioc.mpr ⟨?_, Nat.div_le_div_right (by omega)⟩
        rw [Nat.div_lt_iff_lt_mul (by omega : 0 < q), Nat.div_mul_cancel hdvd]; omega
      have hle_T : S.card ≤ T.card :=
        (Finset.card_image_of_injOn hinj).symm.le.trans
          (Finset.card_le_card (Finset.image_subset_iff.mpr hmaps))
      have hT : T.card ≤ Q' / q + 1 := by
        simp only [T, Nat.card_Ioc]
        have hrem := Nat.div_add_mod (Q' - 1) q
        have hlt := Nat.mod_lt (Q' - 1) (by omega : 0 < q)
        have h2 : 2 * Q' - 1 < (2 * ((Q' - 1) / q) + 2) * q := by
          have hmul : (2 * ((Q' - 1) / q) + 2) * q = 2 * (q * ((Q' - 1) / q)) + 2 * q := by ring
          omega
        have hdiv : (2 * Q' - 1) / q ≤ 2 * ((Q' - 1) / q) + 1 :=
          Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega : 0 < q)).mpr h2)
        have hmono : (Q' - 1) / q ≤ Q' / q := Nat.div_le_div_right (by omega)
        omega
      exact hle_T.trans hT
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hQ'_pos : (0 : ℝ) < (Q' : ℝ) := by exact_mod_cast hQ'
    have hcard_R : (((Finset.Ico Q' (2 * Q')).filter (fun q' => q ∣ q')).card : ℝ) ≤ 2 * (Q' : ℝ) / (q : ℝ) := by
      have h1 : ((Q' / q : ℕ) : ℝ) ≤ (Q' : ℝ) / (q : ℝ) := by
        rw [le_div_iff₀ hq_pos]; exact_mod_cast Nat.div_mul_le_self Q' q
      have h2 : (1 : ℝ) ≤ (Q' : ℝ) / (q : ℝ) := (one_le_div hq_pos).mpr (by exact_mod_cast (by omega : q ≤ Q'))
      calc (((Finset.Ico Q' (2 * Q')).filter (fun q' => q ∣ q')).card : ℝ)
          ≤ ((Q' / q + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
        _ = ((Q' / q : ℕ) : ℝ) + 1 := by push_cast; rfl
        _ ≤ (Q' : ℝ) / (q : ℝ) + (Q' : ℝ) / (q : ℝ) := by linarith
        _ = 2 * (Q' : ℝ) / (q : ℝ) := by ring
    calc ∑ q' ∈ (Finset.Ico Q' (2 * Q')).filter (fun q' => q ∣ q'), (q : ℝ) / (q' : ℝ)
        ≤ ∑ _q' ∈ (Finset.Ico Q' (2 * Q')).filter (fun q' => q ∣ q'), (q : ℝ) / (Q' : ℝ) := by
          refine Finset.sum_le_sum fun q' hq' => ?_
          have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hq').1).1
          exact div_le_div_of_nonneg_left hq_pos.le hQ'_pos (by exact_mod_cast h1)
      _ = (((Finset.Ico Q' (2 * Q')).filter (fun q' => q ∣ q')).card : ℝ) * ((q : ℝ) / (Q' : ℝ)) := by
          simp
      _ ≤ (2 * (Q' : ℝ) / (q : ℝ)) * ((q : ℝ) / (Q' : ℝ)) := by gcongr
      _ = 2 := by field_simp [hq_pos.ne', hQ'_pos.ne']

/-- Per-modulus `ℓ²` mass of `reducedFractionCoeff`. -/
noncomputable def reducedFractionShellMass (Qset : Finset ℕ) (k m_pet m_chi : ℕ) (W : ℕ → ℂ) (q' : ℕ) : ℝ :=
  if hq' : q' = 0 then 0 else
    letI : NeZero q' := ⟨hq'⟩
    ∑ y : (ZMod q')ˣ, ‖reducedFractionCoeff Qset k m_pet m_chi W y‖ ^ 2

/-- **Uniform Dyadic-Shell `ℓ²` Bound (this paper Step 2 — Zero `τ(q')`, Zero `log Q'`, Constant `2`):** -/
theorem gamma1_dyadic_shell_l2_bound {Q' : ℕ} (hQ' : 1 ≤ Q')
    {Qset : Finset ℕ} (hQset : ∀ q ∈ Qset, 1 ≤ q) (k m_pet m_chi : ℕ) (W : ℕ → ℂ) :
    ∑ q' ∈ Finset.Ico Q' (2 * Q'), reducedFractionShellMass Qset k m_pet m_chi W q' ≤
      2 * ∑ q ∈ Qset, ‖W q‖ ^ 2 := by
  have hpt : ∀ q' ∈ Finset.Ico Q' (2 * Q'),
      reducedFractionShellMass Qset k m_pet m_chi W q' ≤
        ∑ q ∈ Qset.filter (fun q => q ∣ q'), ‖W q‖ ^ 2 * ((q : ℝ) / (q' : ℝ)) := by
    intro q' hq'
    have hq'0 : q' ≠ 0 := by have := (Finset.mem_Ico.mp hq').1; omega
    let _ : NeZero q' := ⟨hq'0⟩
    unfold reducedFractionShellMass
    rw [dite_eq_right hq'0]
    refine (gamma1_exact_multi_divisor_parseval Qset k m_pet m_chi W (q' := q')).2.1.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    have hq_pos : 1 ≤ q := hQset q (Finset.mem_filter.mp hq).1
    let _ : NeZero q := ⟨by omega⟩
    have hpc : (primParityCount q k : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast (primParityCount_le_totient q k).trans (Nat.totient_le q)
    have hphi : (q'.totient : ℝ) ≤ (q' : ℝ) := by exact_mod_cast Nat.totient_le q'
    have hstep := (gamma1_reduced_fraction_parseval (Y := Fin 1) (I := Fin 1)
      (fun _ _ => 1) (fun _ => 1) (fun _ => 1)
      (fun i j => by fin_cases i; fin_cases j; simp) (fun _ => by simp)).2.2
      (q' : ℝ) (q : ℝ) (q'.totient : ℝ) (primParityCount q k : ℝ)
      (by exact_mod_cast (by omega : 0 < q')) (Nat.cast_nonneg _) hphi (Nat.cast_nonneg _) hpc
    calc ((q'.totient : ℝ) / (q' : ℝ) ^ 2) * (‖W q‖ ^ 2 * (primParityCount q k : ℝ))
        = ‖W q‖ ^ 2 * (((q'.totient : ℝ) / (q' : ℝ) ^ 2) * (primParityCount q k : ℝ)) := by ring
      _ ≤ ‖W q‖ ^ 2 * ((q : ℝ) / (q' : ℝ)) := mul_le_mul_of_nonneg_left hstep (sq_nonneg _)
  calc ∑ q' ∈ Finset.Ico Q' (2 * Q'), reducedFractionShellMass Qset k m_pet m_chi W q'
      ≤ ∑ q' ∈ Finset.Ico Q' (2 * Q'),
          ∑ q ∈ Qset.filter (fun q => q ∣ q'), ‖W q‖ ^ 2 * ((q : ℝ) / (q' : ℝ)) :=
        Finset.sum_le_sum hpt
    _ = ∑ q' ∈ Finset.Ico Q' (2 * Q'), ∑ q ∈ Qset,
          if q ∣ q' then ‖W q‖ ^ 2 * ((q : ℝ) / (q' : ℝ)) else 0 :=
        Finset.sum_congr rfl fun q' _ => Finset.sum_filter _ _
    _ = ∑ q ∈ Qset, ∑ q' ∈ Finset.Ico Q' (2 * Q'),
          if q ∣ q' then ‖W q‖ ^ 2 * ((q : ℝ) / (q' : ℝ)) else 0 := Finset.sum_comm
    _ = ∑ q ∈ Qset, ‖W q‖ ^ 2 *
          ∑ q' ∈ (Finset.Ico Q' (2 * Q')).filter (fun q' => q ∣ q'), (q : ℝ) / (q' : ℝ) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← Finset.sum_filter, ← Finset.mul_sum]
    _ ≤ ∑ q ∈ Qset, ‖W q‖ ^ 2 * 2 :=
        Finset.sum_le_sum fun q hq =>
          mul_le_mul_of_nonneg_left (sum_div_multiples_dyadic_le_two hQ' (hQset q hq)) (sq_nonneg _)
    _ = 2 * ∑ q ∈ Qset, ‖W q‖ ^ 2 := by rw [← Finset.sum_mul, mul_comm]

/-! ## 5. Exact Reduced-Fraction Regrouping of the Petersson Kloosterman–Bessel Sum -/

/-- **Exact Reduced-Fraction Regrouping Identity (this paper Step 1 + General `(m_pet, m_chi)`):** -/
theorem gamma1_petersson_reduced_fraction_regroup_finset
    (Qset Cset S_P : Finset ℕ) (hC : ∀ q' ∈ Cset, q' ≠ 0) (k m_pet m_chi : ℕ)
    (W α : ℕ → ℂ) (F : ℕ → ℕ → ℂ) :
    ∑ q ∈ Qset, W q * ∑ χ ∈ primParityChars q k, χ (m_chi : ZMod q) *
        ∑ q' ∈ Cset.filter (fun q' => q ∣ q'),
          ∑ p ∈ S_P, α p * (kloostermanSumChi q χ (m_pet : ℤ) (p : ℤ) q' / (q' : ℂ)) * F q' p =
      ∑ q' ∈ Cset,
        if hq' : q' = 0 then (0 : ℂ) else
          letI : NeZero q' := ⟨hq'⟩
          ∑ y : (ZMod q')ˣ, reducedFractionCoeff Qset k m_pet m_chi W y *
            ∑ p ∈ S_P, α p * F q' p * addCharMod q' ((p : ZMod q') * (y : ZMod q')) := by
  have hLHS :
      ∑ q ∈ Qset, W q * ∑ χ ∈ primParityChars q k, χ (m_chi : ZMod q) *
          ∑ q' ∈ Cset.filter (fun q' => q ∣ q'),
            ∑ p ∈ S_P, α p * (kloostermanSumChi q χ (m_pet : ℤ) (p : ℤ) q' / (q' : ℂ)) * F q' p =
        ∑ q' ∈ Cset, ∑ q ∈ Qset.filter (fun q => q ∣ q'), W q *
          ∑ χ ∈ primParityChars q k, χ (m_chi : ZMod q) *
            ∑ p ∈ S_P, α p * (kloostermanSumChi q χ (m_pet : ℤ) (p : ℤ) q' / (q' : ℂ)) * F q' p := by
    have h1 : ∀ q ∈ Qset, W q * ∑ χ ∈ primParityChars q k, χ (m_chi : ZMod q) *
        ∑ q' ∈ Cset.filter (fun q' => q ∣ q'),
          ∑ p ∈ S_P, α p * (kloostermanSumChi q χ (m_pet : ℤ) (p : ℤ) q' / (q' : ℂ)) * F q' p =
        ∑ q' ∈ Cset, if q ∣ q' then W q * ∑ χ ∈ primParityChars q k, χ (m_chi : ZMod q) *
          ∑ p ∈ S_P, α p * (kloostermanSumChi q χ (m_pet : ℤ) (p : ℤ) q' / (q' : ℂ)) * F q' p else 0 := by
      intro q _
      rw [← Finset.sum_filter, Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun q' _ => (Finset.sum_filter _ _).symm
  rw [hLHS]
  refine Finset.sum_congr rfl fun q' hq' => ?_
  have hq'0 : q' ≠ 0 := hC q' hq'
  rw [dite_eq_right hq'0]
  let _ : NeZero q' := ⟨hq'0⟩
  have hkloos : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (p : ℕ),
      α p * (kloostermanSumChi q χ (m_pet : ℤ) (p : ℤ) q' / (q' : ℂ)) * F q' p =
        ∑ y : (ZMod q')ˣ,
          (addCharMod q' ((m_pet : ZMod q') * ((y⁻¹ : (ZMod q')ˣ) : ZMod q')) / (q' : ℂ)) *
            conj (χ ((y.val.val : ℕ) : ZMod q)) *
            (α p * F q' p * addCharMod q' ((p : ZMod q') * (y : ZMod q'))) := by
    intro q χ p
    rw [kloostermanSumChi_eq_sum q χ (m_pet : ℤ) (p : ℤ), Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hadd : addCharMod q' ((m_pet : ZMod q') * ((y⁻¹ : (ZMod q')ˣ) : ZMod q') + (p : ZMod q') * (y : ZMod q')) =
        addCharMod q' ((m_pet : ZMod q') * ((y⁻¹ : (ZMod q')ˣ) : ZMod q')) *
          addCharMod q' ((p : ZMod q') * (y : ZMod q')) := addCharMod_add _ _
    simp only [Int.cast_natCast, hadd]; ring
  let A : (ZMod q')ˣ → ℂ := fun y =>
    ∑ p ∈ S_P, α p * F q' p * addCharMod q' ((p : ZMod q') * (y : ZMod q'))
  calc ∑ q ∈ Qset.filter (fun q => q ∣ q'), W q *
        ∑ χ ∈ primParityChars q k, χ (m_chi : ZMod q) *
          ∑ p ∈ S_P, α p * (kloostermanSumChi q χ (m_pet : ℤ) (p : ℤ) q' / (q' : ℂ)) * F q' p
      = ∑ q ∈ Qset.filter (fun q => q ∣ q'), W q *
          ∑ χ ∈ primParityChars q k, χ (m_chi : ZMod q) *
            ∑ y : (ZMod q')ˣ,
              (addCharMod q' ((m_pet : ZMod q') * ((y⁻¹ : (ZMod q')ˣ) : ZMod q')) / (q' : ℂ)) *
                conj (χ ((y.val.val : ℕ) : ZMod q)) * A y := by
        refine Finset.sum_congr rfl fun q _ => congrArg (W q * ·) (Finset.sum_congr rfl fun χ _ => congrArg _ ?_)
        simp_rw [hkloos q χ]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ q ∈ Qset.filter (fun q => q ∣ q'), ∑ y : (ZMod q')ˣ,
          (W q * ∑ χ ∈ primParityChars q k, χ (m_chi : ZMod q) *
            ((addCharMod q' ((m_pet : ZMod q') * ((y⁻¹ : (ZMod q')ˣ) : ZMod q')) / (q' : ℂ)) *
              conj (χ ((y.val.val : ℕ) : ZMod q)))) * A y := by
        refine Finset.sum_congr rfl fun q _ => ?_
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun χ _ => by ring
    _ = ∑ y : (ZMod q')ˣ, reducedFractionCoeff Qset k m_pet m_chi W y * A y := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.sum_mul]; congr 1; unfold reducedFractionCoeff; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun χ _ => by ring

/-! ## 6. Concrete Non-Vacuity Witnesses -/

/-- **Witness 1 (Exact Multi-Divisor Parseval at composite `q' = 12`, `Qset = {3, 4, 12}`, `k = 4`, `m_pet = 1, m_chi = 1`):** -/
example :
    ∑ y : (ZMod 12)ˣ, ‖reducedFractionCoeff {3, 4, 12} 4 1 1 (fun _ => (1 : ℂ)) y‖ ^ 2 =
      ((Nat.totient 12 : ℝ) / (12 : ℝ) ^ 2) *
        ∑ q ∈ ({3, 4, 12} : Finset ℕ).filter (fun q => q ∣ 12),
          ‖(1 : ℂ)‖ ^ 2 * (primParityCount q 4 : ℝ) :=
  (gamma1_exact_multi_divisor_parseval {3, 4, 12} 4 1 1 (fun _ => (1 : ℂ)) (q' := 12)).2.2 rfl

/-- **Witness 2 (Uniform Dyadic-Shell `ℓ²` Bound `L₂(W, 4) ≤ 2 ∑_q |W(q)|²` on `Q' = 4`, `Qset = {3, 4, 5}`):** -/
example :
    ∑ q' ∈ Finset.Ico 4 8, reducedFractionShellMass {3, 4, 5} 2 1 1 (fun _ => (1 : ℂ)) q' ≤
      2 * ∑ _q ∈ ({3, 4, 5} : Finset ℕ), ‖(1 : ℂ)‖ ^ 2 :=
  gamma1_dyadic_shell_l2_bound (Q' := 4) (by omega) (Qset := {3, 4, 5}) (by decide) 2 1 1 (fun _ => (1 : ℂ))

end Foundations.LibGL2Gamma1
