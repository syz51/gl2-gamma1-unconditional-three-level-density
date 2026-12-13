/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-GL2` :
Exact `Gamma0 q \ Gamma0 (q / p)` trace-to-`U_p W_p` identity, ramified Steinberg eigenvalue
theorem `a_p(f) = -ε_p p^((k-2)/2)` / `λ_f(p) = -ε_p p^(-1/2)`, coprime & ramified
multiplicativity of normalized Hecke eigenvalues `λ_f(m n) = λ_f(m) λ_f(n)`, and full
compatibility with `RamanujanPeterssonDeligneInput` (`‖λ_f(p)‖ ≤ 2` for ALL primes `p`).
-/
import Foundations.LibGL2.AtkinLehner
import Mathlib.Data.Nat.Squarefree

set_option autoImplicit false

namespace Foundations.LibGL2

open Complex UpperHalfPlane ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open FormalMath.ModularForms
open scoped MatrixGroups ModularForm Real Pointwise ComplexConjugate

/-! ## 3. Trace-to-`U_p W_p` Identity & Ramified Steinberg Theorem (`p ∣ q`) -/

/-- The `p` non-trivial right coset reps `γ_b = [[x, x b + y], [q', q' b + p]] ∈ Gamma0 (q / p)`
satisfying `w_p * [[1, b], [0, p]] = (p • 1) * γ_b`. -/
private def steinbergCosetMat (q p : ℕ) (hcop : Nat.Coprime p (q / p)) (b : ℕ) : SL(2, ℤ) :=
  ⟨!![alX q p, alX q p * (b : ℤ) + alY q p; ((q / p : ℕ) : ℤ), ((q / p : ℕ) : ℤ) * (b : ℤ) + (p : ℤ)], by
    rw [Matrix.det_fin_two_of]; nlinarith [al_bezout hcop]⟩

private lemma steinbergCosetMat_mem_gamma0 (q p : ℕ) (hcop : Nat.Coprime p (q / p)) (b : ℕ) :
    steinbergCosetMat q p hcop b ∈ Gamma0 (q / p) := by
  rw [Gamma0_mem]
  change (((q / p : ℕ) : ℤ) : ZMod (q / p)) = 0
  rw [Int.cast_natCast, ZMod.natCast_self]

/-- Exact matrix factorization `w_p * β_b = (p • 1) * γ_b`. -/
private lemma atkinLehnerMat_mul_heckeMatB (q p : ℕ) (hp : p.Prime) (hdvd : p ∣ q)
    (hcop : Nat.Coprime p (q / p)) (b : ℕ) :
    ((atkinLehnerMat q p hp hdvd hcop).map (Rat.castHom ℝ)) *
      ((heckeMatB p hp.ne_zero b).map (Rat.castHom ℝ)) =
      (Units.mk0 (p : ℝ) (Nat.cast_ne_zero.mpr hp.ne_zero) • (1 : GL (Fin 2) ℝ)) *
        (steinbergCosetMat q p hcop b : GL (Fin 2) ℝ) := by
  have hqR : (q : ℝ) = (p : ℝ) * ((q / p : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
  have hval : ∀ (τ : SL(2, ℤ)) r s, ((τ : GL (Fin 2) ℝ).val) r s = (τ.1 r s : ℝ) :=
    fun _ _ _ => rfl
  apply Units.ext; ext i j
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hval]
  fin_cases i <;> fin_cases j <;>
    simp [atkinLehnerMat, heckeMatB, upperTriGL, steinbergCosetMat, -Int.natCast_ediv]
  · ring
  · exact hqR
  · rw [hqR]; ring

/-- **Trace-to-`U_p W_p` Identity:**
For prime `p ∣ q` with `Nat.Coprime p (q / p)`, the trace `Tr_{q/p}^q f := f + ∑_{b < p} f ∣[k] γ_b`
equals `f + p^(1 - k/2) • U_p (W_p f)` AND defines a cusp form in `CuspForm (Gamma0 (q / p)) k`
orthogonal to `f` when `f ∈ newSubspace q k`, forcing **`U_p (W_p f) = -p^(k/2 - 1) • f`**! -/
theorem steinberg_heckePrime_atkinLehner {q p : ℕ} [NeZero q] (k : ℤ)
    (hp : p.Prime) (hdvd : p ∣ q) (hcop : Nat.Coprime p (q / p))
    {f : CuspForm (Gamma0 q) k} (hf : f ∈ newSubspace q k) :
    heckePrimeOpGamma0 q k p hp (atkinLehnerOp q p k hp hdvd hcop f) =
      (-((p : ℝ) ^ ((k : ℝ) / 2 - 1) : ℝ) : ℂ) • f := by
  have hq'_pos : 0 < q / p := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hdvd) hp.pos
  have : NeZero (q / p) := ⟨hq'_pos.ne'⟩
  have hq_eq : p * (q / p) = q := Nat.mul_div_cancel' hdvd
  have hG0_le : Gamma0 q ≤ Gamma0 (q / p) := by
    intro γ hγ
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ ⊢
    exact dvd_trans (by exact_mod_cast Nat.div_dvd_of_dvd hdvd) hγ
  have hmap_le : (Gamma0 q : Subgroup (GL (Fin 2) ℝ)) ≤ (Gamma0 (q / p) : Subgroup (GL (Fin 2) ℝ)) :=
    Subgroup.map_mono hG0_le
  -- Step 1: Identify `CuspForm.trace (Gamma0 (q / p)) f` with `f + ∑_{b < p} f ∣[k] γ_b`.
  let 𝒢 : Subgroup (GL (Fin 2) ℝ) := (Gamma0 q : Subgroup (GL (Fin 2) ℝ))
  let ℋ : Subgroup (GL (Fin 2) ℝ) := (Gamma0 (q / p) : Subgroup (GL (Fin 2) ℝ))
  have hqZ : (q : ℤ) = (p : ℤ) * ((q / p : ℕ) : ℤ) := by exact_mod_cast hq_eq.symm
  have : 𝒢.IsFiniteRelIndex ℋ :=
    Subgroup.IsFiniteRelIndex.map (Matrix.SpecialLinearGroup.mapGL ℝ)
      (Subgroup.isFiniteRelIndex_of_finiteIndex (H := Gamma0 q) (K := Gamma0 (q / p)))
  let trF : CuspForm (Gamma0 (q / p)) k := CuspForm.trace ℋ f
  -- Explicit bijection `Option (Fin p) ≃ ℋ ⧸ (𝒢.subgroupOf ℋ)` via `none ↦ ⟦1⟧`, `some b ↦ ⟦γ_b⁻¹⟧`.
  let toCoset : Option (Fin p) → ℋ ⧸ (𝒢.subgroupOf ℋ)
    | none => Quotient.mk'' 1
    | some b => Quotient.mk'' ⟨((steinbergCosetMat q p hcop b.val)⁻¹ : GL (Fin 2) ℝ),
        ⟨(steinbergCosetMat q p hcop b.val)⁻¹, inv_mem (steinbergCosetMat_mem_gamma0 q p hcop b.val),
          by simp only [map_inv]; rfl⟩⟩
  have htoCoset_bij : Function.Bijective toCoset := by
    have : Fact p.Prime := ⟨hp⟩
    constructor
    · -- Injective
      intro x₁ x₂ heq
      cases x₁ with
      | none =>
        cases x₂ with
        | none => rfl
        | some b₂ =>
          exfalso
          have hmem : ((steinbergCosetMat q p hcop b₂.val)⁻¹ : GL (Fin 2) ℝ) ∈ 𝒢 := by
            have := QuotientGroup.eq.mp heq
            simpa [Subgroup.mem_subgroupOf] using this
          rcases hmem with ⟨γ, hγ, hγeq⟩
          have hγ' : γ = (steinbergCosetMat q p hcop b₂.val)⁻¹ :=
            sl_int_mapGL_injective (hγeq.trans (by simp only [map_inv]))
          rw [hγ', SetLike.mem_coe, Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ
          have h10 : ((steinbergCosetMat q p hcop b₂.val)⁻¹.1 1 0 : ℤ) = -((q / p : ℕ) : ℤ) := by
            rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
            rfl
          rw [h10, dvd_neg] at hγ
          have hqdvd : q ∣ q / p := Int.ofNat_dvd.mp hγ
          have hle : q ≤ q / p := Nat.le_of_dvd hq'_pos hqdvd
          have hlt : q / p < q := Nat.div_lt_self (Nat.pos_of_ne_zero (NeZero.ne q)) hp.one_lt
          omega
      | some b₁ =>
        cases x₂ with
        | none =>
          exfalso
          have hmem : ((steinbergCosetMat q p hcop b₁.val)⁻¹ : GL (Fin 2) ℝ) ∈ 𝒢 := by
            have := QuotientGroup.eq.mp heq.symm
            simpa [Subgroup.mem_subgroupOf] using this
          rcases hmem with ⟨γ, hγ, hγeq⟩
          have hγ' : γ = (steinbergCosetMat q p hcop b₁.val)⁻¹ :=
            sl_int_mapGL_injective (hγeq.trans (by simp only [map_inv]))
          rw [hγ', SetLike.mem_coe, Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ
          have h10 : ((steinbergCosetMat q p hcop b₁.val)⁻¹.1 1 0 : ℤ) = -((q / p : ℕ) : ℤ) := by
            rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
            rfl
          rw [h10, dvd_neg] at hγ
          have hqdvd : q ∣ q / p := Int.ofNat_dvd.mp hγ
          have hle : q ≤ q / p := Nat.le_of_dvd hq'_pos hqdvd
          have hlt : q / p < q := Nat.div_lt_self (Nat.pos_of_ne_zero (NeZero.ne q)) hp.one_lt
          omega
        | some b₂ =>
          congr 1; apply Fin.ext
          have hmem : ((steinbergCosetMat q p hcop b₁.val * (steinbergCosetMat q p hcop b₂.val)⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ) ∈ 𝒢 := by
            have := QuotientGroup.eq.mp heq
            simpa [Subgroup.mem_subgroupOf, map_mul, map_inv] using this
          rcases hmem with ⟨γ, hγ, hγeq⟩
          have hγ' : γ = steinbergCosetMat q p hcop b₁.val * (steinbergCosetMat q p hcop b₂.val)⁻¹ :=
            sl_int_mapGL_injective hγeq
          rw [hγ', SetLike.mem_coe, Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ
          have h10 : ((steinbergCosetMat q p hcop b₁.val * (steinbergCosetMat q p hcop b₂.val)⁻¹).1 1 0 : ℤ) =
              ((q / p : ℕ) : ℤ) * ((q / p : ℕ) : ℤ) * ((b₂.val : ℤ) - (b₁.val : ℤ)) := by
            change ((steinbergCosetMat q p hcop b₁.val).1 *
              ((steinbergCosetMat q p hcop b₂.val)⁻¹).1) 1 0 = _
            rw [Matrix.SpecialLinearGroup.SL2_inv_expl, Matrix.mul_apply, Fin.sum_univ_two]
            change ((q / p : ℕ) : ℤ) * (((q / p : ℕ) : ℤ) * (b₂.val : ℤ) + (p : ℤ)) +
              (((q / p : ℕ) : ℤ) * (b₁.val : ℤ) + (p : ℤ)) * (-((q / p : ℕ) : ℤ)) = _
            ring
          rw [h10] at hγ
          rw [hqZ, mul_assoc] at hγ
          have hpdvd : (p : ℤ) ∣ ((q / p : ℕ) : ℤ) * ((b₂.val : ℤ) - (b₁.val : ℤ)) := by
            have hq'0 : ((q / p : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hq'_pos.ne'
            obtain ⟨t, ht⟩ := hγ
            exact ⟨t, mul_left_cancel₀ hq'0 (by linarith)⟩
          have hcopZ : IsCoprime (p : ℤ) ((q / p : ℕ) : ℤ) := by exact_mod_cast hcop
          have hp_diff : (p : ℤ) ∣ (b₂.val : ℤ) - (b₁.val : ℤ) := hcopZ.dvd_of_dvd_mul_left hpdvd
          have hmod0 : (((b₂.val : ℤ) - (b₁.val : ℤ) : ℤ) : ZMod p) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hp_diff
          simp only [Int.cast_sub, Int.cast_natCast] at hmod0
          have hmod : (b₂.val : ZMod p) = (b₁.val : ZMod p) := sub_eq_zero.mp hmod0
          have hv := congrArg ZMod.val hmod
          rw [ZMod.val_natCast_of_lt b₂.isLt, ZMod.val_natCast_of_lt b₁.isLt] at hv
          exact hv.symm
    · -- Surjective
      intro c
      induction c using Quotient.inductionOn with
      | h g =>
        rcases g with ⟨g, ⟨δ, hδ, rfl⟩⟩
        have hq'c : ((q / p : ℕ) : ℤ) ∣ δ 1 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hδ)
        obtain ⟨c', hc'⟩ := hq'c
        by_cases hpc' : (p : ℤ) ∣ c'
        · refine ⟨none, QuotientGroup.eq.mpr ?_⟩
          simp only [Subgroup.mem_subgroupOf, inv_one, one_mul]
          refine ⟨δ, ?_, rfl⟩
          rw [SetLike.mem_coe, Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
          obtain ⟨t, ht⟩ := hpc'
          exact ⟨t, by rw [hc', ht, hqZ]; ring⟩
        · have hc'_ne : (c' : ZMod p) ≠ 0 := by
            intro h0; exact hpc' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
          have hq'_ne : (((q / p : ℕ) : ℤ) : ZMod p) ≠ 0 := by
            intro h0
            have hd : p ∣ q / p := Int.ofNat_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
            exact (hp.coprime_iff_not_dvd.mp hcop) hd
          set r : ZMod p := -((δ 0 0 : ℤ) : ZMod p) / ((((q / p : ℕ) : ℤ) : ZMod p) * (c' : ZMod p))
          refine ⟨some ⟨r.val, r.val_lt⟩, QuotientGroup.eq.mpr ?_⟩
          simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, inv_inv]
          refine ⟨steinbergCosetMat q p hcop r.val * δ, ?_, by simp only [map_mul]; rfl⟩
          rw [SetLike.mem_coe, Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
          have h10 : ((steinbergCosetMat q p hcop r.val * δ).1 1 0 : ℤ) =
              ((q / p : ℕ) : ℤ) * (δ 0 0 + (((q / p : ℕ) : ℤ) * (r.val : ℤ) + (p : ℤ)) * c') := by
            change ((steinbergCosetMat q p hcop r.val).1 * δ.1) 1 0 = _
            rw [Matrix.mul_apply, Fin.sum_univ_two]
            change ((q / p : ℕ) : ℤ) * δ 0 0 + (((q / p : ℕ) : ℤ) * (r.val : ℤ) + (p : ℤ)) * δ 1 0 = _
            rw [hc']; ring
          rw [h10]
          have hpdvd : (p : ℤ) ∣ δ 0 0 + (((q / p : ℕ) : ℤ) * (r.val : ℤ) + (p : ℤ)) * c' := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            have hq'_ne' : ((q / p : ℕ) : ZMod p) ≠ 0 := by
              intro h0; exact (hp.coprime_iff_not_dvd.mp hcop) ((ZMod.natCast_eq_zero_iff _ _).mp h0)
            simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
              ZMod.natCast_self, add_zero, r]
            field_simp [hq'_ne', hc'_ne]; ring
          obtain ⟨t, ht⟩ := hpdvd
          exact ⟨t, by rw [ht, hqZ]; ring⟩
  -- Step 2: Evaluate `trF = f + ∑_{b < p} f ∣ γ_b = f + p^(1 - k/2) U_p (W_p f)` pointwise!
  have htr_sum : ∀ τ : ℍ, trF τ = f τ + ∑ b ∈ Finset.range p,
      ((f : ℍ → ℂ) ∣[k] (steinbergCosetMat q p hcop b : GL (Fin 2) ℝ)) τ := fun τ => by
    let : Fintype (ℋ ⧸ (𝒢.subgroupOf ℋ)) := Fintype.ofFinite _
    have heq_fintype : trF τ = ∑ x : Option (Fin p), SlashInvariantForm.quotientFunc f (toCoset x) τ := by
      change (∑ c : ℋ ⧸ (𝒢.subgroupOf ℋ), SlashInvariantForm.quotientFunc f c) τ = _
      rw [Finset.sum_apply]
      exact (Equiv.ofBijective toCoset htoCoset_bij).sum_comp
        (fun c => SlashInvariantForm.quotientFunc f c τ) |>.symm
    rw [heq_fintype, Fintype.sum_option]
    congr 1
    · simp [toCoset, SlashInvariantForm.quotientFunc_mk]
    · rw [← Fin.sum_univ_eq_sum_range
        (fun b => ((f : ℍ → ℂ) ∣[k] (steinbergCosetMat q p hcop b : GL (Fin 2) ℝ)) τ)]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [toCoset, SlashInvariantForm.quotientFunc_mk]
  have htr_eq : ∀ τ : ℍ, trF τ =
      f τ + frickeScale p k * (heckePrimeOpGamma0 q k p hp (atkinLehnerOp q p k hp hdvd hcop f)) τ := by
    intro τ
    rw [htr_sum τ]
    congr 1
    -- Evaluate `U_p (W_p f)` using `p ∣ q` (`(1 : DirichletCharacter ℂ q) p = 0`) and `w_p * β_b = p * γ_b`!
    have hnonunit : ¬ IsUnit (p : ZMod q) := by
      rw [ZMod.isUnit_iff_coprime]; intro hc
      exact hp.not_dvd_one (hc.dvd_of_dvd_mul_left (dvd_mul_of_dvd_left hdvd 1))
    have hchi0 : (1 : DirichletCharacter ℂ q) (p : ZMod q) = 0 := MulChar.map_nonunit _ hnonunit
    have hdet_b : ∀ b : ℕ, 0 < ((heckeMatB p hp.ne_zero b).map (Rat.castHom ℝ)).val.det := fun b => by
      rw [← Matrix.GeneralLinearGroup.val_det_apply, map_ratCast_det]; exact heckeMatB_det_pos p hp.ne_zero b
    have hσ_b : ∀ b : ℕ, UpperHalfPlane.σ ((heckeMatB p hp.ne_zero b).map (Rat.castHom ℝ)) =
        ContinuousAlgEquiv.refl ℝ ℂ := fun b => by
      unfold UpperHalfPlane.σ; exact ite_eq_left_iff.mpr fun h => absurd (hdet_b b) h
    have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hUpWp : (heckePrimeOpGamma0 q k p hp (atkinLehnerOp q p k hp hdvd hcop f)) τ =
        (∑ b ∈ Finset.range p,
          ((frickeScale p k • ((f : ℍ → ℂ) ∣[k] ((atkinLehnerMat q p hp hdvd hcop).map (Rat.castHom ℝ)))) ∣[k]
            ((heckeMatB p hp.ne_zero b).map (Rat.castHom ℝ))) τ) := by
      change (heckePrimeFun q k 1 p hp (atkinLehnerOp q p k hp hdvd hcop f)) τ = _
      simp only [heckePrimeFun, hchi0, zero_smul, add_zero, Finset.sum_apply]
      rfl
    rw [hUpWp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ModularForm.smul_slash, hσ_b b, ContinuousAlgEquiv.refl_apply, Pi.smul_apply, smul_eq_mul,
      ← mul_assoc, frickeScale_sq hp.ne_zero k, ← SlashAction.slash_mul,
      atkinLehnerMat_mul_heckeMatB q p hp hdvd hcop b, SlashAction.slash_mul,
      slash_scalar_pos hppos]
    have hdet_γb : 0 < (steinbergCosetMat q p hcop b : GL (Fin 2) ℝ).val.det := by
      have : ((steinbergCosetMat q p hcop b : GL (Fin 2) ℝ).val).det = 1 :=
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (steinbergCosetMat q p hcop b)).2
      linarith
    have hσ_γb : UpperHalfPlane.σ (steinbergCosetMat q p hcop b : GL (Fin 2) ℝ) =
        ContinuousAlgEquiv.refl ℝ ℂ := by
      unfold UpperHalfPlane.σ; exact ite_eq_left_iff.mpr fun h => absurd hdet_γb h
    rw [ModularForm.smul_slash, hσ_γb, ContinuousAlgEquiv.refl_apply, Pi.smul_apply, smul_eq_mul,
      ← mul_assoc, ← zpow_add₀ (Complex.ofReal_ne_zero.mpr hppos.ne')]
    have hexp : (2 - k) + (k - 2) = 0 := by ring
    rw [hexp, zpow_zero, one_mul]
  -- Step 3: Prove `trF = 0` by showing `⟨trF, trF⟩_norm = (p + 1) ⟨f, B₁ trF⟩_norm = 0`!
  have htr_zero : trF = 0 := by
    suffices hinner : peterssonInnerNorm (Gamma0 (q / p)) k trF trF = 0 by
      exact (inner_self_eq_zero (𝕜 := ℂ) (x := trF)).mp hinner
    -- Restrict to `H = Gamma q` (normal in `SL(2, ℤ)` and `≤ Gamma0 q ≤ Gamma0 (q / p)`).
    let H : Subgroup SL(2, ℤ) := CongruenceSubgroup.Gamma q
    have hH_le_q : H ≤ Gamma0 q := fun γ hγ => by
      have hmem := CongruenceSubgroup.Gamma_mem.mp hγ
      rw [Gamma0_mem]; exact hmem.2.2.1
    have hH_le_q' : H ≤ Gamma0 (q / p) := hH_le_q.trans hG0_le
    rw [← peterssonInnerNorm_restrict hH_le_q']
    let mkR_f : CuspForm (H : Subgroup (GL (Fin 2) ℝ)) k :=
      CuspForm.restrict (Subgroup.map_mono hH_le_q) f
    let mkR_tr : CuspForm (H : Subgroup (GL (Fin 2) ℝ)) k :=
      CuspForm.restrict (Subgroup.map_mono hH_le_q') trF
    let mkS : ℕ → CuspForm (H : Subgroup (GL (Fin 2) ℝ)) k := fun b =>
      CuspForm.restrict (Subgroup.map_mono (by
        intro γ hγ
        rw [CongruenceSubgroup.mem_conjGL, mapGL_rat_map_real]
        refine ⟨steinbergCosetMat q p hcop b * γ * (steinbergCosetMat q p hcop b)⁻¹,
          hH_le_q ((CongruenceSubgroup.Gamma_normal q).conj_mem γ hγ (steinbergCosetMat q p hcop b)), ?_⟩
        simp only [map_mul, map_inv]))
        (cuspFormSlashConjGL (Matrix.SpecialLinearGroup.mapGL ℚ (steinbergCosetMat q p hcop b)) f)
    have hterm_eq : ∀ b : ℕ, peterssonInnerNorm H k (mkS b) mkR_tr =
        peterssonInnerNorm H k mkR_f mkR_tr := by
      intro b
      let δℚ : GL (Fin 2) ℚ := Matrix.SpecialLinearGroup.mapGL ℚ (steinbergCosetMat q p hcop b)⁻¹
      have hdet_δ : 0 < (δℚ.det.val : ℝ) := by simp [δℚ]
      have hmap_δ : δℚ.map (Rat.castHom ℝ) = ((steinbergCosetMat q p hcop b : GL (Fin 2) ℝ))⁻¹ := by
        rw [mapGL_rat_map_real]; simp only [map_inv]
      have hmap_δ' : δℚ.map (Rat.castHom ℝ) =
          Matrix.SpecialLinearGroup.mapGL ℝ (steinbergCosetMat q p hcop b)⁻¹ :=
        mapGL_rat_map_real (steinbergCosetMat q p hcop b)⁻¹
      have hH_conj : H ≤ conjGL H (δℚ.map (Rat.castHom ℝ)) := by
        intro γ hγ
        rw [CongruenceSubgroup.mem_conjGL, hmap_δ]
        refine ⟨(steinbergCosetMat q p hcop b)⁻¹ * γ * steinbergCosetMat q p hcop b,
          by simpa only [inv_inv] using
            (CongruenceSubgroup.Gamma_normal q).conj_mem γ hγ (steinbergCosetMat q p hcop b)⁻¹, ?_⟩
        simp only [map_mul, map_inv]; group
      have hstep := peterssonInnerNorm_slash_GLPos δℚ hdet_δ (Γ := H) (mkS b) mkR_tr
      have hdet1 : (((δℚ.det.val : ℝ) : ℂ) ^ (k - 2)) = 1 := by simp [δℚ]
      rw [hdet1, one_mul] at hstep
      rw [← hstep, ← peterssonInnerNorm_restrict hH_conj]
      refine peterssonInnerNorm_congr (fun τ => ?_) (fun τ => ?_)
      · rw [CuspForm.coe_restrict, cuspFormSlashConjGL_coe, CuspForm.coe_restrict,
          cuspFormSlashConjGL_coe, ← SlashAction.slash_mul, mapGL_rat_map_real, hmap_δ,
          mul_inv_cancel, SlashAction.slash_one]
        rfl
      · rw [CuspForm.coe_restrict, cuspFormSlashConjGL_coe, CuspForm.coe_restrict, hmap_δ']
        exact congrFun (trF.slash_action_eq' _
          ⟨(steinbergCosetMat q p hcop b)⁻¹, inv_mem (steinbergCosetMat_mem_gamma0 q p hcop b), rfl⟩) τ
    have hsplit : ∀ τ : ℍ, mkR_tr τ = (mkR_f + ∑ b ∈ Finset.range p, mkS b) τ := by
      intro τ
      have hsum_eval : ∀ (s : Finset ℕ) (F : ℕ → CuspForm (H : Subgroup (GL (Fin 2) ℝ)) k),
          (∑ b ∈ s, F b : CuspForm (H : Subgroup (GL (Fin 2) ℝ)) k) τ = ∑ b ∈ s, (F b) τ := by
        intro s F
        induction s using Finset.cons_induction with
        | empty => rfl
        | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, FunLike.coe_add, Pi.add_apply, ih]
      rw [CuspForm.coe_restrict, htr_sum τ, FunLike.coe_add, Pi.add_apply, CuspForm.coe_restrict,
        hsum_eval]
      congr 1
    have hsum_inner : ∀ s : Finset ℕ,
        peterssonInnerNorm H k (∑ b ∈ s, mkS b) mkR_tr =
          ∑ b ∈ s, peterssonInnerNorm H k (mkS b) mkR_tr := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp [peterssonInnerNorm_zero_left]
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, peterssonInnerNorm_add_left, ih]
    change peterssonInnerNorm H k mkR_tr mkR_tr = 0
    rw [peterssonInnerNorm_congr hsplit (fun _ => rfl), peterssonInnerNorm_add_left, hsum_inner]
    simp_rw [hterm_eq]
    -- Now `⟨mkR_f, mkR_tr⟩ = ⟨f, B_1 trF⟩ = 0` because `f ∈ newSubspace q k` and `B_1 trF ∈ oldSubspace q k`!
    have hdiv1 : 1 * (q / p) ∣ q := by rw [one_mul]; exact Nat.div_dvd_of_dvd hdvd
    have hB1_mem : degeneracyMap 1 (q / p) q k one_ne_zero hdiv1 trF ∈ oldSubspace q k :=
      degeneracyMap_mem_oldSubspace (Nat.div_lt_self (Nat.pos_of_ne_zero (NeZero.ne q)) hp.one_lt)
        one_ne_zero hdiv1 trF
    have horth : peterssonInnerNorm (Gamma0 q) k (degeneracyMap 1 (q / p) q k one_ne_zero hdiv1 trF) f = 0 :=
      (Submodule.mem_orthogonal (oldSubspace q k) f).mp hf _ hB1_mem
    have hzero : peterssonInnerNorm H k mkR_f mkR_tr = 0 := by
      have hconj := congrArg conj horth
      simp only [map_zero, peterssonInnerNorm_conj_symm] at hconj
      rw [← peterssonInnerNorm_restrict hH_le_q] at hconj
      have hEq : peterssonInnerNorm H k mkR_f mkR_tr =
          peterssonInnerNorm H k (CuspForm.restrict (Subgroup.map_mono hH_le_q) f)
            (CuspForm.restrict (Subgroup.map_mono hH_le_q)
              (degeneracyMap 1 (q / p) q k one_ne_zero hdiv1 trF)) :=
        peterssonInnerNorm_congr (fun _ => rfl) fun τ => by
          rw [CuspForm.coe_restrict, CuspForm.coe_restrict]
          exact (degeneracyMap_one_apply hdiv1 trF τ).symm
      rw [hEq, hconj]
    simp [hzero]
  -- Step 4: Solve `f + p^(1 - k/2) U_p (W_p f) = 0` for `U_p (W_p f)`!
  have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hinv : ((p : ℝ) ^ ((k : ℝ) / 2 - 1) : ℝ) * ((p : ℝ) ^ (1 - (k : ℝ) / 2) : ℝ) = 1 := by
    rw [← Real.rpow_add hppos]
    have : ((k : ℝ) / 2 - 1) + (1 - (k : ℝ) / 2) = 0 := by ring
    rw [this, Real.rpow_zero]
  ext τ
  have h0 := htr_eq τ
  rw [htr_zero] at h0
  change (0 : ℂ) = f τ + frickeScale p k *
    (heckePrimeOpGamma0 q k p hp (atkinLehnerOp q p k hp hdvd hcop f)) τ at h0
  change (heckePrimeOpGamma0 q k p hp (atkinLehnerOp q p k hp hdvd hcop f)) τ =
    (-((p : ℝ) ^ ((k : ℝ) / 2 - 1) : ℝ) : ℂ) * f τ
  have hmul := congrArg (fun z : ℂ => (((p : ℝ) ^ ((k : ℝ) / 2 - 1) : ℝ) : ℂ) * z) h0
  simp only [mul_zero, mul_add] at hmul
  have hprod : (((p : ℝ) ^ ((k : ℝ) / 2 - 1) : ℝ) : ℂ) * frickeScale p k = 1 := by
    unfold frickeScale; rw [← Complex.ofReal_mul, hinv, Complex.ofReal_one]
  rw [← mul_assoc, hprod, one_mul] at hmul
  have hneg : (heckePrimeOpGamma0 q k p hp (atkinLehnerOp q p k hp hdvd hcop f)) τ =
      -((((p : ℝ) ^ ((k : ℝ) / 2 - 1) : ℝ) : ℂ) * f τ) :=
    eq_neg_of_add_eq_zero_right hmul.symm
  rw [hneg]; ring

/-- **Ramified Steinberg Eigenvalue Theorem (`a_{p n}(f) = -ε_p p^((k-2)/2) a_n(f)`):**
For a newform `f ∈ newSubspace q k` with `W_p f = ε_p • f` (`ε_p ∈ {1, -1}`),
`U_p f = -ε_p p^((k-2)/2) f` and `a_{p n}(f) = -ε_p p^((k-2)/2) a_n(f)` for ALL `n : ℕ`. -/
theorem steinberg_coeff_mul {q p : ℕ} [NeZero q] {k : ℤ}
    (hp : p.Prime) (hdvd : p ∣ q) (hcop : Nat.Coprime p (q / p))
    {f : CuspForm (Gamma0 q) k} (hf : f ∈ newSubspace q k)
    {εp : ℂ} (hε : εp = 1 ∨ εp = -1)
    (heig : atkinLehnerOp q p k hp hdvd hcop f = εp • f) (n : ℕ) :
    RamanujanPeterssonGeneral.coeff f (p * n) =
      (-εp * (((p : ℝ) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ)) * RamanujanPeterssonGeneral.coeff f n := by
  have h1 := steinberg_heckePrime_atkinLehner k hp hdvd hcop hf
  rw [heig, map_smul] at h1
  have hεsq : εp * εp = 1 := by rcases hε with rfl | rfl <;> ring
  have hUp : heckePrimeOpGamma0 q k p hp f =
      (-εp * (((p : ℝ) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ)) • f := by
    have h2 := congrArg (fun g : CuspForm (Gamma0 q) k => εp • g) h1
    simp only [smul_smul, hεsq, one_smul] at h2
    rw [h2]; congr 1
    have hexp : ((k : ℝ) - 2) / 2 = (k : ℝ) / 2 - 1 := by ring
    rw [hexp]; ring
  have hc := congrArg (fun g => RamanujanPeterssonGeneral.coeff g n) hUp
  rw [coeff_heckePrimeOpGamma0_of_dvd hp hdvd] at hc
  unfold RamanujanPeterssonGeneral.coeff at hc ⊢
  rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_gamma0 q),
    PowerSeries.coeff_smul, smul_eq_mul] at hc
  exact hc

/-- **Ramified Steinberg `a_p(f)` Formula (`a_1(f) = 1`):**
`a_p(f) = -ε_p · p^((k - 2) / 2)`. -/
theorem steinberg_coeff_prime {q p : ℕ} [NeZero q] {k : ℤ}
    (hp : p.Prime) (hdvd : p ∣ q) (hcop : Nat.Coprime p (q / p))
    {f : CuspForm (Gamma0 q) k} (hf : f ∈ newSubspace q k)
    (h₁ : RamanujanPeterssonGeneral.coeff f 1 = 1)
    {εp : ℂ} (hε : εp = 1 ∨ εp = -1)
    (heig : atkinLehnerOp q p k hp hdvd hcop f = εp • f) :
    RamanujanPeterssonGeneral.coeff f p =
      -εp * (((p : ℝ) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ) := by
  simpa [h₁] using steinberg_coeff_mul hp hdvd hcop hf hε heig 1

/-! ## 4. Normalized Hecke Eigenvalues `λ_f(n)`, Steinberg Multiplicativity & Deligne Compatibility -/

/-- Normalized Hecke eigenvalue `λ_f(n) := a_n(f) / n^((k - 1) / 2)` for `n ≥ 1` (and `0` at `n = 0`). -/
noncomputable def normHeckeCoeff {q : ℕ} {k : ℤ} (f : CuspForm (Gamma0 q) k) (n : ℕ) : ℂ :=
  if n = 0 then 0
  else RamanujanPeterssonGeneral.coeff f n / (((n : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)

/-- **Steinberg Normalized Eigenvalue (`p ∣ q`, Squarefree `q`):**
`λ_f(p) = -ε_p · p^(-1/2)` and `‖λ_f(p)‖ = p^(-1/2)`. -/
theorem steinberg_normHeckeCoeff_prime {q p : ℕ} [NeZero q] {k : ℤ}
    (hp : p.Prime) (hdvd : p ∣ q) (hcop : Nat.Coprime p (q / p))
    {f : CuspForm (Gamma0 q) k} (hf : f ∈ newSubspace q k)
    (h₁ : RamanujanPeterssonGeneral.coeff f 1 = 1)
    {εp : ℂ} (hε : εp = 1 ∨ εp = -1)
    (heig : atkinLehnerOp q p k hp hdvd hcop f = εp • f) :
    normHeckeCoeff f p = -εp * (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  unfold normHeckeCoeff
  simp only [hp.ne_zero, ↓reduceIte]
  rw [steinberg_coeff_prime hp hdvd hcop hf h₁ hε heig, mul_div_assoc,
    ← Complex.ofReal_div, ← Real.rpow_sub hppos]
  have hexp : ((k : ℝ) - 2) / 2 - ((k : ℝ) - 1) / 2 = -(1 / 2 : ℝ) := by ring
  rw [hexp]

theorem steinberg_normHeckeCoeff_norm {q p : ℕ} [NeZero q] {k : ℤ}
    (hp : p.Prime) (hdvd : p ∣ q) (hcop : Nat.Coprime p (q / p))
    {f : CuspForm (Gamma0 q) k} (hf : f ∈ newSubspace q k)
    (h₁ : RamanujanPeterssonGeneral.coeff f 1 = 1)
    {εp : ℂ} (hε : εp = 1 ∨ εp = -1)
    (heig : atkinLehnerOp q p k hp hdvd hcop f = εp • f) :
    ‖normHeckeCoeff f p‖ = (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [steinberg_normHeckeCoeff_prime hp hdvd hcop hf h₁ hε heig, norm_mul, norm_neg,
    Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _)]
  have hεn : ‖εp‖ = 1 := by rcases hε with rfl | rfl <;> simp
  rw [hεn, one_mul]

/-- Complete multiplicativity of `λ_f` at a ramified prime `p ∣ q`:
`λ_f(p * n) = λ_f(p) * λ_f(n)` for EVERY `n : ℕ`. -/
theorem steinberg_normHeckeCoeff_mul_prime {q p : ℕ} [NeZero q] {k : ℤ}
    (hp : p.Prime) (hdvd : p ∣ q) (hcop : Nat.Coprime p (q / p))
    {f : CuspForm (Gamma0 q) k} (hf : f ∈ newSubspace q k)
    (h₁ : RamanujanPeterssonGeneral.coeff f 1 = 1)
    {εp : ℂ} (hε : εp = 1 ∨ εp = -1)
    (heig : atkinLehnerOp q p k hp hdvd hcop f = εp • f) (n : ℕ) :
    normHeckeCoeff f (p * n) = normHeckeCoeff f p * normHeckeCoeff f n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [normHeckeCoeff]
  have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [steinberg_normHeckeCoeff_prime hp hdvd hcop hf h₁ hε heig]
  unfold normHeckeCoeff
  simp only [mul_ne_zero hp.ne_zero hn, hn, ↓reduceIte]
  rw [steinberg_coeff_mul hp hdvd hcop hf hε heig n]
  have hcast : ((p * n : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2) =
      (p : ℝ) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ (((k : ℝ) - 1) / 2) := by
    rw [Nat.cast_mul, Real.mul_rpow hppos.le hnpos.le]
  rw [hcast, Complex.ofReal_mul]
  have hp1 : (((p : ℝ) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ) /
      (((p : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) = (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, ← Real.rpow_sub hppos]; congr 2; ring
  have hden_p : (((p : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hppos _).ne'
  have hden_n : (((n : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hnpos _).ne'
  rw [← hp1]
  field_simp [hden_p, hden_n]

/-- **Coprime Multiplicativity (`Nat.Coprime m q` and `Nat.Coprime m n`):**
For any normalized eigenform `f` of all good Hecke operators `T_p` (`p ∤ q`),
`λ_f(m * n) = λ_f(m) * λ_f(n)` whenever `Nat.Coprime m q` and `Nat.Coprime m n`
(directly formalizing the `(m, q) = 1` Steinberg-factorization step for this paper/automorphic family & this paper). -/
theorem normHeckeCoeff_mul_of_coprime {q : ℕ} [NeZero q] {k : ℤ}
    {f : CuspForm (Gamma0 q) k}
    (h₁ : RamanujanPeterssonGeneral.coeff f 1 = 1)
    (heigen : ∀ p : ℕ, p.Prime → ¬ p ∣ q →
      ∃ c : ℂ, RamanujanPeterssonGeneral.IsHeckeEigenformAt f p c)
    {m n : ℕ} (hmq : Nat.Coprime m q) (hmn : Nat.Coprime m n) :
    normHeckeCoeff f (m * n) = normHeckeCoeff f m * normHeckeCoeff f n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [normHeckeCoeff]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [normHeckeCoeff]
  -- First show `T_m f = a_m(f) • f` for any `m ≥ 1` with `Nat.Coprime m q`.
  have hTm : ∀ r : ℕ, r ≠ 0 → Nat.Coprime r q →
      ∃ c : ℂ, heckeOpGamma0 q k r f = c • f := by
    intro r hr hrq
    induction r using Nat.recOnPosPrimePosCoprime with
    | zero => exact absurd rfl hr
    | one => exact ⟨1, by simp [heckeOpGamma0]⟩
    | prime_pow p e hp he =>
      have hpq : ¬ p ∣ q := hp.coprime_iff_not_dvd.mp (hrq.coprime_dvd_left (dvd_pow_self p he.ne'))
      obtain ⟨cp, hcp⟩ := heigen p hp hpq
      have hTp : heckeOpGamma0 q k p f = cp • f := by
        rw [heckeOpGamma0_prime hp, heckePrimeOpGamma0_eq_smul_iff hp hpq]
        exact hcp
      clear he hr hrq
      induction e using Nat.strong_induction_on with
      | ind e ih =>
        match e with
        | 0 => exact ⟨1, by simp [heckeOpGamma0]⟩
        | 1 => exact ⟨cp, by simpa using hTp⟩
        | s + 2 =>
          obtain ⟨c1, hc1⟩ := ih (s + 1) (by omega)
          obtain ⟨c0, hc0⟩ := ih s (by omega)
          refine ⟨cp * c1 - ((1 : DirichletCharacter ℂ q) (p : ZMod q) * (p : ℂ) ^ (k - 1)) * c0, ?_⟩
          rw [heckeOpGamma0_prime_pow_succ hp s]
          simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
            hc1, hc0, map_smul, hTp, smul_smul, sub_smul, mul_comm c1 cp]
    | coprime a b ha hb hcab iha ihb =>
      obtain ⟨ca, hca⟩ := iha (by omega) (hrq.coprime_dvd_left (dvd_mul_right a b))
      obtain ⟨cb, hcb⟩ := ihb (by omega) (hrq.coprime_dvd_left (dvd_mul_left b a))
      refine ⟨ca * cb, ?_⟩
      rw [heckeOpGamma0_mul_coprime hcab, mul_apply_eq_comp, hcb, map_smul, hca, smul_smul,
        mul_comm cb ca]
  obtain ⟨cm, hcm⟩ := hTm m hm hmq
  have hcm_eq : cm = RamanujanPeterssonGeneral.coeff f m := by
    have h := congrArg (fun g => RamanujanPeterssonGeneral.coeff g 1) hcm
    have hL : RamanujanPeterssonGeneral.coeff (heckeOpGamma0 q k m f) 1 =
        RamanujanPeterssonGeneral.coeff f m :=
      coeff_one_heckeOpChi hm (gamma0EquivNebentypusOne q k f)
    have hR : RamanujanPeterssonGeneral.coeff (cm • f) 1 = cm * RamanujanPeterssonGeneral.coeff f 1 := by
      unfold RamanujanPeterssonGeneral.coeff
      rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_gamma0 q),
        PowerSeries.coeff_smul, smul_eq_mul]
    rw [hL, hR, h₁, mul_one] at h
    exact h.symm
  have hcoeff_mul : RamanujanPeterssonGeneral.coeff f (m * n) =
      RamanujanPeterssonGeneral.coeff f m * RamanujanPeterssonGeneral.coeff f n := by
    have h := congrArg (fun g => RamanujanPeterssonGeneral.coeff g n) hcm
    have hL : RamanujanPeterssonGeneral.coeff (heckeOpGamma0 q k m f) n =
        RamanujanPeterssonGeneral.coeff f (m * n) :=
      coeff_heckeOpChi_of_coprime hm hmn (gamma0EquivNebentypusOne q k f)
    have hR : RamanujanPeterssonGeneral.coeff (cm • f) n = cm * RamanujanPeterssonGeneral.coeff f n := by
      unfold RamanujanPeterssonGeneral.coeff
      rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_gamma0 q),
        PowerSeries.coeff_smul, smul_eq_mul]
    rw [hL, hR, hcm_eq] at h
    exact h
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  unfold normHeckeCoeff
  simp only [mul_ne_zero hm hn, hm, hn, ↓reduceIte]
  rw [hcoeff_mul, Nat.cast_mul, Real.mul_rpow hmpos.le hnpos.le, Complex.ofReal_mul,
    mul_div_mul_comm]

/-- **Unified Ramanujan–Petersson + Steinberg Bound for ALL Primes `p`:**
Combining `RamanujanPeterssonDeligneInput` (at `p ∤ q`) with our proved Steinberg bound
`‖λ_f(p)‖ = p^(-1/2) ≤ 2` (at `p ∣ q`, squarefree `q`), every normalized squarefree-level
Atkin–Lehner newform satisfies `‖λ_f(p)‖ ≤ 2` for **EVERY** prime `p`. -/
theorem normHeckeCoeff_bound_all_primes
    (hRP : RamanujanPeterssonDeligneInput) {q : ℕ} [NeZero q] (hsqf : Squarefree q)
    {k : ℤ} (hk : 2 ≤ k) {f : CuspForm (Gamma0 q) k}
    (hnew : f ∈ newSubspace q k)
    (h₁ : RamanujanPeterssonGeneral.coeff f 1 = 1)
    (heigen : ∀ p : ℕ, p.Prime → ¬ p ∣ q →
      ∃ c : ℂ, RamanujanPeterssonGeneral.IsHeckeEigenformAt f p c)
    (hAL : ∀ (p : ℕ) (hp : p.Prime) (hdvd : p ∣ q) (hcop : Nat.Coprime p (q / p)),
      ∃ εp : ℂ, (εp = 1 ∨ εp = -1) ∧ atkinLehnerOp q p k hp hdvd hcop f = εp • f)
    {p : ℕ} (hp : p.Prime) :
    ‖normHeckeCoeff f p‖ ≤ 2 := by
  by_cases hpq : p ∣ q
  · have hcop : Nat.Coprime p (q / p) := by
      rw [hp.coprime_iff_not_dvd]
      intro hd
      obtain ⟨t, ht⟩ := hd
      have hsq : p * p ∣ q := ⟨t, by rw [← Nat.mul_div_cancel' hpq, ht]; ring⟩
      exact hp.not_isUnit (hsqf p hsq)
    obtain ⟨εp, hε, heig⟩ := hAL p hp hpq hcop
    rw [steinberg_normHeckeCoeff_norm hp hpq hcop hnew h₁ hε heig]
    have hle1 : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_lt.le) (by norm_num)
    linarith
  · unfold normHeckeCoeff
    simp only [hp.ne_zero, ↓reduceIte]
    rw [norm_div, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _)]
    have hpos : (0 : ℝ) < (p : ℝ) ^ (((k : ℝ) - 1) / 2) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) _
    exact (div_le_iff₀ hpos).mpr (hRP.ramanujan_petersson_general q k hk f h₁ heigen p hp hpq)

/-- Concrete non-vacuity witness: normalized Hecke coefficient `λ_Δ(1) = 1` on Ramanujan's `Δ`
together with the ramified Steinberg norm identity `‖λ_f(p)‖ = p^(-1/2)` for squarefree-level
Atkin–Lehner newforms. -/
example :
    normHeckeCoeff FormalMath.ModularForms.discriminantGamma0 1 = 1 ∧
      (∀ (q p : ℕ) [NeZero q] (k : ℤ) (hp : p.Prime) (hdvd : p ∣ q)
          (hcop : Nat.Coprime p (q / p)) {f : CuspForm (Gamma0 q) k},
          f ∈ newSubspace q k → RamanujanPeterssonGeneral.coeff f 1 = 1 →
          ∀ {εp : ℂ}, (εp = 1 ∨ εp = -1) → atkinLehnerOp q p k hp hdvd hcop f = εp • f →
          ‖normHeckeCoeff f p‖ = (p : ℝ) ^ (-(1 / 2 : ℝ))) :=
  ⟨by
      unfold normHeckeCoeff
      simp [FormalMath.ModularForms.coeff_discriminantGamma0_one],
    fun _ _ _ _ hp hdvd hcop _ hf h₁ _ hε heig =>
      steinberg_normHeckeCoeff_norm hp hdvd hcop hf h₁ hε heig⟩

end Foundations.LibGL2
