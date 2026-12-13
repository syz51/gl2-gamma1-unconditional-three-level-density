/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Foundations.LibGL2.PoincareFourier
import Foundations.LibGL2.Weight2Petersson.BruhatIntegralS
import Foundations.LibGL2.Weight2Petersson.CuspedKloostermanWeil
import Foundations.LibGL2.Weight2Petersson.HeckePoincareSeries

/-!
# Cusp-`α` Bruhat Fourier Expansion of `P_{2,m}(z, s)` (`Re(s) > 0`)

Computes the exact `n`-th Fourier coefficient of the `q`-periodic function
`x ↦ (poincareWeight2Fun q χ m · s ∣[2] α)(x + iy)` at every cusp `α ∈ SL(2, ℤ)` and every
`s : ℂ` with `0 < s.re`:

* `cuspedBottomRowEquivBruhat`: bijection `CuspedBottomRow q α ≃ PLift (α ∈ Gamma0 q) ⊕ (Σ c : ℕ+, CuspedResidue q α c × ℤ)`.
* `tsum_integral_Ico_q_shift_eq_integral`: scaled periodization `∑' l : ℤ, ∫_0^q F(x + a + l*q) = ∫_ℝ F`.
* `poincareWeight2Fun_cusp_fourierCoeff`: exact cusp-`α` Fourier coefficient formula in terms of
  `cuspedKloostermanSum q χ α m n c` and `bruhatIntegralS y s (m / c²) (n / q)`.
-/

set_option autoImplicit false

namespace Foundations.LibGL2.Weight2Petersson

open Complex Real MeasureTheory Set Filter Topology Finset
open UpperHalfPlane ModularForm ModularGroup CongruenceSubgroup Matrix.SpecialLinearGroup
open Foundations.LibGL2
open scoped MatrixGroups Modular ModularForm Real BigOperators ComplexConjugate ENNReal

/-! ## 1. Cusp-`α` Bruhat Decomposition & Scaled Periodization -/

/-- Valid residue classes `d₀ ∈ ZMod (q * c)` at cusp `α ∈ SL(2, ℤ)`. -/
abbrev CuspedResidue (q : ℕ) (α : SL(2, ℤ)) (c : ℕ+) : Type :=
  { d₀ : ZMod (q * c.1) //
      IsUnit (ZMod.castHom (dvd_mul_left c.1 q) (ZMod c.1) d₀) ∧
      ((c.1 : ℤ) * α 1 1 : ZMod q) -
        ZMod.castHom (dvd_mul_right q c.1) (ZMod q) d₀ * (α 1 0 : ZMod q) = 0 }

private lemma cusped_sigma_ext {q : ℕ} [NeZero q] {α : SL(2, ℤ)}
    {c₁ c₂ : ℕ+} (hc : c₁ = c₂)
    {p₁ : CuspedResidue q α c₁ × ℤ} {p₂ : CuspedResidue q α c₂ × ℤ}
    (h1 : (p₁.1.1.val : ℤ) = (p₂.1.1.val : ℤ)) (h2 : p₁.2 = p₂.2) :
    (⟨c₁, p₁⟩ : Σ c : ℕ+, CuspedResidue q α c × ℤ) = ⟨c₂, p₂⟩ := by
  subst hc
  have : NeZero (q * c₁.1) := ⟨mul_ne_zero (NeZero.ne q) c₁.2.ne'⟩
  congr 1
  exact Prod.ext (Subtype.ext (ZMod.val_injective (q * c₁.1) (by exact_mod_cast h1))) h2

/-- Cusp-`α` Bruhat bijection splitting `CuspedBottomRow q α` into the `c = 0` cell (`PLift (α ∈ Gamma0 q)`)
and the `c ≥ 1` cells `(c : ℕ+, d₀ : CuspedResidue q α c, l : ℤ)`. -/
noncomputable def cuspedBottomRowEquivBruhat (q : ℕ) [NeZero q] (α : SL(2, ℤ)) :
    CuspedBottomRow q α ≃ PLift (α ∈ Gamma0 q) ⊕ (Σ c : ℕ+, CuspedResidue q α c × ℤ) where
  toFun r :=
    if h0 : r.1.1 = 0 then
      have hα : α ∈ Gamma0 q := by
        rcases r.2.2.2 with hpos | ⟨_, hd1⟩
        · omega
        · have hdvd := r.2.1; rw [h0, hd1] at hdvd
          rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
          simpa using dvd_neg.mp (by simpa using hdvd)
      Sum.inl ⟨hα⟩
    else
      have hc_pos : 0 < r.1.1 := r.2.2.2.resolve_right fun h => h0 h.1
      let cN : ℕ := r.1.1.toNat
      have hcN_pos : 0 < cN := by omega
      have hcN_coe : (cN : ℤ) = r.1.1 := Int.toNat_of_nonneg hc_pos.le
      let d₀ : ZMod (q * cN) := (r.1.2 : ZMod (q * cN))
      have hunit : IsUnit (ZMod.castHom (dvd_mul_left cN q) (ZMod cN) d₀) := by
        rw [show ZMod.castHom (dvd_mul_left cN q) (ZMod cN) d₀ = (r.1.2 : ZMod cN) by simp [d₀]]
        obtain ⟨a, b, hab⟩ := r.2.2.1
        have hcast := congrArg (Int.cast (R := ZMod cN)) hab; rw [← hcN_coe] at hcast
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
          zero_add, Int.cast_one] at hcast
        exact isUnit_iff_exists_inv.mpr ⟨(b : ZMod cN), by rw [mul_comm]; exact hcast⟩
      have hcong : ((cN : ℤ) * α 1 1 : ZMod q) -
          ZMod.castHom (dvd_mul_right q cN) (ZMod q) d₀ * (α 1 0 : ZMod q) = 0 := by
        rw [show ZMod.castHom (dvd_mul_right q cN) (ZMod q) d₀ = (r.1.2 : ZMod q) by simp [d₀], hcN_coe]
        have hz : ((r.1.1 * α 1 1 - r.1.2 * α 1 0 : ℤ) : ZMod q) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr r.2.1
        simpa [Int.cast_sub, Int.cast_mul] using hz
      Sum.inr ⟨⟨cN, hcN_pos⟩, ⟨d₀, hunit, hcong⟩, r.1.2 / ((q * cN : ℕ) : ℤ)⟩
  invFun
    | Sum.inl ⟨hα⟩ =>
      ⟨(0, 1), by
        have hdvd : (q : ℤ) ∣ α 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hα)
        simpa using dvd_neg.mpr hdvd, isCoprime_zero_left.mpr isUnit_one, Or.inr ⟨rfl, rfl⟩⟩
    | Sum.inr ⟨c, d₀, l⟩ =>
      have : NeZero (q * c.1) := ⟨mul_ne_zero (NeZero.ne q) c.2.ne'⟩
      have : NeZero c.1 := ⟨c.2.ne'⟩
      let d : ℤ := (d₀.1.val : ℤ) + l * ((q * c.1 : ℕ) : ℤ)
      have hd_mod_q : (d : ZMod q) = ZMod.castHom (dvd_mul_right q c.1) (ZMod q) d₀.1 := by
        have hval : ((d₀.1.val : ℕ) : ZMod q) = ZMod.castHom (dvd_mul_right q c.1) (ZMod q) d₀.1 := by
          conv_rhs => rw [← ZMod.natCast_zmod_val d₀.1, map_natCast]
        simp only [d, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ZMod.natCast_self,
          zero_mul, mul_zero, add_zero, hval]
      have hdvd : (q : ℤ) ∣ (c.1 : ℤ) * α 1 1 - d * α 1 0 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa [Int.cast_sub, Int.cast_mul, hd_mod_q] using d₀.2.2
      have hcop : IsCoprime (c.1 : ℤ) d := by
        have hu : IsUnit ((d₀.1.val : ℕ) : ZMod c.1) := by
          have hval : ((d₀.1.val : ℕ) : ZMod c.1) = ZMod.castHom (dvd_mul_left c.1 q) (ZMod c.1) d₀.1 := by
            conv_rhs => rw [← ZMod.natCast_zmod_val d₀.1, map_natCast]
          rw [hval]; exact d₀.2.1
        have h1 : IsCoprime (d₀.1.val : ℤ) (c.1 : ℤ) := by
          exact_mod_cast ((ZMod.isUnit_iff_coprime _ _).mp hu).isCoprime
        rw [show d = (d₀.1.val : ℤ) + (l * (q : ℤ)) * (c.1 : ℤ) by simp [d]; ring]
        simpa [mul_comm (l * (q : ℤ)) (c.1 : ℤ)] using (h1.symm).add_mul_left_right (l * (q : ℤ))
      ⟨((c.1 : ℤ), d), hdvd, hcop, Or.inl (show (0 : ℤ) < (c.1 : ℤ) by exact_mod_cast c.2)⟩
  left_inv r := by
    apply Subtype.ext
    by_cases h0 : r.1.1 = 0
    · simp only [h0, ↓reduceDIte]
      rcases r.2.2.2 with hpos | ⟨_, hd1⟩
      · omega
      · exact Prod.ext h0.symm hd1.symm
    · simp only [h0, ↓reduceDIte]
      have hc_pos : 0 < r.1.1 := r.2.2.2.resolve_right fun h => h0 h.1
      have hcN_coe : (r.1.1.toNat : ℤ) = r.1.1 := Int.toNat_of_nonneg hc_pos.le
      have hqc_pos : 0 < q * r.1.1.toNat := mul_pos (Nat.pos_of_ne_zero (NeZero.ne q)) (by omega)
      have : NeZero (q * r.1.1.toNat) := ⟨hqc_pos.ne'⟩
      have hqc_posZ : (0 : ℤ) < ((q * r.1.1.toNat : ℕ) : ℤ) := by exact_mod_cast hqc_pos
      have hval : (((r.1.2 : ZMod (q * r.1.1.toNat)).val : ℕ) : ℤ) =
          r.1.2 % ((q * r.1.1.toNat : ℕ) : ℤ) := by
        have hm_nn : 0 ≤ r.1.2 % ((q * r.1.1.toNat : ℕ) : ℤ) := Int.emod_nonneg _ hqc_posZ.ne'
        have hm_lt : (r.1.2 % ((q * r.1.1.toNat : ℕ) : ℤ)).toNat < q * r.1.1.toNat := by
          have := Int.emod_lt_of_pos r.1.2 hqc_posZ; omega
        have h1 : (r.1.2 : ZMod (q * r.1.1.toNat)) =
            ((r.1.2 % ((q * r.1.1.toNat : ℕ) : ℤ)) : ZMod (q * r.1.1.toNat)) :=
          (ZMod.intCast_mod r.1.2 (q * r.1.1.toNat)).symm
        rw [← Int.toNat_of_nonneg hm_nn, Int.cast_natCast] at h1
        rw [h1, ZMod.val_natCast_of_lt hm_lt, Int.toNat_of_nonneg hm_nn]
      apply Prod.ext hcN_coe
      have hmod : (((r.1.2 : ZMod (q * r.1.1.toNat)).val : ℕ) : ℤ) +
            r.1.2 / ((q * r.1.1.toNat : ℕ) : ℤ) * ((q * r.1.1.toNat : ℕ) : ℤ) =
          r.1.2 % ((q * r.1.1.toNat : ℕ) : ℤ) +
            ((q * r.1.1.toNat : ℕ) : ℤ) * (r.1.2 / ((q * r.1.1.toNat : ℕ) : ℤ)) := by rw [hval]; ring
      exact hmod.trans (Int.emod_add_mul_ediv r.1.2 ((q * r.1.1.toNat : ℕ) : ℤ))
  right_inv s := by
    rcases s with ⟨hα⟩ | ⟨c, d₀, l⟩
    · simp only [↓reduceDIte]
    · have hc_ne : (c.1 : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr c.2.ne'
      have hqc_pos : 0 < q * c.1 := mul_pos (Nat.pos_of_ne_zero (NeZero.ne q)) c.2
      have hqc_neZ : ((q * c.1 : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hqc_pos.ne'
      have : NeZero (q * c.1) := ⟨hqc_pos.ne'⟩
      dsimp only
      simp only [hc_ne, ↓reduceDIte]
      have htoNat : (c.1 : ℤ).toNat = c.1 := Int.toNat_natCast c.1
      have hdiv : ((d₀.1.val : ℤ) + l * ((q * c.1 : ℕ) : ℤ)) / ((q * (c.1 : ℤ).toNat : ℕ) : ℤ) = l := by
        rw [htoNat, Int.add_mul_ediv_right _ _ hqc_neZ,
          Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by exact_mod_cast d₀.1.val_lt), zero_add]
      refine congrArg Sum.inr (cusped_sigma_ext (Subtype.ext htoNat) ?_ hdiv)
      have hval_eq : (((d₀.1.val : ℤ) + l * ((q * c.1 : ℕ) : ℤ) : ℤ) : ZMod (q * (c.1 : ℤ).toNat)).val =
          d₀.1.val := by
        generalize hk : (c.1 : ℤ).toNat = k
        have hkc : k = c.1 := hk.symm.trans htoNat
        subst hkc
        have hcast : (((d₀.1.val : ℤ) + l * ((q * c.1 : ℕ) : ℤ) : ℤ) : ZMod (q * c.1)) =
            (d₀.1.val : ZMod (q * c.1)) := by
          simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, add_zero]
        rw [hcast, ZMod.val_natCast_of_lt d₀.1.val_lt]
      exact_mod_cast hval_eq

/-- Scaled periodization unfolding on `ℝ`: for any `q ≥ 1`, `F ∈ L¹(ℝ)`, and shift `a ∈ ℝ`,
`∑' l : ℤ, ∫ x in Ico 0 q, F (x + a + l * q) = ∫ u : ℝ, F u`. -/
lemma tsum_integral_Ico_q_shift_eq_integral {q : ℕ} [NeZero q] {F : ℝ → ℂ}
    (hF : Integrable F volume) (a : ℝ) :
    (∑' l : ℤ, ∫ x in Ico (0 : ℝ) (q : ℝ), F (x + a + (l : ℝ) * (q : ℝ))) = ∫ u : ℝ, F u := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hpiece : ∀ l : ℤ,
      (∫ x in Ico (0 : ℝ) (q : ℝ), F (x + a + (l : ℝ) * (q : ℝ))) =
        ∫ u in Ico (a + (l : ℝ) * (q : ℝ)) (a + (l : ℝ) * (q : ℝ) + (q : ℝ)), F u := fun l => by
    have hshift : (fun x : ℝ => x + (a + (l : ℝ) * (q : ℝ))) '' Ico (0 : ℝ) (q : ℝ) =
        Ico (a + (l : ℝ) * (q : ℝ)) (a + (l : ℝ) * (q : ℝ) + (q : ℝ)) := by
      ext u; simp only [Set.mem_image, Set.mem_Ico]
      constructor
      · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩; constructor <;> linarith
      · intro ⟨hu0, hu1⟩; exact ⟨u - (a + (l : ℝ) * (q : ℝ)), ⟨by linarith, by linarith⟩, by ring⟩
    have hstep := (MeasureTheory.measurePreserving_add_right (volume : Measure ℝ)
      (a + (l : ℝ) * (q : ℝ))).setIntegral_image_emb
      (MeasurableEquiv.addRight (a + (l : ℝ) * (q : ℝ))).measurableEmbedding F (Ico (0 : ℝ) (q : ℝ))
    rw [hshift] at hstep; rw [hstep]
    exact setIntegral_congr_fun measurableSet_Ico fun x _ => by congr 1; ring
  simp_rw [hpiece]
  have hcov : (⋃ l : ℤ, Ico (a + (l : ℝ) * (q : ℝ)) (a + (l : ℝ) * (q : ℝ) + (q : ℝ))) = Set.univ := by
    ext u; simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_univ, iff_true]
    refine ⟨⌊(u - a) / (q : ℝ)⌋, ?_, ?_⟩
    · have h2 := mul_le_mul_of_nonneg_right (Int.floor_le ((u - a) / (q : ℝ))) hq_pos.le
      rw [div_mul_cancel₀ _ hq_pos.ne'] at h2; linarith
    · have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((u - a) / (q : ℝ))) hq_pos
      rw [div_mul_cancel₀ _ hq_pos.ne'] at h2; linarith
  have hdisj : Pairwise (Function.onFun Disjoint fun l : ℤ =>
      Ico (a + (l : ℝ) * (q : ℝ)) (a + (l : ℝ) * (q : ℝ) + (q : ℝ))) := by
    intro l₁ l₂ hne; refine Set.disjoint_left.mpr fun u hu₁ hu₂ => hne ?_
    have h1' : l₁ < l₂ + 1 := by
      exact_mod_cast lt_of_mul_lt_mul_right (by linarith [hu₁.1, hu₂.2] : (l₁ : ℝ) * (q : ℝ) < ((l₂ : ℝ) + 1) * (q : ℝ)) hq_pos.le
    have h2' : l₂ < l₁ + 1 := by
      exact_mod_cast lt_of_mul_lt_mul_right (by linarith [hu₂.1, hu₁.2] : (l₂ : ℝ) * (q : ℝ) < ((l₁ : ℝ) + 1) * (q : ℝ)) hq_pos.le
    omega
  rw [← MeasureTheory.integral_iUnion (fun _ => measurableSet_Ico) hdisj hF.integrableOn, hcov,
    Measure.restrict_univ]

/-! ## 2. Exact `c = 0` and `c ≥ 1` Termwise Bruhat Fourier Integrands -/

private lemma integral_Ico_q_exp_int {q : ℕ} [NeZero q] (r : ℤ) :
    (∫ x in Ico (0 : ℝ) (q : ℝ),
      Complex.exp (2 * π * Complex.I * ((r : ℂ) / (q : ℂ)) * (x : ℂ))) =
      if r = 0 then (q : ℂ) else 0 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  rw [MeasureTheory.integral_Ico_eq_integral_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hq_pos.le]
  by_cases hr : r = 0
  · subst hr; simp
  · simp only [hr, ↓reduceIte]
    set c : ℂ := 2 * π * Complex.I * ((r : ℂ) / (q : ℂ))
    have hc_ne : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
      (div_ne_zero (Int.cast_ne_zero.mpr hr) (Nat.cast_ne_zero.mpr (NeZero.ne q)))
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (q : ℝ),
        HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c) (Complex.exp (c * (x : ℂ))) x := fun x _ => by
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      simpa [mul_div_cancel_right₀ _ hc_ne] using h1.cexp.div_const c
    have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (c * (t : ℂ))) volume 0 (q : ℝ) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 (q : ℝ)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexpq : Complex.exp (c * (q : ℂ)) = 1 := by
      have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
      rw [show c * (q : ℂ) = (r : ℂ) * (2 * π * Complex.I) by simp only [c]; field_simp [hqC]]
      exact Complex.exp_int_mul_two_pi_mul_I r
    simp [hexpq]

private lemma ofReal_div_cpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℂ) :
    (((a / b : ℝ) : ℂ) ^ s) = ((a : ℂ) ^ s) * ((b : ℂ) ^ (-s)) := by
  have hab : 0 < a / b := div_pos ha hb
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hab.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne'), ← Complex.exp_add,
    ← Complex.ofReal_log hab.le, ← Complex.ofReal_log ha.le, ← Complex.ofReal_log hb.le,
    Real.log_div ha.ne' hb.ne', Complex.ofReal_sub]
  congr 1; ring

private lemma cusped_c0_term_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (m : ℕ)
    {α : SL(2, ℤ)} (hα : α ∈ Gamma0 q) (z : ℍ) (s : ℂ) :
    let r : CuspedBottomRow q α := (cuspedBottomRowEquivBruhat q α).symm (Sum.inl ⟨hα⟩)
    conj (χ ((-(r.1.1 * α 0 1) + r.1.2 * α 0 0 : ℤ) : ZMod q)) *
        (UpperHalfPlane.denom (cuspedRep r : GL (Fin 2) ℝ) z) ^ (-(2 : ℤ)) *
        (((cuspedRep r • z).im : ℝ) : ℂ) ^ s *
        Complex.exp (2 * π * Complex.I * (m : ℂ) * ((cuspedRep r • z : ℍ) : ℂ)) =
      conj (χ ((α 0 0 : ℤ) : ZMod q)) * ((z.im : ℝ) : ℂ) ^ s *
        Complex.exp (2 * π * Complex.I * (m : ℂ) * (z : ℂ)) := by
  intro r
  have hr1 : r.1.1 = 0 := rfl
  have hr2 : r.1.2 = 1 := rfl
  have h10 : (cuspedRep r) 1 0 = 0 := by rw [cuspedRep_10, hr1]
  have h11 : (cuspedRep r) 1 1 = 1 := by rw [cuspedRep_11, hr2]
  obtain ⟨k, hk⟩ := sl2z_eq_T_zpow_mul_of_bottomRow (γ₁ := cuspedRep r) (γ₂ := 1)
    (by simpa using h10) (by simpa using h11)
  rw [mul_one] at hk
  have hden : UpperHalfPlane.denom (cuspedRep r : GL (Fin 2) ℝ) z = 1 := by
    rw [denom_sl2z_apply, h10, h11]; simp
  have him : (cuspedRep r • z).im = z.im := by
    rw [hk, UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.vadd_im]
  have hexp : Complex.exp (2 * π * Complex.I * (m : ℂ) * ((cuspedRep r • z : ℍ) : ℂ)) =
      Complex.exp (2 * π * Complex.I * (m : ℂ) * (z : ℂ)) := by
    rw [hk, UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.coe_vadd, mul_add, Complex.exp_add]
    have hper : Complex.exp (2 * π * Complex.I * (m : ℂ) * ((k : ℝ) : ℂ)) = 1 := by
      rw [show 2 * π * Complex.I * (m : ℂ) * ((k : ℝ) : ℂ) = (((m : ℤ) * k : ℤ) : ℂ) * (2 * π * Complex.I) by
        push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I ((m : ℤ) * k)
    rw [hper, one_mul]
  rw [hr1, hr2, hden, him, hexp]; simp

private lemma cusped_bruhat_integrand_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (m : ℕ)
    (α : SL(2, ℤ)) (n : ℤ) {y : ℝ} (hy : 0 < y) (s : ℂ)
    (c : ℕ+) (d₀ : CuspedResidue q α c) (l : ℤ) (x : ℝ) :
    let r : CuspedBottomRow q α := (cuspedBottomRowEquivBruhat q α).symm (Sum.inr ⟨c, d₀, l⟩)
    let z : ℍ := ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simp [hy]⟩
    let u : ℝ := x + (d₀.1.val : ℝ) / (c.1 : ℝ) + (l : ℝ) * (q : ℝ)
    Complex.exp (-2 * π * Complex.I * ((n : ℂ) / (q : ℂ)) * (x : ℂ)) *
        (conj (χ ((-(r.1.1 * α 0 1) + r.1.2 * α 0 0 : ℤ) : ZMod q)) *
          (UpperHalfPlane.denom (cuspedRep r : GL (Fin 2) ℝ) z) ^ (-(2 : ℤ)) *
          (((cuspedRep r • z).im : ℝ) : ℂ) ^ s *
          Complex.exp (2 * π * Complex.I * (m : ℂ) * ((cuspedRep r • z : ℍ) : ℂ))) =
      (conj (χ (-((c.1 : ℤ) * α 0 1 : ZMod q) +
          ZMod.castHom (dvd_mul_right q c.1) (ZMod q) d₀.1 * (α 0 0 : ZMod q))) *
        addCharMod c.1 ((m : ZMod c.1) * ((d₀.2.1.unit⁻¹ : (ZMod c.1)ˣ) : ZMod c.1)) *
        addCharMod (q * c.1) ((n : ZMod (q * c.1)) * d₀.1)) *
        (((y : ℂ) ^ s) / ((c.1 : ℂ) ^ (2 + 2 * s))) *
        bruhatIntegrandS y s ((m : ℝ) / (c.1 : ℝ) ^ 2) ((n : ℝ) / (q : ℝ)) u := by
  intro r z u
  have : NeZero c.1 := ⟨c.2.ne'⟩
  have hqc_pos : 0 < q * c.1 := mul_pos (Nat.pos_of_ne_zero (NeZero.ne q)) c.2
  have : NeZero (q * c.1) := ⟨hqc_pos.ne'⟩
  have hc_pos : (0 : ℝ) < (c.1 : ℝ) := Nat.cast_pos.mpr c.2
  have hcC : (c.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr c.2.ne'
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have huI_ne : (u : ℂ) + (y : ℂ) * Complex.I ≠ 0 := add_mul_I_ne_zero hy u
  let γ := cuspedRep r
  have h10 : γ 1 0 = (c.1 : ℤ) := cuspedRep_10 r
  have h11 : γ 1 1 = (d₀.1.val : ℤ) + l * ((q * c.1 : ℕ) : ℤ) := cuspedRep_11 r
  have hchi_eq : ((-(r.1.1 * α 0 1) + r.1.2 * α 0 0 : ℤ) : ZMod q) =
      -((c.1 : ℤ) * α 0 1 : ZMod q) +
        ZMod.castHom (dvd_mul_right q c.1) (ZMod q) d₀.1 * (α 0 0 : ZMod q) := by
    have hval : ((d₀.1.val : ℕ) : ZMod q) = ZMod.castHom (dvd_mul_right q c.1) (ZMod q) d₀.1 := by
      conv_rhs => rw [← ZMod.natCast_zmod_val d₀.1, map_natCast]
    change (((-((c.1 : ℤ) * α 0 1) + ((d₀.1.val : ℤ) + l * ((q * c.1 : ℕ) : ℤ)) * α 0 0 : ℤ) : ZMod q)) = _
    simp only [Int.cast_add, Int.cast_neg, Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
      ZMod.natCast_self, zero_mul, mul_zero, add_zero, hval]
  have hden : UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z = (c.1 : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I) := by
    rw [denom_sl2z_apply, h10, h11]
    simp only [z, u, Int.cast_natCast, Int.cast_add, Int.cast_mul, Nat.cast_mul, Complex.ofReal_add,
      Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_intCast, Complex.ofReal_mul]
    field_simp [hcC]; ring
  have hden_zpow : (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z) ^ (-(2 : ℤ)) =
      (c.1 : ℂ) ^ (-(2 : ℤ)) * ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(2 : ℤ)) := by rw [hden, mul_zpow]
  have him_eq : (γ • z).im = y / ((c.1 : ℝ) ^ 2 * (u ^ 2 + y ^ 2)) := by
    rw [sl2z_smul_im γ z, hden, norm_mul, mul_pow, Complex.norm_natCast, norm_add_mul_I,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ u ^ 2 + y ^ 2)]; simp [z]
  have him_cpow : (((γ • z).im : ℝ) : ℂ) ^ s =
      ((y : ℂ) ^ s) * ((c.1 : ℂ) ^ (-(2 * s))) * ((((u ^ 2 + y ^ 2 : ℝ) : ℂ)) ^ (-s)) := by
    have hsq_pos : (0 : ℝ) < u ^ 2 + y ^ 2 := by positivity
    rw [him_eq, ofReal_div_cpow hy (by positivity : (0 : ℝ) < (c.1 : ℝ) ^ 2 * (u ^ 2 + y ^ 2)),
      Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (sq_nonneg _) hsq_pos.le]
    have hc_pow : (((c.1 : ℝ) ^ 2 : ℝ) : ℂ) ^ (-s) = (c.1 : ℂ) ^ (-(2 * s)) := by
      have hc2_pos : (0 : ℝ) < (c.1 : ℝ) ^ 2 := sq_pos_of_pos hc_pos
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hc2_pos.ne'),
        Complex.cpow_def_of_ne_zero hcC, ← Complex.ofReal_log hc2_pos.le,
        show (c.1 : ℂ) = ((c.1 : ℝ) : ℂ) by norm_cast, ← Complex.ofReal_log hc_pos.le,
        Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast]
      congr 1; push_cast; ring
    rw [hc_pow]; ring
  have hc_comb : (c.1 : ℂ) ^ (-(2 : ℤ)) * (c.1 : ℂ) ^ (-(2 * s)) = ((c.1 : ℂ) ^ (2 + 2 * s))⁻¹ := by
    rw [← Complex.cpow_intCast, ← Complex.cpow_add _ _ hcC, ← Complex.cpow_neg]; congr 1; push_cast; ring
  have ha_mod : ((γ 0 0 : ℤ) : ZMod c.1) = ((d₀.2.1.unit⁻¹ : (ZMod c.1)ˣ) : ZMod c.1) := by
    have hdet := γ.2; rw [Matrix.det_fin_two, h10, h11] at hdet
    have hcast := congrArg (Int.cast (R := ZMod c.1)) hdet
    have hval : ((d₀.1.val : ℕ) : ZMod c.1) = ZMod.castHom (dvd_mul_left c.1 q) (ZMod c.1) d₀.1 := by
      conv_rhs => rw [← ZMod.natCast_zmod_val d₀.1, map_natCast]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast, Nat.cast_mul,
      ZMod.natCast_self, mul_zero, add_zero, sub_zero, Int.cast_one, hval] at hcast
    calc ((γ 0 0 : ℤ) : ZMod c.1)
        = (((γ 0 0 : ℤ) : ZMod c.1) * (d₀.2.1.unit : ZMod c.1)) *
            ((d₀.2.1.unit⁻¹ : (ZMod c.1)ˣ) : ZMod c.1) := by rw [mul_assoc, Units.mul_inv, mul_one]
      _ = ((d₀.2.1.unit⁻¹ : (ZMod c.1)ˣ) : ZMod c.1) := by rw [IsUnit.unit_spec, hcast, one_mul]
  have hbruhat : ((γ • z : ℍ) : ℂ) =
      ((γ 0 0 : ℤ) : ℂ) / (c.1 : ℂ) - 1 / ((c.1 : ℂ) ^ 2 * ((u : ℂ) + (y : ℂ) * Complex.I)) := by
    have h := sl2z_bruhat_smul γ (by rw [h10]; exact Int.natCast_ne_zero.mpr c.2.ne') z
    have hczd : ((γ 1 0 : ℤ) : ℂ) * (z : ℂ) + ((γ 1 1 : ℤ) : ℂ) =
        (c.1 : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I) := by rw [← denom_sl2z_apply, hden]
    rw [h, hczd, h10]; push_cast; ring
  have hexp_a : Complex.exp (2 * π * Complex.I * (m : ℂ) * (((γ 0 0 : ℤ) : ℂ) / (c.1 : ℂ))) =
      addCharMod c.1 ((m : ZMod c.1) * ((d₀.2.1.unit⁻¹ : (ZMod c.1)ˣ) : ZMod c.1)) := by
    rw [← ha_mod, show (m : ZMod c.1) * ((γ 0 0 : ℤ) : ZMod c.1) =
        (((m : ℤ) * (γ 0 0 : ℤ) : ℤ) : ZMod c.1) by push_cast; rfl, addCharMod_intCast c.2.ne']
    congr 1; push_cast; ring
  have hexp_d : Complex.exp (2 * π * Complex.I * ((n : ℂ) / (q : ℂ)) * ((d₀.1.val : ℂ) / (c.1 : ℂ))) =
      addCharMod (q * c.1) ((n : ZMod (q * c.1)) * d₀.1) := by
    calc Complex.exp (2 * π * Complex.I * ((n : ℂ) / (q : ℂ)) * ((d₀.1.val : ℂ) / (c.1 : ℂ)))
        = addCharMod (q * c.1) ((n * (d₀.1.val : ℤ) : ℤ) : ZMod (q * c.1)) := by
          rw [addCharMod_intCast hqc_pos.ne']; congr 1; push_cast; field_simp [hqC, hcC]
      _ = addCharMod (q * c.1) ((n : ZMod (q * c.1)) * d₀.1) := by
          congr 1; push_cast; rw [ZMod.natCast_zmod_val]
  have hexp_l : Complex.exp (2 * π * Complex.I * ((n : ℂ) / (q : ℂ)) * ((l : ℂ) * (q : ℂ))) = 1 := by
    rw [show 2 * π * Complex.I * ((n : ℂ) / (q : ℂ)) * ((l : ℂ) * (q : ℂ)) =
        ((n * l : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; field_simp [hqC]]
    exact Complex.exp_int_mul_two_pi_mul_I (n * l)
  have hx_eq : (x : ℂ) = (u : ℂ) - (d₀.1.val : ℂ) / (c.1 : ℂ) - (l : ℂ) * (q : ℂ) := by
    simp only [u, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_intCast, Complex.ofReal_mul]; ring
  have hexp_prod :
      Complex.exp (-2 * π * Complex.I * ((n : ℂ) / (q : ℂ)) * (x : ℂ)) *
        Complex.exp (2 * π * Complex.I * (m : ℂ) *
          (((γ 0 0 : ℤ) : ℂ) / (c.1 : ℂ) - 1 / ((c.1 : ℂ) ^ 2 * ((u : ℂ) + (y : ℂ) * Complex.I)))) =
      (addCharMod c.1 ((m : ZMod c.1) * ((d₀.2.1.unit⁻¹ : (ZMod c.1)ˣ) : ZMod c.1)) *
        addCharMod (q * c.1) ((n : ZMod (q * c.1)) * d₀.1)) *
        Complex.exp (-2 * π * Complex.I *
          ((((m : ℝ) / (c.1 : ℝ) ^ 2 : ℝ) : ℂ) / ((u : ℂ) + (y : ℂ) * Complex.I) +
            (((n : ℝ) / (q : ℝ) : ℝ) : ℂ) * (u : ℂ))) := by
    rw [← hexp_a, ← hexp_d]
    calc Complex.exp (-2 * π * Complex.I * ((n : ℂ) / (q : ℂ)) * (x : ℂ)) *
          Complex.exp (2 * π * Complex.I * (m : ℂ) *
            (((γ 0 0 : ℤ) : ℂ) / (c.1 : ℂ) - 1 / ((c.1 : ℂ) ^ 2 * ((u : ℂ) + (y : ℂ) * Complex.I))))
        = (Complex.exp (2 * π * Complex.I * (m : ℂ) * (((γ 0 0 : ℤ) : ℂ) / (c.1 : ℂ))) *
            Complex.exp (2 * π * Complex.I * ((n : ℂ) / (q : ℂ)) * ((d₀.1.val : ℂ) / (c.1 : ℂ))) *
            Complex.exp (2 * π * Complex.I * ((n : ℂ) / (q : ℂ)) * ((l : ℂ) * (q : ℂ)))) *
          Complex.exp (-2 * π * Complex.I *
            ((((m : ℝ) / (c.1 : ℝ) ^ 2 : ℝ) : ℂ) / ((u : ℂ) + (y : ℂ) * Complex.I) +
              (((n : ℝ) / (q : ℝ) : ℝ) : ℂ) * (u : ℂ))) := by
          repeat rw [← Complex.exp_add]
          rw [hx_eq]; congr 1
          simp only [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_intCast, Complex.ofReal_pow]
          field_simp [hcC, hqC, huI_ne]; ring
      _ = _ := by rw [hexp_l, mul_one]
  change Complex.exp (-2 * π * Complex.I * ((n : ℂ) / (q : ℂ)) * (x : ℂ)) *
      (conj (χ ((-(r.1.1 * α 0 1) + r.1.2 * α 0 0 : ℤ) : ZMod q)) *
        (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z) ^ (-(2 : ℤ)) *
        (((γ • z).im : ℝ) : ℂ) ^ s *
        Complex.exp (2 * π * Complex.I * (m : ℂ) * ((γ • z : ℍ) : ℂ))) = _
  rw [hchi_eq, hden_zpow, him_cpow, hbruhat]
  unfold bruhatIntegrandS
  calc Complex.exp (-2 * π * Complex.I * ((n : ℂ) / (q : ℂ)) * (x : ℂ)) *
        (conj (χ (-((c.1 : ℤ) * α 0 1 : ZMod q) +
            ZMod.castHom (dvd_mul_right q c.1) (ZMod q) d₀.1 * (α 0 0 : ZMod q))) *
          ((c.1 : ℂ) ^ (-(2 : ℤ)) * ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(2 : ℤ))) *
          (((y : ℂ) ^ s) * ((c.1 : ℂ) ^ (-(2 * s))) * ((((u ^ 2 + y ^ 2 : ℝ) : ℂ)) ^ (-s))) *
          Complex.exp (2 * π * Complex.I * (m : ℂ) *
            (((γ 0 0 : ℤ) : ℂ) / (c.1 : ℂ) - 1 / ((c.1 : ℂ) ^ 2 * ((u : ℂ) + (y : ℂ) * Complex.I)))))
      = conj (χ (-((c.1 : ℤ) * α 0 1 : ZMod q) +
            ZMod.castHom (dvd_mul_right q c.1) (ZMod q) d₀.1 * (α 0 0 : ZMod q))) *
          ((c.1 : ℂ) ^ (-(2 : ℤ)) * (c.1 : ℂ) ^ (-(2 * s))) * ((y : ℂ) ^ s) *
          ((u : ℂ) + (y : ℂ) * Complex.I) ^ (-(2 : ℤ)) * ((((u ^ 2 + y ^ 2 : ℝ) : ℂ)) ^ (-s)) *
          (Complex.exp (-2 * π * Complex.I * ((n : ℂ) / (q : ℂ)) * (x : ℂ)) *
            Complex.exp (2 * π * Complex.I * (m : ℂ) *
              (((γ 0 0 : ℤ) : ℂ) / (c.1 : ℂ) - 1 / ((c.1 : ℂ) ^ 2 * ((u : ℂ) + (y : ℂ) * Complex.I))))) := by ring
    _ = _ := by rw [hc_comb, hexp_prod]; ring

private lemma sum_cuspedResidue_eq_cuspedKloostermanSum {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (α : SL(2, ℤ)) (m : ℕ) (n : ℤ) (c : ℕ+) :
    (∑' d₀ : CuspedResidue q α c,
      conj (χ (-((c.1 : ℤ) * α 0 1 : ZMod q) +
          ZMod.castHom (dvd_mul_right q c.1) (ZMod q) d₀.1 * (α 0 0 : ZMod q))) *
        addCharMod c.1 ((m : ZMod c.1) * ((d₀.2.1.unit⁻¹ : (ZMod c.1)ˣ) : ZMod c.1)) *
        addCharMod (q * c.1) ((n : ZMod (q * c.1)) * d₀.1)) =
      cuspedKloostermanSum q χ α (m : ℤ) n c.1 := by
  classical
  have hqc : q * c.1 ≠ 0 := mul_ne_zero (NeZero.ne q) c.2.ne'
  have : NeZero c.1 := ⟨c.2.ne'⟩
  have : NeZero (q * c.1) := ⟨hqc⟩
  rw [tsum_fintype]
  unfold cuspedKloostermanSum generalizedKloosterman
  rw [dite_eq_right hqc]
  let P : ZMod (q * c.1) → Prop := fun d =>
    IsUnit (ZMod.castHom (dvd_mul_left c.1 q) (ZMod c.1) d) ∧
    ((c.1 : ℤ) * α 1 1 : ZMod q) - ZMod.castHom (dvd_mul_right q c.1) (ZMod q) d * (α 1 0 : ZMod q) = 0
  let F : ZMod (q * c.1) → ℂ := fun d =>
    if hd : IsUnit (ZMod.castHom (dvd_mul_left c.1 q) (ZMod c.1) d) then
      conj (χ (-((c.1 : ℤ) * α 0 1 : ZMod q) + ZMod.castHom (dvd_mul_right q c.1) (ZMod q) d * (α 0 0 : ZMod q))) *
        addCharMod c.1 ((m : ZMod c.1) * ((hd.unit⁻¹ : (ZMod c.1)ˣ) : ZMod c.1)) *
        addCharMod (q * c.1) ((n : ZMod (q * c.1)) * d)
    else 0
  have hsub : ∑ d : ZMod (q * c.1),
        (if hd : IsUnit (ZMod.castHom (dvd_mul_left c.1 q) (ZMod c.1) d) then
          (if ((c.1 : ℤ) * α 1 1 : ZMod q) - ZMod.castHom (dvd_mul_right q c.1) (ZMod q) d * (α 1 0 : ZMod q) = 0 then
            conj (χ (-((c.1 : ℤ) * α 0 1 : ZMod q) + ZMod.castHom (dvd_mul_right q c.1) (ZMod q) d * (α 0 0 : ZMod q)))
          else 0) *
            addCharMod c.1 ((((m : ℤ) : ZMod c.1)) * ((hd.unit⁻¹ : (ZMod c.1)ˣ) : ZMod c.1)) *
            addCharMod (q * c.1) ((n : ZMod (q * c.1)) * d)
        else 0) = ∑ d ∈ Finset.univ.filter P, F d := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    dsimp only [F, P]
    simp only [Int.cast_natCast]
    by_cases h1 : IsUnit (ZMod.castHom (dvd_mul_left c.1 q) (ZMod c.1) d)
    · by_cases h2 : (c.1 : ZMod q) * (α 1 1 : ZMod q) -
          ZMod.castHom (dvd_mul_right q c.1) (ZMod q) d * (α 1 0 : ZMod q) = 0
      · simp only [h1, h2, and_self, ↓reduceIte, ↓reduceDIte]
      · simp only [h1, h2, and_false, ↓reduceIte, ↓reduceDIte, zero_mul]
    · simp only [h1, false_and, ↓reduceIte, ↓reduceDIte]
  rw [hsub, Finset.sum_subtype (p := P) (Finset.univ.filter P) (fun d => by simp) F]
  exact Finset.sum_congr rfl fun d₀ _ => by simp only [F, d₀.2.1, ↓reduceDIte]

/-! ## 3. Exact Cusp-`α` Fourier Coefficient of `poincareWeight2Fun` (`Re(s) > 0`) -/

private lemma tsum_equiv_sum {ι α β : Type*} (e : ι ≃ α ⊕ β) (f : ι → ℂ) (hf : Summable f) :
    (∑' i, f i) = (∑' a, f (e.symm (Sum.inl a))) + (∑' b, f (e.symm (Sum.inr b))) := by
  rw [← Equiv.tsum_eq e.symm f]
  have h1 : Summable (fun a => f (e.symm (Sum.inl a))) :=
    ((Equiv.summable_iff e.symm).mpr hf).comp_injective Sum.inl_injective
  have h2 : Summable (fun b => f (e.symm (Sum.inr b))) :=
    ((Equiv.summable_iff e.symm).mpr hf).comp_injective Sum.inr_injective
  exact h1.tsum_sum h2

private lemma exists_summable_bound_Ico {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (m : ℕ)
    (α : SL(2, ℤ)) {y : ℝ} (hy : 0 < y) {s : ℂ} (hs : 0 < s.re) :
    ∃ M : PoincareBottomRow q → ℝ, Summable M ∧ (∀ r, 0 ≤ M r) ∧
      ∀ (r : PoincareBottomRow q) {x : ℝ}, x ∈ Ico (0 : ℝ) (q : ℝ) →
        ‖poincareWeight2Term q χ m (poincareRep r)
            (α • (⟨(x : ℂ) + (y : ℂ) * Complex.I, by simp [hy]⟩ : ℍ)) s *
          (UpperHalfPlane.denom (α : GL (Fin 2) ℝ)
            (⟨(x : ℂ) + (y : ℂ) * Complex.I, by simp [hy]⟩ : ℍ)) ^ (-(2 : ℤ))‖ ≤ M r := by
  let zf : ℝ → ℍ := fun x => ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simp [hy]⟩
  have hzf_cont : Continuous zf :=
    continuous_induced_rng.mpr (Complex.continuous_ofReal.add continuous_const)
  have hK : IsCompact (zf '' Icc (0 : ℝ) (q : ℝ)) := isCompact_Icc.image hzf_cont
  obtain ⟨A, B, hB, HABK⟩ := subset_verticalStrip_of_isCompact hK
  have hbase : Summable fun r : PoincareBottomRow q =>
      ‖(![(poincareRep r * α) 1 0, (poincareRep r * α) 1 1] : Fin 2 → ℤ)‖ ^ (-(2 + 2 * s.re)) :=
    (summable_bottomRowVec_rpow (q := q) α (s := 2 + 2 * s.re) (by linarith)).congr fun r => by
      rw [Real.rpow_neg (norm_nonneg _)]
  let C : ℝ := y ^ s.re * EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ^ (-(2 + 2 * s.re))
  have hC0 : 0 ≤ C := mul_nonneg (Real.rpow_nonneg hy.le _) (Real.rpow_nonneg (EisensteinSeries.r_pos _).le _)
  refine ⟨fun r => C * ‖(![(poincareRep r * α) 1 0, (poincareRep r * α) 1 1] : Fin 2 → ℤ)‖ ^ (-(2 + 2 * s.re)),
    hbase.mul_left C, fun r => mul_nonneg hC0 (Real.rpow_nonneg (norm_nonneg _) _), fun r x hx => ?_⟩
  refine (norm_poincareWeight2Term_slash_le q χ m (poincareRep r) α (zf x) s).trans ?_
  let v : Fin 2 → ℤ := ![(poincareRep r * α) 1 0, (poincareRep r * α) 1 1]
  have hden : ‖UpperHalfPlane.denom ((poincareRep r * α : SL(2, ℤ)) : GL (Fin 2) ℝ) (zf x)‖ =
      ‖(v 0 : ℂ) * ((zf x : ℍ) : ℂ) + (v 1 : ℂ)‖ := by rw [denom_sl2z_apply]; simp [v]
  have hbd := EisensteinSeries.summand_bound_of_mem_verticalStrip (k := 2 + 2 * s.re)
    (by linarith) v hB (HABK ⟨x, ⟨hx.1, hx.2.le⟩, rfl⟩)
  rw [hden, show (zf x).im = y by simp [zf]]
  calc y ^ s.re * ‖(v 0 : ℂ) * ((zf x : ℍ) : ℂ) + (v 1 : ℂ)‖ ^ (-(2 + 2 * s.re))
      ≤ y ^ s.re * (EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ^ (-(2 + 2 * s.re)) * ‖v‖ ^ (-(2 + 2 * s.re))) :=
        mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg hy.le _)
    _ = C * ‖v‖ ^ (-(2 + 2 * s.re)) := by simp only [C]; ring

open Classical in
/-- **Exact Cusp-`α` Bruhat Fourier Coefficient of `poincareWeight2Fun q χ m · s` (`Re(s) > 0`):**
For every `q ≥ 1`, even `χ`, `m ≥ 0`, `α ∈ SL(2, ℤ)`, `n : ℤ`, `y > 0`, and `s : ℂ` with `0 < s.re`:
`q⁻¹ ∫_0^q e(-(n/q) x) (P_{2,m}(·, s) ∣[2] α)(x + iy) dx` equals the exact `c = 0` term plus the
`c ≥ 1` series of `cuspedKloostermanSum q χ α m n c / c^(2 + 2s) * bruhatIntegralS y s (m / c²) (n / q)`. -/
theorem poincareWeight2Fun_cusp_fourierCoeff {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ (-1) = 1) (m : ℕ) (α : SL(2, ℤ)) (n : ℤ) {y : ℝ} (hy : 0 < y)
    {s : ℂ} (hs : 0 < s.re) :
    (q : ℂ)⁻¹ * (∫ x in Ico (0 : ℝ) (q : ℝ),
        Complex.exp (-2 * π * Complex.I * ((n : ℂ) / (q : ℂ)) * (x : ℂ)) *
          ((fun w => poincareWeight2Fun q χ m w s) ∣[(2 : ℤ)] α)
            ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simp [hy]⟩) =
      (if α ∈ Gamma0 q ∧ n = (q * m : ℤ) then
        conj (χ ((α 0 0 : ℤ) : ZMod q)) * ((y : ℂ) ^ s) * Complex.exp (-2 * π * (m : ℂ) * (y : ℂ))
      else 0) +
      (q : ℂ)⁻¹ * ((y : ℂ) ^ s) *
        ∑' c : ℕ+, (cuspedKloostermanSum q χ α (m : ℤ) n c.1 / ((c.1 : ℂ) ^ (2 + 2 * s))) *
          bruhatIntegralS y s ((m : ℝ) / (c.1 : ℝ) ^ 2) ((n : ℝ) / (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  let zf : ℝ → ℍ := fun x => ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simp [hy]⟩
  have hzf_cont : Continuous zf :=
    continuous_induced_rng.mpr (Complex.continuous_ofReal.add continuous_const)
  let e_n : ℝ → ℂ := fun x => Complex.exp (-2 * π * Complex.I * ((n : ℂ) / (q : ℂ)) * (x : ℂ))
  have he_norm : ∀ x : ℝ, ‖e_n x‖ = 1 := fun x => by
    rw [Complex.norm_exp]; simp [Complex.mul_re, Complex.mul_im]
  have he_cont : Continuous e_n := Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  let G : PoincareBottomRow q → ℝ → ℂ := fun r x =>
    e_n x * (poincareWeight2Term q χ m (poincareRep r) (α • zf x) s *
      (UpperHalfPlane.denom (α : GL (Fin 2) ℝ) (zf x)) ^ (-(2 : ℤ)))
  have hG_cont : ∀ r, Continuous (G r) := fun r => by
    have hact : Continuous fun x : ℝ => (poincareRep r • (α • zf x) : ℍ) :=
      (continuous_const_smul (poincareRep r : GL (Fin 2) ℝ)).comp
        ((continuous_const_smul (α : GL (Fin 2) ℝ)).comp hzf_cont)
    have hden1 : Continuous fun x : ℝ =>
        (UpperHalfPlane.denom (poincareRep r : GL (Fin 2) ℝ) ((α • zf x : ℍ) : ℂ)) ^ (-(2 : ℤ)) :=
      ((continuous_const.mul (UpperHalfPlane.continuous_coe.comp
        ((continuous_const_smul (α : GL (Fin 2) ℝ)).comp hzf_cont))).add continuous_const).zpow₀
        _ fun x => Or.inl (by simpa [denom_sl2z_apply] using UpperHalfPlane.denom_ne_zero (poincareRep r : GL (Fin 2) ℝ) (α • zf x))
    have hden2 : Continuous fun x : ℝ => (UpperHalfPlane.denom (α : GL (Fin 2) ℝ) (zf x)) ^ (-(2 : ℤ)) :=
      ((continuous_const.mul (UpperHalfPlane.continuous_coe.comp hzf_cont)).add continuous_const).zpow₀
        _ fun x => Or.inl (by simpa [denom_sl2z_apply] using UpperHalfPlane.denom_ne_zero (α : GL (Fin 2) ℝ) (zf x))
    have him : Continuous fun x : ℝ => (((poincareRep r • (α • zf x)).im : ℝ) : ℂ) ^ s :=
      Continuous.cpow (Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_im.comp hact))
        continuous_const fun x => Complex.mem_slitPlane_iff.mpr
          (Or.inl (by simp only [Complex.ofReal_re]; exact (poincareRep r • (α • zf x)).im_pos))
    have hexp : Continuous fun x : ℝ =>
        Complex.exp (2 * π * Complex.I * (m : ℂ) * ((poincareRep r • (α • zf x) : ℍ) : ℂ)) :=
      Complex.continuous_exp.comp (continuous_const.mul (UpperHalfPlane.continuous_coe.comp hact))
    unfold G poincareWeight2Term
    exact he_cont.mul ((((continuous_const.mul hden1).mul him).mul hexp).mul hden2)
  obtain ⟨M, hM_sum, hM_nn, hM_bd⟩ := exists_summable_bound_Ico χ m α hy hs
  have hG_bd : ∀ r {x}, x ∈ Ico (0 : ℝ) (q : ℝ) → ‖G r x‖ ≤ M r := fun r x hx => by
    rw [show ‖G r x‖ = ‖poincareWeight2Term q χ m (poincareRep r) (α • zf x) s *
      (UpperHalfPlane.denom (α : GL (Fin 2) ℝ) (zf x)) ^ (-(2 : ℤ))‖ by simp [G, he_norm]]
    exact hM_bd r hx
  have hsum_lint : (∑' r : PoincareBottomRow q, ∫⁻ x in Ico (0 : ℝ) (q : ℝ), ‖G r x‖ₑ) ≠ ⊤ := by
    have hle : ∀ r, ∫⁻ x in Ico (0 : ℝ) (q : ℝ), ‖G r x‖ₑ ≤ ENNReal.ofReal ((q : ℝ) * M r) := fun r => by
      calc ∫⁻ x in Ico (0 : ℝ) (q : ℝ), ‖G r x‖ₑ
          ≤ ∫⁻ _ in Ico (0 : ℝ) (q : ℝ), ENNReal.ofReal (M r) :=
            setLIntegral_mono' measurableSet_Ico fun x hx => by
              rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hG_bd r hx)
        _ = ENNReal.ofReal (M r) * volume (Ico (0 : ℝ) (q : ℝ)) := by rw [setLIntegral_const]
        _ = ENNReal.ofReal ((q : ℝ) * M r) := by
            rw [Real.volume_Ico, sub_zero, ← ENNReal.ofReal_mul (hM_nn r), mul_comm]
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun r => mul_nonneg hq_pos.le (hM_nn r)) (hM_sum.mul_left (q : ℝ))]
    exact ENNReal.ofReal_ne_top
  have hpoint : ∀ x : ℝ,
      e_n x * ((fun w => poincareWeight2Fun q χ m w s) ∣[(2 : ℤ)] α) (zf x) =
        ∑' r : PoincareBottomRow q, G r x := fun x => by
    rw [ModularForm.SL_slash_apply, poincareWeight2Fun, ← tsum_mul_right, ← tsum_mul_left]
  have hswap : (∫ x in Ico (0 : ℝ) (q : ℝ),
        e_n x * ((fun w => poincareWeight2Fun q χ m w s) ∣[(2 : ℤ)] α) (zf x)) =
      ∑' r : PoincareBottomRow q, ∫ x in Ico (0 : ℝ) (q : ℝ), G r x := by
    simp_rw [hpoint]; exact MeasureTheory.integral_tsum (fun r => (hG_cont r).aestronglyMeasurable) hsum_lint
  let I : PoincareBottomRow q → ℂ := fun r => ∫ x in Ico (0 : ℝ) (q : ℝ), G r x
  have hsummable_I : Summable I := by
    refine Summable.of_norm_bounded (hM_sum.mul_left (q : ℝ)) fun r => ?_
    have hbd_int := norm_setIntegral_le_of_norm_le_const (hs := (measure_Ico_lt_top (μ := (volume : Measure ℝ))))
      (C := M r) (f := G r) (fun x hx => hG_bd r hx)
    rw [Measure.real_def, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hq_pos.le, mul_comm] at hbd_int
    exact hbd_int
  let e_all := (cuspedBottomRowEquiv q α).trans (cuspedBottomRowEquivBruhat q α)
  have hreindex : (∑' r : PoincareBottomRow q, I r) =
      (∑' u : PLift (α ∈ Gamma0 q), I (e_all.symm (Sum.inl u))) +
      (∑' p : (Σ c : ℕ+, CuspedResidue q α c × ℤ), I (e_all.symm (Sum.inr p))) :=
    tsum_equiv_sum e_all I hsummable_I
  have hc0_sum : (q : ℂ)⁻¹ * (∑' u : PLift (α ∈ Gamma0 q),
        ∫ x in Ico (0 : ℝ) (q : ℝ), G (e_all.symm (Sum.inl u)) x) =
      if α ∈ Gamma0 q ∧ n = (q * m : ℤ) then
        conj (χ ((α 0 0 : ℤ) : ZMod q)) * ((y : ℂ) ^ s) * Complex.exp (-2 * π * (m : ℂ) * (y : ℂ))
      else 0 := by
    by_cases hα : α ∈ Gamma0 q
    · have : Unique (PLift (α ∈ Gamma0 q)) := ⟨⟨⟨hα⟩⟩, fun ⟨_⟩ => rfl⟩
      rw [tsum_fintype, Fintype.sum_unique]
      have hint_eq : ∀ x : ℝ,
          G (e_all.symm (Sum.inl ⟨hα⟩)) x =
            (conj (χ ((α 0 0 : ℤ) : ZMod q)) * ((y : ℂ) ^ s) * Complex.exp (-2 * π * (m : ℂ) * (y : ℂ))) *
              Complex.exp (2 * π * Complex.I * ((((q * m : ℤ) - n : ℤ) : ℂ) / (q : ℂ)) * (x : ℂ)) := fun x => by
        dsimp only [G, e_all]
        rw [Equiv.symm_trans_apply, poincareWeight2Term_cuspedRep hχ m α _ (zf x) s,
          cusped_c0_term_eq χ m hα (zf x) s, show (zf x).im = y by simp [zf]]
        simp only [e_n, zf]
        have hexp_split : Complex.exp (-2 * π * Complex.I * ((n : ℂ) / (q : ℂ)) * (x : ℂ)) *
            Complex.exp (2 * π * Complex.I * (m : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)) =
            Complex.exp (-2 * π * (m : ℂ) * (y : ℂ)) *
              Complex.exp (2 * π * Complex.I * ((((q * m : ℤ) - n : ℤ) : ℂ) / (q : ℂ)) * (x : ℂ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
          push_cast; field_simp [hqC]; ring_nf; rw [Complex.I_sq]; ring
        calc Complex.exp (-2 * π * Complex.I * ((n : ℂ) / (q : ℂ)) * (x : ℂ)) *
              (conj (χ ((α 0 0 : ℤ) : ZMod q)) * (y : ℂ) ^ s *
                Complex.exp (2 * π * Complex.I * (m : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)))
            = conj (χ ((α 0 0 : ℤ) : ZMod q)) * (y : ℂ) ^ s *
                (Complex.exp (-2 * π * Complex.I * ((n : ℂ) / (q : ℂ)) * (x : ℂ)) *
                  Complex.exp (2 * π * Complex.I * (m : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))) := by ring
          _ = _ := by rw [hexp_split]; ring
      simp_rw [hint_eq]
      rw [integral_const_mul, integral_Ico_q_exp_int ((q * m : ℤ) - n)]
      by_cases hn : n = (q * m : ℤ)
      · simp only [hα, hn, sub_self, and_self, ↓reduceIte]
        rw [mul_comm _ (q : ℂ), ← mul_assoc, inv_mul_cancel₀ hqC, one_mul]
      · have hsub0 : (q * m : ℤ) - n ≠ 0 := by omega
        simp only [hα, hn, hsub0, and_false, ↓reduceIte, mul_zero]
    · have : IsEmpty (PLift (α ∈ Gamma0 q)) := ⟨fun ⟨h⟩ => hα h⟩
      simp only [tsum_empty, mul_zero, hα, false_and, ↓reduceIte]
  have hsum_pos : Summable fun p : (Σ c : ℕ+, CuspedResidue q α c × ℤ) =>
      ∫ x in Ico (0 : ℝ) (q : ℝ), G (e_all.symm (Sum.inr p)) x :=
    ((Equiv.summable_iff e_all.symm).mpr hsummable_I).comp_injective Sum.inr_injective
  have hcpos_sum : (∑' p : (Σ c : ℕ+, CuspedResidue q α c × ℤ),
        ∫ x in Ico (0 : ℝ) (q : ℝ), G (e_all.symm (Sum.inr p)) x) =
      ((y : ℂ) ^ s) *
        ∑' c : ℕ+, (cuspedKloostermanSum q χ α (m : ℤ) n c.1 / ((c.1 : ℂ) ^ (2 + 2 * s))) *
          bruhatIntegralS y s ((m : ℝ) / (c.1 : ℝ) ^ 2) ((n : ℝ) / (q : ℝ)) := by
    rw [hsum_pos.tsum_sigma, ← tsum_mul_left]
    refine tsum_congr fun c => ?_
    have hsum_c : Summable fun p : CuspedResidue q α c × ℤ =>
        ∫ x in Ico (0 : ℝ) (q : ℝ), G (e_all.symm (Sum.inr ⟨c, p⟩)) x :=
      hsum_pos.comp_injective sigma_mk_injective
    rw [hsum_c.tsum_prod]
    have hinner : ∀ d₀ : CuspedResidue q α c,
        (∑' l : ℤ, ∫ x in Ico (0 : ℝ) (q : ℝ), G (e_all.symm (Sum.inr ⟨c, d₀, l⟩)) x) =
          (conj (χ (-((c.1 : ℤ) * α 0 1 : ZMod q) +
              ZMod.castHom (dvd_mul_right q c.1) (ZMod q) d₀.1 * (α 0 0 : ZMod q))) *
            addCharMod c.1 ((m : ZMod c.1) * ((d₀.2.1.unit⁻¹ : (ZMod c.1)ˣ) : ZMod c.1)) *
            addCharMod (q * c.1) ((n : ZMod (q * c.1)) * d₀.1)) *
            (((y : ℂ) ^ s) / ((c.1 : ℂ) ^ (2 + 2 * s))) *
            bruhatIntegralS y s ((m : ℝ) / (c.1 : ℝ) ^ 2) ((n : ℝ) / (q : ℝ)) := fun d₀ => by
      have hterm_l : ∀ l : ℤ,
          (∫ x in Ico (0 : ℝ) (q : ℝ), G (e_all.symm (Sum.inr ⟨c, d₀, l⟩)) x) =
            ((conj (χ (-((c.1 : ℤ) * α 0 1 : ZMod q) +
                ZMod.castHom (dvd_mul_right q c.1) (ZMod q) d₀.1 * (α 0 0 : ZMod q))) *
              addCharMod c.1 ((m : ZMod c.1) * ((d₀.2.1.unit⁻¹ : (ZMod c.1)ˣ) : ZMod c.1)) *
              addCharMod (q * c.1) ((n : ZMod (q * c.1)) * d₀.1)) *
              (((y : ℂ) ^ s) / ((c.1 : ℂ) ^ (2 + 2 * s)))) *
              ∫ x in Ico (0 : ℝ) (q : ℝ),
                bruhatIntegrandS y s ((m : ℝ) / (c.1 : ℝ) ^ 2) ((n : ℝ) / (q : ℝ))
                  (x + (d₀.1.val : ℝ) / (c.1 : ℝ) + (l : ℝ) * (q : ℝ)) := fun l => by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ico fun x _ => ?_
        dsimp only [G, e_all]
        rw [Equiv.symm_trans_apply, poincareWeight2Term_cuspedRep hχ m α _ (zf x) s]
        exact cusped_bruhat_integrand_eq χ m α n hy s c d₀ l x
      simp_rw [hterm_l]
      rw [tsum_mul_left, tsum_integral_Ico_q_shift_eq_integral
        (integrable_bruhatIntegrandS hy (by positivity) ((n : ℝ) / (q : ℝ)) (by linarith))
        ((d₀.1.val : ℝ) / (c.1 : ℝ)), bruhatIntegralS]
    simp_rw [hinner]
    rw [tsum_mul_right, tsum_mul_right, sum_cuspedResidue_eq_cuspedKloostermanSum]
    ring
  rw [hswap, hreindex, mul_add, hc0_sum, hcpos_sum]
  ring

/-! ## 4. Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: exact `n = 0` cusp-`1` Fourier coefficient of `poincareWeight2Fun 5 χ 1 · 1`
for every even character `χ` mod `5` (`c = 0` term vanishes since `0 ≠ 5 * 1`). -/
example (χ : DirichletCharacter ℂ 5) (hχ : χ (-1) = 1) :
    (5 : ℂ)⁻¹ * (∫ x in Ico (0 : ℝ) (5 : ℝ),
        Complex.exp (-2 * π * Complex.I * ((0 : ℂ) / (5 : ℂ)) * (x : ℂ)) *
          ((fun w => poincareWeight2Fun 5 χ 1 w 1) ∣[(2 : ℤ)] (1 : SL(2, ℤ)))
            ⟨(x : ℂ) + (1 : ℂ) * Complex.I, by simp⟩) =
      (5 : ℂ)⁻¹ * ((1 : ℂ) ^ (1 : ℂ)) *
        ∑' c : ℕ+, (cuspedKloostermanSum 5 χ 1 1 0 c.1 / ((c.1 : ℂ) ^ (2 + 2 * (1 : ℂ)))) *
          bruhatIntegralS 1 1 (1 / (c.1 : ℝ) ^ 2) ((0 : ℝ) / (5 : ℝ)) := by
  simpa using poincareWeight2Fun_cusp_fourierCoeff (q := 5) hχ 1 1 0 zero_lt_one (s := 1) (by norm_num)

end Foundations.LibGL2.Weight2Petersson
