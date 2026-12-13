/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-GL2` :
Exact Fourier expansion of the holomorphic Poincaré series `P_{m,χ}` and `P_m` via the Bruhat
decomposition of `Γ̄_∞ \ Γ̄₀(q)`, periodization unfolding `∑_{l ∈ ℤ} ∫_0^1 → ∫_ℝ`, and the
`J_{k-1}` Bessel Bruhat-cell integral (`besselJ_bruhat_integral`).
-/
import Foundations.LibGL2.BesselIntegral
import Foundations.LibGL2.HeckeOperators
import Foundations.LibGL2.Kloosterman
import Foundations.LibGL2.PoincareSeries

set_option autoImplicit false

namespace Foundations.LibGL2

open MeasureTheory Complex UpperHalfPlane ModularForm ModularGroup CongruenceSubgroup
open Matrix.SpecialLinearGroup Filter Set FormalMath.ModularForms
open scoped MatrixGroups Modular ModularForm Topology ENNReal NNReal Real ComplexConjugate
open scoped BigOperators

/-! ## 1. Bruhat Decomposition of `PoincareBottomRow q` -/

/-- Positive multiples of the level `q`. -/
abbrev PosMult (q : ℕ) : Type := {c : ℕ // 0 < c ∧ q ∣ c}

private lemma sigma_bruhat_ext {q : ℕ} {c₁ c₂ : PosMult q} (hc : c₁ = c₂)
    {p₁ : (ZMod c₁.1)ˣ × ℤ} {p₂ : (ZMod c₂.1)ˣ × ℤ}
    (h1 : (p₁.1.val.val : ℤ) = (p₂.1.val.val : ℤ)) (h2 : p₁.2 = p₂.2) :
    (⟨c₁, p₁⟩ : Σ c : PosMult q, (ZMod c.1)ˣ × ℤ) = ⟨c₂, p₂⟩ := by
  subst hc
  have : NeZero c₁.1 := ⟨c₁.2.1.ne'⟩
  congr 1
  exact Prod.ext (Units.ext (ZMod.val_injective c₁.1 (by exact_mod_cast h1))) h2

/-- Bruhat decomposition bijection
`Γ̄_∞ \ Γ̄₀(q) ≃ {1} ⊔ ⨆_{c > 0, q ∣ c} (ℤ/cℤ)ˣ × ℤ`
sending `(0, 1)` to `Sum.inl ()` and `(c, d)` (`c > 0`) to `(c, d mod c, d / c)`. -/
noncomputable def poincareBottomRowEquivBruhat (q : ℕ) :
    PoincareBottomRow q ≃ Unit ⊕ (Σ c : PosMult q, (ZMod c.1)ˣ × ℤ) where
  toFun r :=
    if h0 : r.1.1 = 0 then Sum.inl ()
    else
      have hc_pos : 0 < r.1.1 := by
        rcases r.2.2.2 with hpos | ⟨hc0, _⟩
        · exact hpos
        · exact absurd hc0 h0
      let cN : ℕ := r.1.1.toNat
      have hcN_pos : 0 < cN := by omega
      have hcN_coe : (cN : ℤ) = r.1.1 := Int.toNat_of_nonneg hc_pos.le
      have hq_dvd : q ∣ cN := Int.ofNat_dvd.mp (hcN_coe ▸ r.2.1)
      have hunit : IsUnit (r.1.2 : ZMod cN) := by
        obtain ⟨a, b, hab⟩ := r.2.2.1
        have hcast := congrArg (Int.cast (R := ZMod cN)) hab; rw [← hcN_coe] at hcast
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
          zero_add, Int.cast_one] at hcast
        exact isUnit_iff_exists_inv.mpr ⟨(b : ZMod cN), by rw [mul_comm]; exact hcast⟩
      Sum.inr ⟨⟨cN, hcN_pos, hq_dvd⟩, hunit.unit, r.1.2 / r.1.1⟩
  invFun
    | Sum.inl () => poincareBottomRowOne q
    | Sum.inr ⟨c, d₀, l⟩ =>
      have : NeZero c.1 := ⟨c.2.1.ne'⟩
      let d : ℤ := (d₀.val.val : ℤ) + l * (c.1 : ℤ)
      have hcop : IsCoprime (c.1 : ℤ) d := by
        have h1 : IsCoprime (d₀.val.val : ℤ) (c.1 : ℤ) := by
          have hu : IsUnit ((d₀.val.val : ℕ) : ZMod c.1) := by simpa only [ZMod.natCast_zmod_val] using d₀.isUnit
          exact_mod_cast ((ZMod.isUnit_iff_coprime _ _).mp hu).isCoprime
        simpa [d, mul_comm l (c.1 : ℤ)] using (h1.symm).add_mul_left_right l
      ⟨((c.1 : ℤ), d), Int.ofNat_dvd.mpr c.2.2, hcop,
        Or.inl (show (0 : ℤ) < (c.1 : ℤ) by exact_mod_cast c.2.1)⟩
  left_inv r := by
    apply Subtype.ext
    by_cases h0 : r.1.1 = 0
    · simp only [h0, ↓reduceDIte, poincareBottomRowOne]
      rcases r.2.2.2 with hpos | ⟨_, hd⟩
      · omega
      · exact Prod.ext h0.symm hd.symm
    · simp only [h0, ↓reduceDIte]
      have hc_pos : 0 < r.1.1 := r.2.2.2.resolve_right fun h => h0 h.1
      have hcN_coe : (r.1.1.toNat : ℤ) = r.1.1 := Int.toNat_of_nonneg hc_pos.le
      have : NeZero r.1.1.toNat := ⟨by omega⟩
      have hval : (((r.1.2 : ZMod r.1.1.toNat).val : ℕ) : ℤ) = r.1.2 % r.1.1 := by
        have hm_nn : 0 ≤ r.1.2 % r.1.1 := Int.emod_nonneg _ hc_pos.ne'
        have hm_lt : (r.1.2 % r.1.1).toNat < r.1.1.toNat := by have := Int.emod_lt_of_pos r.1.2 hc_pos; omega
        have h1 : (r.1.2 : ZMod r.1.1.toNat) = ((r.1.2 % (r.1.1.toNat : ℤ)) : ZMod r.1.1.toNat) :=
          (ZMod.intCast_mod r.1.2 r.1.1.toNat).symm
        rw [hcN_coe, ← Int.toNat_of_nonneg hm_nn, Int.cast_natCast] at h1
        rw [h1, ZMod.val_natCast_of_lt hm_lt, Int.toNat_of_nonneg hm_nn]
      apply Prod.ext hcN_coe
      have hmod : (((r.1.2 : ZMod r.1.1.toNat).val : ℕ) : ℤ) + r.1.2 / r.1.1 * (r.1.1.toNat : ℤ) =
          r.1.2 % r.1.1 + r.1.1 * (r.1.2 / r.1.1) := by rw [hval, hcN_coe]; ring
      simpa only [IsUnit.unit_spec] using hmod.trans (Int.emod_add_mul_ediv r.1.2 r.1.1)
  right_inv s := by
    rcases s with ⟨⟩ | ⟨c, d₀, l⟩
    · simp [poincareBottomRowOne]
    · have hc_ne : (c.1 : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr c.2.1.ne'
      have : NeZero c.1 := ⟨c.2.1.ne'⟩
      simp only [hc_ne, ↓reduceDIte]
      have htoNat : (c.1 : ℤ).toNat = c.1 := Int.toNat_natCast c.1
      have hdiv : ((d₀.val.val : ℤ) + l * (c.1 : ℤ)) / (c.1 : ℤ) = l := by
        rw [Int.add_mul_ediv_right _ _ hc_ne,
          Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by exact_mod_cast d₀.val.val_lt), zero_add]
      refine congrArg Sum.inr (sigma_bruhat_ext (Subtype.ext htoNat) ?_ hdiv)
      simp only [IsUnit.unit_spec]
      have hm_lt : d₀.val.val < (c.1 : ℤ).toNat := by rw [htoNat]; exact d₀.val.val_lt
      have hcast : (((d₀.val.val : ℤ) + l * (c.1 : ℤ) : ℤ) : ZMod (c.1 : ℤ).toNat) =
          (d₀.val.val : ZMod (c.1 : ℤ).toNat) := by
        rw [Int.cast_add, Int.cast_mul, Int.cast_natCast,
          show ((c.1 : ℤ) : ZMod (c.1 : ℤ).toNat) = 0 by
            rw [← htoNat, Int.cast_natCast, ZMod.natCast_self],
          mul_zero, add_zero]
      rw [hcast, ZMod.val_natCast_of_lt hm_lt]

/-- Bruhat identity for any `γ ∈ SL(2, ℤ)` with `c = γ 1 0 ≠ 0`:
`γ • z = a/c - 1 / (c * (c * z + d))`. -/
lemma sl2z_bruhat_smul (γ : SL(2, ℤ)) (hc : γ 1 0 ≠ 0) (z : ℍ) :
    ((γ • z : ℍ) : ℂ) =
      ((γ 0 0 : ℤ) : ℂ) / ((γ 1 0 : ℤ) : ℂ) -
        1 / (((γ 1 0 : ℤ) : ℂ) * (((γ 1 0 : ℤ) : ℂ) * (z : ℂ) + ((γ 1 1 : ℤ) : ℂ))) := by
  have hcC : ((γ 1 0 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hden_ne : ((γ 1 0 : ℤ) : ℂ) * (z : ℂ) + ((γ 1 1 : ℤ) : ℂ) ≠ 0 := by
    rw [← denom_sl2z_apply]; exact UpperHalfPlane.denom_ne_zero _ z
  have hdet : ((γ 0 0 : ℤ) : ℂ) * ((γ 1 1 : ℤ) : ℂ) - ((γ 0 1 : ℤ) : ℂ) * ((γ 1 0 : ℤ) : ℂ) = 1 := by
    have h := γ.2; rw [Matrix.det_fin_two] at h; exact_mod_cast h
  have hnum : ((γ • z : ℍ) : ℂ) =
      (((γ 0 0 : ℤ) : ℂ) * (z : ℂ) + ((γ 0 1 : ℤ) : ℂ)) /
        (((γ 1 0 : ℤ) : ℂ) * (z : ℂ) + ((γ 1 1 : ℤ) : ℂ)) := by
    change (((γ : GL (Fin 2) ℝ) • z : ℍ) : ℂ) = _
    rw [UpperHalfPlane.coe_smul_of_det_pos (by simp)]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom]
  rw [hnum]
  have hcd_ne : ((γ 1 0 : ℤ) : ℂ) * (((γ 1 0 : ℤ) : ℂ) * (z : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ≠ 0 :=
    mul_ne_zero hcC hden_ne
  rw [div_sub_div _ _ hcC hcd_ne, div_eq_div_iff hden_ne (mul_ne_zero hcC hcd_ne)]
  linear_combination -hdet * (((γ 1 0 : ℤ) : ℂ) * (((γ 1 0 : ℤ) : ℂ) * (z : ℂ) + ((γ 1 1 : ℤ) : ℂ)))

/-! ## 2. Periodization Unfolding `∑' l : ℤ, ∫_0^1 F(x + a + l) = ∫_ℝ F` & Orthogonality -/

private lemma integral_Ico_exp_nonzero_int (r : ℤ) (hr : r ≠ 0) :
    (∫ x in (0 : ℝ)..1, Complex.exp (2 * π * Complex.I * (r : ℂ) * (x : ℂ))) = 0 := by
  set c : ℂ := 2 * π * Complex.I * (r : ℂ)
  have hc_ne : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (Int.cast_ne_zero.mpr hr)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c) (Complex.exp (c * (x : ℂ))) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
    simpa [mul_div_cancel_right₀ _ hc_ne] using h1.cexp.div_const c
  have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (c * (t : ℂ))) volume 0 1 :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hexp1 : Complex.exp c = 1 := by
    rw [show c = (r : ℂ) * (2 * π * Complex.I) by simp [c]; ring]
    exact Complex.exp_int_mul_two_pi_mul_I r
  simp [hexp1, one_div]

/-- Exact orthogonality of `e((m - n)(x + i))` on `x ∈ [0, 1)`. -/
private lemma integral_Ico_exp_sub_eq (m n : ℕ) :
    (∫ x in Ico (0 : ℝ) 1,
      Complex.exp (-2 * π * Complex.I * (n : ℂ) * ((x : ℂ) + Complex.I)) *
        Complex.exp (2 * π * Complex.I * (m : ℂ) * ((x : ℂ) + Complex.I))) =
      if m = n then (1 : ℂ) else 0 := by
  have hsimp : ∀ x : ℝ,
      Complex.exp (-2 * π * Complex.I * (n : ℂ) * ((x : ℂ) + Complex.I)) *
          Complex.exp (2 * π * Complex.I * (m : ℂ) * ((x : ℂ) + Complex.I)) =
        Complex.exp (2 * π * ((n : ℂ) - (m : ℂ))) *
          Complex.exp (2 * π * Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (x : ℂ)) := by
    intro x
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
    push_cast; linear_combination (2 * π * ((m : ℂ) - (n : ℂ))) * Complex.I_sq
  simp_rw [hsimp]
  rw [integral_const_mul, MeasureTheory.integral_Ico_eq_integral_Ioo,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  by_cases hmn : m = n
  · subst hmn; simp
  · simp only [hmn, ↓reduceIte, integral_Ico_exp_nonzero_int ((m : ℤ) - (n : ℤ)) (by omega), mul_zero]

/-- Periodization unfolding on `ℝ`: for any `F ∈ L¹(ℝ)` and any shift `a ∈ ℝ`,
`∑' l : ℤ, ∫ x in Ico 0 1, F (x + a + l) = ∫ u : ℝ, F u`. -/
lemma tsum_integral_Ico_shift_eq_integral {F : ℝ → ℂ} (hF : Integrable F volume) (a : ℝ) :
    (∑' l : ℤ, ∫ x in Ico (0 : ℝ) 1, F (x + a + (l : ℝ))) = ∫ u : ℝ, F u := by
  have hpiece : ∀ l : ℤ,
      (∫ x in Ico (0 : ℝ) 1, F (x + a + (l : ℝ))) =
        ∫ u in Ico (a + (l : ℝ)) (a + (l : ℝ) + 1), F u := fun l => by
    have hshift : (fun x : ℝ => x + (a + (l : ℝ))) '' Ico (0 : ℝ) 1 =
        Ico (a + (l : ℝ)) (a + (l : ℝ) + 1) := by
      ext u; simp only [Set.mem_image, Set.mem_Ico]
      constructor
      · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩; constructor <;> linarith
      · intro ⟨hu0, hu1⟩; refine ⟨u - (a + (l : ℝ)), ⟨by linarith, by linarith⟩, by ring⟩
    have hstep := (MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) (a + (l : ℝ))).setIntegral_image_emb
      (MeasurableEquiv.addRight (a + (l : ℝ))).measurableEmbedding F (Ico (0 : ℝ) 1)
    rw [hshift] at hstep
    rw [hstep]
    refine setIntegral_congr_fun measurableSet_Ico fun x _ => ?_
    congr 1; ring
  simp_rw [hpiece]
  have hcov : (⋃ l : ℤ, Ico (a + (l : ℝ)) (a + (l : ℝ) + 1)) = Set.univ := by
    ext u; simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_univ, iff_true]
    exact ⟨⌊u - a⌋, by linarith [Int.floor_le (u - a)], by linarith [Int.lt_floor_add_one (u - a)]⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun l : ℤ => Ico (a + (l : ℝ)) (a + (l : ℝ) + 1)) := by
    intro l₁ l₂ hne; refine Set.disjoint_left.mpr fun u hu₁ hu₂ => hne ?_
    have h1 : l₁ < l₂ + 1 := by exact_mod_cast (by linarith [hu₁.1, hu₂.2] : (l₁ : ℝ) < (l₂ : ℝ) + 1)
    have h2 : l₂ < l₁ + 1 := by exact_mod_cast (by linarith [hu₂.1, hu₁.2] : (l₂ : ℝ) < (l₁ : ℝ) + 1)
    omega
  rw [← MeasureTheory.integral_iUnion (fun _ => measurableSet_Ico) hdisj hF.integrableOn, hcov,
    Measure.restrict_univ]

/-! ## 3. Uniform Summability & Bruhat-Term Evaluation for `P_{m,χ}` -/

/-- Elementary uniform comparison `(c x + d)² + c² ≥ (1/3)(c² + d²)` for `x ∈ [0, 1]`. -/
private lemma bottom_denom_sq_ge_third {c d x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 / 3 : ℝ) * (c ^ 2 + d ^ 2) ≤ (c * x + d) ^ 2 + c ^ 2 := by
  have hx2 : x ^ 2 ≤ 1 := by nlinarith
  have h1 : d ^ 2 ≤ 2 * (c * x + d) ^ 2 + 2 * (c * x) ^ 2 := by nlinarith [sq_nonneg (c * x + d + c * x)]
  have h2 : (c * x) ^ 2 ≤ c ^ 2 := by rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg c) hx2
  linarith [sq_nonneg (c * x + d)]

/-- Uniform domination of `e(-n(x+i)) · poincareTerm γ_r (x+i)` for `x ∈ [0, 1)`. -/
private lemma norm_fourier_poincareTerm_le {q k m n : ℕ} (χ : DirichletCharacter ℂ q)
    (r : PoincareBottomRow q) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    ‖Complex.exp (-2 * π * Complex.I * (n : ℂ) * ((x : ℂ) + Complex.I)) *
        poincareTerm q k χ m (poincareRep r) ⟨(x : ℂ) + Complex.I, by simp⟩‖ ≤
      Real.exp (2 * π * (n : ℝ)) * (Real.sqrt 3) ^ k *
        ‖((r.1.1 : ℂ) * Complex.I + (r.1.2 : ℂ))‖ ^ (-(k : ℝ)) := by
  let z : ℍ := ⟨(x : ℂ) + Complex.I, by simp⟩
  have h1 : ‖Complex.exp (-2 * π * Complex.I * (n : ℂ) * ((x : ℂ) + Complex.I))‖ =
      Real.exp (2 * π * (n : ℝ)) := by
    rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]
  have h2 := norm_poincareTerm_le_exp (q := q) (k := k) (χ := χ) (m := m) (poincareRep r) z
  have hexp_le : Real.exp (-2 * π * (m : ℝ) * (poincareRep r • z).im) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      have hpos : 0 ≤ 2 * π * (m : ℝ) * (poincareRep r • z).im := by
        have := (poincareRep r • z).im_pos; positivity
      linarith)
  have hden_r : UpperHalfPlane.denom ((poincareRep r : SL(2, ℤ)) : GL (Fin 2) ℝ) z =
      (r.1.1 : ℂ) * (z : ℂ) + (r.1.2 : ℂ) := by
    rw [denom_sl2z_apply, poincareRep_10, poincareRep_11]
  have hnorm_z : ‖(r.1.1 : ℂ) * (z : ℂ) + (r.1.2 : ℂ)‖ ^ 2 = ((r.1.1 : ℝ) * x + (r.1.2 : ℝ)) ^ 2 + (r.1.1 : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [z, Complex.mul_re, Complex.mul_im]; ring
  have hnorm_I : ‖(r.1.1 : ℂ) * Complex.I + (r.1.2 : ℂ)‖ ^ 2 = (r.1.1 : ℝ) ^ 2 + (r.1.2 : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [Complex.mul_re, Complex.mul_im]; ring
  have hne_I : ‖(r.1.1 : ℂ) * Complex.I + (r.1.2 : ℂ)‖ ≠ 0 := by
    rw [norm_ne_zero_iff]; intro h0
    rcases r.2.2.2 with hpos | ⟨hc0, hd1⟩
    · have := congrArg Complex.im h0; simp at this; omega
    · simp [hc0, hd1] at h0
  have hpos_I : 0 < ‖(r.1.1 : ℂ) * Complex.I + (r.1.2 : ℂ)‖ := lt_of_le_of_ne (norm_nonneg _) hne_I.symm
  have hpos_z : 0 < ‖(r.1.1 : ℂ) * (z : ℂ) + (r.1.2 : ℂ)‖ := by
    rw [← hden_r]; exact norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero _ z)
  have hcomp : ‖(r.1.1 : ℂ) * Complex.I + (r.1.2 : ℂ)‖ / Real.sqrt 3 ≤
      ‖(r.1.1 : ℂ) * (z : ℂ) + (r.1.2 : ℂ)‖ := by
    have hcomp_sq : (‖(r.1.1 : ℂ) * Complex.I + (r.1.2 : ℂ)‖ / Real.sqrt 3) ^ 2 ≤
        ‖(r.1.1 : ℂ) * (z : ℂ) + (r.1.2 : ℂ)‖ ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hnorm_I, hnorm_z, div_eq_inv_mul]
      simpa [one_div] using bottom_denom_sq_ge_third (c := (r.1.1 : ℝ)) (d := (r.1.2 : ℝ)) hx.1 hx.2.le
    have h0 : 0 ≤ ‖(r.1.1 : ℂ) * Complex.I + (r.1.2 : ℂ)‖ / Real.sqrt 3 := by positivity
    nlinarith [hpos_z]
  have hinv_k : ‖(r.1.1 : ℂ) * (z : ℂ) + (r.1.2 : ℂ)‖ ^ (-(k : ℤ)) ≤
      (Real.sqrt 3) ^ k * ‖(r.1.1 : ℂ) * Complex.I + (r.1.2 : ℂ)‖ ^ (-(k : ℝ)) := by
    rw [zpow_neg, zpow_natCast, Real.rpow_neg hpos_I.le, Real.rpow_natCast]
    have hpow := pow_le_pow_left₀ (by positivity) hcomp k
    rw [div_pow] at hpow
    simpa [inv_div, div_eq_mul_inv] using inv_anti₀ (by positivity) hpow
  rw [norm_mul, h1]
  have hterm_le : ‖poincareTerm q k χ m (poincareRep r) z‖ ≤
      (Real.sqrt 3) ^ k * ‖(r.1.1 : ℂ) * Complex.I + (r.1.2 : ℂ)‖ ^ (-(k : ℝ)) :=
    h2.trans ((mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans (by rw [mul_one, hden_r]; exact hinv_k))
  calc Real.exp (2 * π * (n : ℝ)) * ‖poincareTerm q k χ m (poincareRep r) z‖
      ≤ Real.exp (2 * π * (n : ℝ)) * ((Real.sqrt 3) ^ k *
          ‖(r.1.1 : ℂ) * Complex.I + (r.1.2 : ℂ)‖ ^ (-(k : ℝ))) := by gcongr
    _ = _ := by ring

/-- Pointwise Bruhat factorization of the Fourier integrand for any `γ ∈ SL(2, ℤ)`
with bottom row `(c, d₀ + l*c)`. -/
private lemma bruhat_fourier_integrand_matrix {q k m n : ℕ} (χ : DirichletCharacter ℂ q)
    (c : PosMult q) (d₀ : (ZMod c.1)ˣ) (l : ℤ) (x : ℝ) (γ : SL(2, ℤ))
    (h10 : γ 1 0 = (c.1 : ℤ)) (h11 : γ 1 1 = (d₀.val.val : ℤ) + l * (c.1 : ℤ)) :
    let u : ℝ := x + ((d₀.val.val : ℝ) / (c.1 : ℝ)) + (l : ℝ)
    Complex.exp (-2 * π * Complex.I * (n : ℂ) * ((x : ℂ) + Complex.I)) *
        poincareTerm q k χ m γ ⟨(x : ℂ) + Complex.I, by simp⟩ =
      (conj (χ ((d₀.val.val : ℕ) : ZMod q)) *
          addCharMod c.1 ((m : ZMod c.1) * ((d₀⁻¹ : (ZMod c.1)ˣ) : ZMod c.1) +
            (n : ZMod c.1) * (d₀ : ZMod c.1))) *
        ((c.1 : ℂ) ^ (-(k : ℤ)) * (((u : ℂ) + Complex.I) ^ (-(k : ℤ)) *
          Complex.exp (-2 * π * Complex.I *
            (((m : ℝ) / (c.1 : ℝ) ^ 2 : ℝ) / ((u : ℂ) + Complex.I) +
              (n : ℝ) * ((u : ℂ) + Complex.I))))) := by
  intro u
  have : NeZero c.1 := ⟨c.2.1.ne'⟩
  have hcC : (c.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr c.2.1.ne'
  have huI_ne : (u : ℂ) + Complex.I ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this
  let z : ℍ := ⟨(x : ℂ) + Complex.I, by simp⟩
  have hchi_eq : χ ((γ 1 1 : ℤ) : ZMod q) = χ ((d₀.val.val : ℕ) : ZMod q) := by
    congr 1; rw [h11]; obtain ⟨t, ht⟩ := c.2.2; push_cast [ht]; simp
  have ha_mod : ((γ 0 0 : ℤ) : ZMod c.1) = ((d₀⁻¹ : (ZMod c.1)ˣ) : ZMod c.1) := by
    have hdet := γ.2; rw [Matrix.det_fin_two, h10, h11] at hdet
    have hcast := congrArg (Int.cast (R := ZMod c.1)) hdet
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast, ZMod.natCast_self,
      mul_zero, add_zero, sub_zero, Int.cast_one, ZMod.natCast_zmod_val] at hcast
    calc ((γ 0 0 : ℤ) : ZMod c.1)
        = (((γ 0 0 : ℤ) : ZMod c.1) * (d₀ : ZMod c.1)) * ((d₀⁻¹ : (ZMod c.1)ˣ) : ZMod c.1) := by
            rw [mul_assoc, Units.mul_inv, mul_one]
      _ = ((d₀⁻¹ : (ZMod c.1)ˣ) : ZMod c.1) := by rw [hcast, one_mul]
  have hden : UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z = (c.1 : ℂ) * ((u : ℂ) + Complex.I) := by
    rw [denom_sl2z_apply, h10, h11]
    simp only [z, u, Int.cast_natCast, Int.cast_add, Int.cast_mul, Complex.ofReal_add,
      Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_intCast]
    field_simp [hcC]; ring
  have hden_zpow : (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z) ^ (-(k : ℤ)) =
      (c.1 : ℂ) ^ (-(k : ℤ)) * ((u : ℂ) + Complex.I) ^ (-(k : ℤ)) := by rw [hden, mul_zpow]
  have hbruhat : ((γ • z : ℍ) : ℂ) =
      ((γ 0 0 : ℤ) : ℂ) / (c.1 : ℂ) - 1 / ((c.1 : ℂ) ^ 2 * ((u : ℂ) + Complex.I)) := by
    have h := sl2z_bruhat_smul γ (by rw [h10]; exact Int.natCast_ne_zero.mpr c.2.1.ne') z
    have hczd : ((γ 1 0 : ℤ) : ℂ) * (z : ℂ) + ((γ 1 1 : ℤ) : ℂ) = (c.1 : ℂ) * ((u : ℂ) + Complex.I) := by
      rw [← denom_sl2z_apply, hden]
    rw [h, hczd, h10]; push_cast; ring
  have hexp_a : Complex.exp (2 * π * Complex.I * (m : ℂ) * (((γ 0 0 : ℤ) : ℂ) / (c.1 : ℂ))) =
      addCharMod c.1 ((m : ZMod c.1) * ((d₀⁻¹ : (ZMod c.1)ˣ) : ZMod c.1)) := by
    rw [← ha_mod, show (m : ZMod c.1) * ((γ 0 0 : ℤ) : ZMod c.1) = (((m : ℤ) * (γ 0 0 : ℤ) : ℤ) : ZMod c.1) by
      push_cast; rfl, addCharMod_intCast c.2.1.ne']
    congr 1; push_cast; ring
  have hexp_d : Complex.exp (2 * π * Complex.I * (n : ℂ) * (((γ 1 1 : ℤ) : ℂ) / (c.1 : ℂ))) =
      addCharMod c.1 ((n : ZMod c.1) * (d₀ : ZMod c.1)) := by
    have hd_mod : ((γ 1 1 : ℤ) : ZMod c.1) = (d₀ : ZMod c.1) := by rw [h11]; simp
    rw [← hd_mod, show (n : ZMod c.1) * ((γ 1 1 : ℤ) : ZMod c.1) = (((n : ℤ) * (γ 1 1 : ℤ) : ℤ) : ZMod c.1) by
      push_cast; rfl, addCharMod_intCast c.2.1.ne']
    congr 1; push_cast; ring
  have haddChar : addCharMod c.1 ((m : ZMod c.1) * ((d₀⁻¹ : (ZMod c.1)ˣ) : ZMod c.1) +
      (n : ZMod c.1) * (d₀ : ZMod c.1)) =
      Complex.exp (2 * π * Complex.I * (m : ℂ) * (((γ 0 0 : ℤ) : ℂ) / (c.1 : ℂ))) *
        Complex.exp (2 * π * Complex.I * (n : ℂ) * (((γ 1 1 : ℤ) : ℂ) / (c.1 : ℂ))) := by
    rw [addCharMod_add, hexp_a, hexp_d]
  have hz_eq : ((x : ℂ) + Complex.I) = ((u : ℂ) + Complex.I) - ((γ 1 1 : ℤ) : ℂ) / (c.1 : ℂ) := by
    rw [h11]; simp only [u, Int.cast_add, Int.cast_natCast, Int.cast_mul, Complex.ofReal_add,
      Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_intCast]
    field_simp [hcC]; ring
  have hexp_prod :
      Complex.exp (-2 * π * Complex.I * (n : ℂ) * ((x : ℂ) + Complex.I)) *
        Complex.exp (2 * π * Complex.I * (m : ℂ) *
          (((γ 0 0 : ℤ) : ℂ) / (c.1 : ℂ) - 1 / ((c.1 : ℂ) ^ 2 * ((u : ℂ) + Complex.I)))) =
      (Complex.exp (2 * π * Complex.I * (m : ℂ) * (((γ 0 0 : ℤ) : ℂ) / (c.1 : ℂ))) *
        Complex.exp (2 * π * Complex.I * (n : ℂ) * (((γ 1 1 : ℤ) : ℂ) / (c.1 : ℂ)))) *
        Complex.exp (-2 * π * Complex.I *
          (((m : ℝ) / (c.1 : ℝ) ^ 2 : ℝ) / ((u : ℂ) + Complex.I) + (n : ℝ) * ((u : ℂ) + Complex.I))) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, hz_eq]
    congr 1; push_cast; field_simp [hcC, huI_ne]; ring
  change Complex.exp (-2 * π * Complex.I * (n : ℂ) * ((x : ℂ) + Complex.I)) *
      (conj (χ ((γ 1 1 : ℤ) : ZMod q)) * (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z) ^ (-(k : ℤ)) *
        Complex.exp (2 * π * Complex.I * (m : ℂ) * ((γ • z : ℍ) : ℂ))) = _
  rw [hchi_eq, hden_zpow, hbruhat, haddChar]
  calc Complex.exp (-2 * π * Complex.I * (n : ℂ) * ((x : ℂ) + Complex.I)) *
        (conj (χ ((d₀.val.val : ℕ) : ZMod q)) * ((c.1 : ℂ) ^ (-(k : ℤ)) * ((u : ℂ) + Complex.I) ^ (-(k : ℤ))) *
          Complex.exp (2 * π * Complex.I * (m : ℂ) *
            (((γ 0 0 : ℤ) : ℂ) / (c.1 : ℂ) - 1 / ((c.1 : ℂ) ^ 2 * ((u : ℂ) + Complex.I)))))
      = conj (χ ((d₀.val.val : ℕ) : ZMod q)) * ((c.1 : ℂ) ^ (-(k : ℤ)) * ((u : ℂ) + Complex.I) ^ (-(k : ℤ))) *
        (Complex.exp (-2 * π * Complex.I * (n : ℂ) * ((x : ℂ) + Complex.I)) *
          Complex.exp (2 * π * Complex.I * (m : ℂ) *
            (((γ 0 0 : ℤ) : ℂ) / (c.1 : ℂ) - 1 / ((c.1 : ℂ) ^ 2 * ((u : ℂ) + Complex.I))))) := by ring
    _ = _ := by rw [hexp_prod]; ring

private lemma bruhat_fourier_integrand_eq {q k m n : ℕ} (χ : DirichletCharacter ℂ q)
    (c : PosMult q) (d₀ : (ZMod c.1)ˣ) (l : ℤ) (x : ℝ) :
    let r := (poincareBottomRowEquivBruhat q).symm (Sum.inr ⟨c, d₀, l⟩)
    let u : ℝ := x + ((d₀.val.val : ℝ) / (c.1 : ℝ)) + (l : ℝ)
    Complex.exp (-2 * π * Complex.I * (n : ℂ) * ((x : ℂ) + Complex.I)) *
        poincareTerm q k χ m (poincareRep r) ⟨(x : ℂ) + Complex.I, by simp⟩ =
      (conj (χ ((d₀.val.val : ℕ) : ZMod q)) *
          addCharMod c.1 ((m : ZMod c.1) * ((d₀⁻¹ : (ZMod c.1)ˣ) : ZMod c.1) +
            (n : ZMod c.1) * (d₀ : ZMod c.1))) *
        ((c.1 : ℂ) ^ (-(k : ℤ)) * (((u : ℂ) + Complex.I) ^ (-(k : ℤ)) *
          Complex.exp (-2 * π * Complex.I *
            (((m : ℝ) / (c.1 : ℝ) ^ 2 : ℝ) / ((u : ℂ) + Complex.I) +
              (n : ℝ) * ((u : ℂ) + Complex.I))))) :=
  bruhat_fourier_integrand_matrix χ c d₀ l x _ (poincareRep_10 _) (poincareRep_11 _)

/-- Integrability on `ℝ` of the Bruhat-cell Bessel integrand `(u + i)^(-k) exp(-2πi(A/(u+i) + B(u+i)))`. -/
private lemma integrable_bruhat_bessel_integrand {k : ℕ} (hk : 2 ≤ k) {A B : ℝ} (hA : 0 < A) :
    Integrable (fun u : ℝ => ((u : ℂ) + Complex.I) ^ (-(k : ℤ)) *
      Complex.exp (-2 * π * Complex.I * ((A : ℂ) / ((u : ℂ) + Complex.I) + (B : ℂ) * ((u : ℂ) + Complex.I))))
      volume := by
  have hcont : Continuous fun u : ℝ => ((u : ℂ) + Complex.I) ^ (-(k : ℤ)) *
      Complex.exp (-2 * π * Complex.I * ((A : ℂ) / ((u : ℂ) + Complex.I) + (B : ℂ) * ((u : ℂ) + Complex.I))) := by
    have hne : ∀ u : ℝ, (u : ℂ) + Complex.I ≠ 0 := fun u h => by
      have := congrArg Complex.im h; simp at this
    exact ((Complex.continuous_ofReal.add continuous_const).zpow₀ _ (fun u => Or.inl (hne u))).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        ((continuous_const.div (Complex.continuous_ofReal.add continuous_const) hne).add
          (continuous_const.mul (Complex.continuous_ofReal.add continuous_const)))))
  refine (integrable_inv_one_add_sq.const_mul (Real.exp (2 * π * B))).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => ?_)
  rw [norm_mul, norm_zpow, Complex.norm_exp]
  have hnorm_sq : ‖(u : ℂ) + Complex.I‖ ^ 2 = 1 + u ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hnorm_pos : 0 < ‖(u : ℂ) + Complex.I‖ := by
    rw [norm_pos_iff]; intro h; have := congrArg Complex.im h; simp at this
  have hpow : ‖(u : ℂ) + Complex.I‖ ^ (-(k : ℤ)) ≤ (1 + u ^ 2)⁻¹ := by
    rw [← Real.rpow_intCast, ← Real.sqrt_sq hnorm_pos.le, hnorm_sq, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by positivity), ← Real.rpow_neg_one]
    refine Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg u]) ?_
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    push_cast; linarith
  have hre : (-2 * π * Complex.I * ((A : ℂ) / ((u : ℂ) + Complex.I) + (B : ℂ) * ((u : ℂ) + Complex.I))).re ≤
      2 * π * B := by
    have hdiv : (A : ℂ) / ((u : ℂ) + Complex.I) =
        ((A * u / (1 + u ^ 2) : ℝ) : ℂ) + ((-A / (1 + u ^ 2) : ℝ) : ℂ) * Complex.I := by
      have hne : (u : ℂ) + Complex.I ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this
      have h1u : (1 : ℂ) + (u : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 1 + u ^ 2).ne'
      push_cast; field_simp [hne, h1u]
      linear_combination (A : ℂ) * Complex.I_sq
    rw [hdiv]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.neg_re, Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_one]
    have hpos : 0 < 2 * π * (A / (1 + u ^ 2)) := by positivity
    have hring : 0 - -2 * π * (-A / (1 + u ^ 2) + B) = 2 * π * B - 2 * π * (A / (1 + u ^ 2)) := by ring
    linarith
  calc ‖(u : ℂ) + Complex.I‖ ^ (-(k : ℤ)) *
        Real.exp (-2 * π * Complex.I * ((A : ℂ) / ((u : ℂ) + Complex.I) + (B : ℂ) * ((u : ℂ) + Complex.I))).re
      ≤ (1 + u ^ 2)⁻¹ * Real.exp (2 * π * B) :=
        mul_le_mul hpow (Real.exp_le_exp.mpr hre) (Real.exp_nonneg _) (by positivity)
    _ = Real.exp (2 * π * B) * (1 + u ^ 2)⁻¹ := mul_comm _ _

/-! ## 4. Exact Fourier Expansion of `P_{m,χ}` and `P_m` -/

/-- Absolute summability of the Kloosterman–Bessel series for `k ≥ 3`, `m ≥ 1`, `n ≥ 1`. -/
theorem summable_kloosterman_bessel_poincare (q : ℕ) {k : ℕ} (hk : 3 ≤ k)
    (χ : DirichletCharacter ℂ q) {m n : ℕ} :
    Summable fun c : PosMult q =>
      (kloostermanSumChi q χ (m : ℤ) (n : ℤ) c.1 / (c.1 : ℂ)) *
        Complex.besselJ ((k - 1 : ℕ) : ℂ) ((4 * π * Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ) : ℝ) : ℂ) := by
  let C : ℝ := ((2 * π * Real.sqrt ((m * n : ℕ) : ℝ)) ^ (k - 1)) / ((k - 1).factorial : ℝ)
  have hdom : Summable fun c : PosMult q => C * ((c.1 : ℝ) ^ (k - 1))⁻¹ :=
    (((Real.summable_nat_pow_inv (p := k - 1)).mpr (by omega)).comp_injective Subtype.val_injective).mul_left C
  refine Summable.of_norm_bounded (g := fun c : PosMult q => C * ((c.1 : ℝ) ^ (k - 1))⁻¹) hdom fun c => ?_
  have hS : ‖kloostermanSumChi q χ (m : ℤ) (n : ℤ) c.1 / (c.1 : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_natCast, div_le_one (Nat.cast_pos.mpr c.2.1)]
    exact (norm_kloostermanSumChi_le_totient q χ m n c.1).trans (by exact_mod_cast Nat.totient_le c.1)
  have hJ := norm_besselJ_ofReal_le_pow (k - 1) (4 * π * Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ))
  rw [show |4 * π * Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ)| / 2 =
      (2 * π * Real.sqrt ((m * n : ℕ) : ℝ)) / (c.1 : ℝ) by rw [abs_of_nonneg (by positivity)]; ring,
    div_pow, div_div, mul_comm ((c.1 : ℝ) ^ (k - 1))] at hJ
  rw [norm_mul]
  exact (mul_le_mul hS hJ (norm_nonneg _) zero_le_one).trans (by simp only [C]; ring_nf; rfl)

/-- **Exact Fourier Coefficients of the Holomorphic Poincaré Series `P_{m,χ}` (`n ≥ 1`):**
`a_n(P_{m,χ}) = (n / m)^((k - 1)/2) * (δ_{m,n} + 2π i^(-k) ∑'_{c > 0, q ∣ c} (S_χ(m, n; c) / c) J_{k-1}(4π √(mn)/c))`. -/
theorem coeff_poincareSeriesChi (q : ℕ) [NeZero q] {k : ℕ} (hk : 3 ≤ k)
    {χ : DirichletCharacter ℂ q} (hχ : χ (-1) = (-1 : ℂ) ^ k) {m : ℕ} (hm : 1 ≤ m)
    {n : ℕ} (hn : 1 ≤ n) :
    RamanujanPeterssonNebentypus.coeff (poincareSeriesChi q k hk χ hχ m hm).1 n =
      ((((n : ℝ) / (m : ℝ)) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) *
        ((if m = n then (1 : ℂ) else 0) +
          2 * π * Complex.I ^ (-(k : ℤ)) *
            ∑' c : PosMult q,
              (kloostermanSumChi q χ (m : ℤ) (n : ℤ) c.1 / (c.1 : ℂ)) *
                Complex.besselJ ((k - 1 : ℕ) : ℂ)
                  ((4 * π * Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ) : ℝ) : ℂ)) := by
  let P := poincareSeriesChi q k hk χ hχ m hm
  have hcoeff := ModularFormClass.qExpansion_coeff_eq_intervalIntegral (f := P.1) one_pos
    (one_mem_strictPeriods_gamma1 q) n one_pos
  rw [show (1 : ℂ) / ((1 : ℝ) : ℂ) = 1 by simp, one_mul, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Ico_eq_integral_Ioo] at hcoeff
  change (qExpansion 1 P.1).coeff n = _
  rw [hcoeff]
  let g : PoincareBottomRow q → ℝ → ℂ := fun r x =>
    Complex.exp (-2 * π * Complex.I * (n : ℂ) * ((x : ℂ) + Complex.I)) *
      poincareTerm q k χ m (poincareRep r) ⟨(x : ℂ) + Complex.I, by simp⟩
  have hintegrand : ∀ x ∈ Ico (0 : ℝ) 1,
      1 / Function.Periodic.qParam 1 ((x : ℂ) + (1 : ℝ) * Complex.I) ^ n *
          P.1 ⟨(x : ℂ) + (1 : ℝ) * Complex.I, by simp⟩ =
        ∑' r : PoincareBottomRow q, g r x := by
    intro x _
    simp only [Complex.ofReal_one, one_mul, P, poincareSeriesChi_apply, poincareSeriesFun,
      Function.Periodic.qParam, div_one, ← Complex.exp_nat_mul, one_div, ← Complex.exp_neg]
    rw [← tsum_mul_left]
    refine tsum_congr fun r => ?_
    simp only [g]; congr 2; ring
  rw [setIntegral_congr_fun measurableSet_Ico hintegrand]
  have hbound_sum : Summable fun r : PoincareBottomRow q =>
      Real.exp (2 * π * (n : ℝ)) * (Real.sqrt 3) ^ k *
        ‖((r.1.1 : ℂ) * Complex.I + (r.1.2 : ℂ))‖ ^ (-(k : ℝ)) := by
    have hs := summable_bottomRowVec_rpow (q := q) (1 : SL(2, ℤ)) (s := (k : ℝ))
      (by exact_mod_cast (by omega : 2 < k))
    refine (hs.mul_left (Real.exp (2 * π * (n : ℝ)) * (Real.sqrt 3) ^ k)).of_nonneg_of_le
      (fun _ => by positivity) (fun r => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hv_ne : ‖(![(poincareRep r * 1) 1 0, (poincareRep r * 1) 1 1] : Fin 2 → ℤ)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (bottomRowVec_mul_ne_zero 1 r)
    have hv_pos : 0 < ‖(![(poincareRep r * 1) 1 0, (poincareRep r * 1) 1 1] : Fin 2 → ℤ)‖ :=
      lt_of_le_of_ne (norm_nonneg _) hv_ne.symm
    have hle_norm : ‖(![(poincareRep r * 1) 1 0, (poincareRep r * 1) 1 1] : Fin 2 → ℤ)‖ ≤
        ‖((r.1.1 : ℂ) * Complex.I + (r.1.2 : ℂ))‖ := by
      rw [show (![(poincareRep r * 1) 1 0, (poincareRep r * 1) 1 1] : Fin 2 → ℤ) = ![r.1.1, r.1.2] by
        ext i; fin_cases i <;> simp [poincareRep_10, poincareRep_11]]
      have hsq : ‖((r.1.1 : ℂ) * Complex.I + (r.1.2 : ℂ))‖ ^ 2 = (r.1.1 : ℝ) ^ 2 + (r.1.2 : ℝ) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [Complex.mul_re, Complex.mul_im]; ring
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i; fin_cases i
      · change |(r.1.1 : ℝ)| ≤ _
        have : |(r.1.1 : ℝ)| ^ 2 ≤ ‖((r.1.1 : ℂ) * Complex.I + (r.1.2 : ℂ))‖ ^ 2 := by
          rw [hsq, sq_abs]; linarith [sq_nonneg (r.1.2 : ℝ)]
        nlinarith [abs_nonneg (r.1.1 : ℝ), norm_nonneg ((r.1.1 : ℂ) * Complex.I + (r.1.2 : ℂ))]
      · change |(r.1.2 : ℝ)| ≤ _
        have : |(r.1.2 : ℝ)| ^ 2 ≤ ‖((r.1.1 : ℂ) * Complex.I + (r.1.2 : ℂ))‖ ^ 2 := by
          rw [hsq, sq_abs]; linarith [sq_nonneg (r.1.1 : ℝ)]
        nlinarith [abs_nonneg (r.1.2 : ℝ), norm_nonneg ((r.1.1 : ℂ) * Complex.I + (r.1.2 : ℂ))]
    rw [Real.rpow_neg (norm_nonneg _)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hv_pos _) (Real.rpow_le_rpow hv_pos.le hle_norm (Nat.cast_nonneg k))
  have hg_cont : ∀ r : PoincareBottomRow q, Continuous (g r) := fun r => by
    have hc_z : Continuous fun x : ℝ => (⟨(x : ℂ) + Complex.I, by simp⟩ : ℍ) :=
      continuous_induced_rng.mpr (Complex.continuous_ofReal.add continuous_const)
    have hterm_cont : Continuous fun z : ℍ => poincareTerm q k χ m (poincareRep r) z := by
      unfold poincareTerm
      have hden_c : Continuous fun z : ℍ => UpperHalfPlane.denom ((poincareRep r : SL(2, ℤ)) : GL (Fin 2) ℝ) z := by
        simp_rw [denom_sl2z_apply]; fun_prop
      exact (continuous_const.mul (hden_c.zpow₀ _ (fun z => Or.inl (UpperHalfPlane.denom_ne_zero _ z)))).mul
        (Complex.continuous_exp.comp (continuous_const.mul
          (UpperHalfPlane.continuous_coe.comp (continuous_const_smul ((poincareRep r : SL(2, ℤ)) : GL (Fin 2) ℝ)))))
    exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.add continuous_const))).mul
      (hterm_cont.comp hc_z)
  have hnorm_int_le : ∀ r : PoincareBottomRow q,
      ∫ x in Ico (0 : ℝ) 1, ‖g r x‖ ≤ Real.exp (2 * π * (n : ℝ)) * (Real.sqrt 3) ^ k *
          ‖((r.1.1 : ℂ) * Complex.I + (r.1.2 : ℂ))‖ ^ (-(k : ℝ)) := fun r => by
    have h1 := setIntegral_mono_on (((hg_cont r).continuousOn.integrableOn_compact (μ := volume) isCompact_Icc).mono_set
        Set.Ico_subset_Icc_self |>.norm) (integrableOn_const (hs := measure_Ico_lt_top.ne)) measurableSet_Ico
      (fun x hx => norm_fourier_poincareTerm_le χ r hx)
    simpa [MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Ico] using h1
  have hsum_enorm : (∑' r : PoincareBottomRow q, ∫⁻ x in Ico (0 : ℝ) 1, ‖g r x‖ₑ) ≠ ⊤ := by
    have hle : ∀ r : PoincareBottomRow q, ∫⁻ x in Ico (0 : ℝ) 1, ‖g r x‖ₑ ≤
          ENNReal.ofReal (Real.exp (2 * π * (n : ℝ)) * (Real.sqrt 3) ^ k *
            ‖((r.1.1 : ℂ) * Complex.I + (r.1.2 : ℂ))‖ ^ (-(k : ℝ))) := fun r => by
      rw [← MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm
        (((hg_cont r).continuousOn.integrableOn_compact (μ := volume) isCompact_Icc).mono_set
          Set.Ico_subset_Icc_self)]
      exact ENNReal.ofReal_le_ofReal (hnorm_int_le r)
    refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hle) ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hbound_sum]; exact ENNReal.ofReal_lt_top
  rw [MeasureTheory.integral_tsum (fun r => (hg_cont r).aestronglyMeasurable) hsum_enorm]
  have hsum_int : Summable fun r : PoincareBottomRow q => ∫ x in Ico (0 : ℝ) 1, g r x :=
    Summable.of_norm_bounded hbound_sum fun r => (norm_integral_le_integral_norm _).trans (hnorm_int_le r)
  rw [← (poincareBottomRowEquivBruhat q).symm.tsum_eq]
  have hsum_equiv := hsum_int.comp_injective (poincareBottomRowEquivBruhat q).symm.injective
  have hsum_split := Summable.tsum_sum
    (f := fun s => ∫ x in Ico (0 : ℝ) 1, g ((poincareBottomRowEquivBruhat q).symm s) x)
    (hsum_equiv.comp_injective Sum.inl_injective) (hsum_equiv.comp_injective Sum.inr_injective)
  rw [hsum_split]
  -- Unit term (`c = 0, d = 1`)
  have hunit_term : (∑' u : Unit, ∫ x in Ico (0 : ℝ) 1, g ((poincareBottomRowEquivBruhat q).symm (Sum.inl u)) x) =
      if m = n then (1 : ℂ) else 0 := by
    rw [tsum_fintype, Fintype.sum_unique]
    rw [show (fun x : ℝ => g ((poincareBottomRowEquivBruhat q).symm (Sum.inl ())) x) =
        (fun x : ℝ => Complex.exp (-2 * π * Complex.I * (n : ℂ) * ((x : ℂ) + Complex.I)) *
          Complex.exp (2 * π * Complex.I * (m : ℂ) * ((x : ℂ) + Complex.I))) by
      ext x
      simp only [g, poincareBottomRowEquivBruhat, Equiv.coe_fn_symm_mk, poincareRep_one,
        poincareTerm, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq, Int.cast_one,
        map_one, one_mul, one_smul, UpperHalfPlane.denom]
      simp]
    exact integral_Ico_exp_sub_eq m n
  -- Positive `c` terms via `tsum_sigma`
  have hpos_sum : Summable fun p : (Σ c : PosMult q, (ZMod c.1)ˣ × ℤ) =>
      ∫ x in Ico (0 : ℝ) 1, g ((poincareBottomRowEquivBruhat q).symm (Sum.inr p)) x :=
    hsum_equiv.comp_injective Sum.inr_injective
  have hpos_term :
      (∑' p : (Σ c : PosMult q, (ZMod c.1)ˣ × ℤ),
        ∫ x in Ico (0 : ℝ) 1, g ((poincareBottomRowEquivBruhat q).symm (Sum.inr p)) x) =
      ((((n : ℝ) / (m : ℝ)) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) *
        (2 * π * Complex.I ^ (-(k : ℤ)) *
          ∑' c : PosMult q,
            (kloostermanSumChi q χ (m : ℤ) (n : ℤ) c.1 / (c.1 : ℂ)) *
              Complex.besselJ ((k - 1 : ℕ) : ℂ)
                ((4 * π * Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ) : ℝ) : ℂ)) := by
    rw [hpos_sum.tsum_sigma' (fun c => hpos_sum.comp_injective (sigma_mk_injective (i := c))),
      ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun c => ?_
    have : NeZero c.1 := ⟨c.2.1.ne'⟩
    have hc_pos : (0 : ℝ) < (c.1 : ℝ) := Nat.cast_pos.mpr c.2.1
    have hA_pos : (0 : ℝ) < (m : ℝ) / (c.1 : ℝ) ^ 2 := by
      have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega); positivity
    have hpair : Summable fun p : (ZMod c.1)ˣ × ℤ =>
        ∫ x in Ico (0 : ℝ) 1, g ((poincareBottomRowEquivBruhat q).symm (Sum.inr ⟨c, p⟩)) x :=
      hpos_sum.comp_injective (sigma_mk_injective (i := c))
    rw [hpair.tsum_prod' (fun d₀ => hpair.comp_injective (Prod.mk_right_injective d₀)), tsum_fintype]
    let F : ℝ → ℂ := fun u => ((u : ℂ) + Complex.I) ^ (-(k : ℤ)) *
      Complex.exp (-2 * π * Complex.I *
        (((m : ℝ) / (c.1 : ℝ) ^ 2 : ℝ) / ((u : ℂ) + Complex.I) + (n : ℝ) * ((u : ℂ) + Complex.I)))
    have hF_int : Integrable F volume := integrable_bruhat_bessel_integrand (by omega) hA_pos
    have hF_val : ∫ u : ℝ, F u =
        2 * π * Complex.I ^ (-(k : ℤ)) *
          ((((n : ℝ) / ((m : ℝ) / (c.1 : ℝ) ^ 2)) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) *
          Complex.besselJ ((k - 1 : ℕ) : ℂ)
            ((4 * π * Real.sqrt ((m : ℝ) / (c.1 : ℝ) ^ 2 * (n : ℝ)) : ℝ) : ℂ) := by
      simpa only [F, Complex.ofReal_one, one_mul] using
        besselJ_bruhat_integral (k := k) (by omega) hA_pos (Nat.cast_pos.mpr (by omega)) one_pos
    have hinner_d : ∀ d₀ : (ZMod c.1)ˣ,
        (∑' l : ℤ, ∫ x in Ico (0 : ℝ) 1,
          g ((poincareBottomRowEquivBruhat q).symm (Sum.inr ⟨c, d₀, l⟩)) x) =
        (conj (χ ((d₀.val.val : ℕ) : ZMod q)) *
            addCharMod c.1 ((m : ZMod c.1) * ((d₀⁻¹ : (ZMod c.1)ˣ) : ZMod c.1) +
              (n : ZMod c.1) * (d₀ : ZMod c.1))) *
          ((c.1 : ℂ) ^ (-(k : ℤ)) * ∫ u : ℝ, F u) := fun d₀ => by
      have hterm_l : ∀ l : ℤ,
          (∫ x in Ico (0 : ℝ) 1, g ((poincareBottomRowEquivBruhat q).symm (Sum.inr ⟨c, d₀, l⟩)) x) =
          (conj (χ ((d₀.val.val : ℕ) : ZMod q)) *
              addCharMod c.1 ((m : ZMod c.1) * ((d₀⁻¹ : (ZMod c.1)ˣ) : ZMod c.1) +
                (n : ZMod c.1) * (d₀ : ZMod c.1))) *
            ((c.1 : ℂ) ^ (-(k : ℤ)) * ∫ x in Ico (0 : ℝ) 1, F (x + ((d₀.val.val : ℝ) / (c.1 : ℝ)) + (l : ℝ))) := fun l => by
        simp_rw [g, bruhat_fourier_integrand_eq χ c d₀ l, integral_const_mul]; rfl
      simp_rw [hterm_l, tsum_mul_left]
      rw [tsum_integral_Ico_shift_eq_integral hF_int ((d₀.val.val : ℝ) / (c.1 : ℝ))]
    simp_rw [hinner_d, ← Finset.sum_mul,
      show (∑ d₀ : (ZMod c.1)ˣ, conj (χ ((d₀.val.val : ℕ) : ZMod q)) *
        addCharMod c.1 ((m : ZMod c.1) * ((d₀⁻¹ : (ZMod c.1)ˣ) : ZMod c.1) +
          (n : ZMod c.1) * (d₀ : ZMod c.1))) = kloostermanSumChi q χ (m : ℤ) (n : ℤ) c.1 by
        rw [kloostermanSumChi_eq_sum]; simp, hF_val]
    have hsqrt_eq : Real.sqrt ((m : ℝ) / (c.1 : ℝ) ^ 2 * (n : ℝ)) =
        Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ) := by
      rw [show (m : ℝ) / (c.1 : ℝ) ^ 2 * (n : ℝ) = ((m * n : ℕ) : ℝ) / (c.1 : ℝ) ^ 2 by push_cast; ring,
        Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq hc_pos.le]
    have hpow_c : (c.1 : ℂ) ^ (-(k : ℤ)) *
        ((((n : ℝ) / ((m : ℝ) / (c.1 : ℝ) ^ 2)) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) =
        (((n : ℝ) / (m : ℝ)) ^ (((k : ℝ) - 1) / 2) : ℝ) * (c.1 : ℂ)⁻¹ := by
      have hreal : ((n : ℝ) / ((m : ℝ) / (c.1 : ℝ) ^ 2)) ^ (((k : ℝ) - 1) / 2) =
          ((n : ℝ) / (m : ℝ)) ^ (((k : ℝ) - 1) / 2) * (c.1 : ℝ) ^ (k - 1) := by
        rw [show (n : ℝ) / ((m : ℝ) / (c.1 : ℝ) ^ 2) = ((n : ℝ) / (m : ℝ)) * (c.1 : ℝ) ^ 2 by field_simp,
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (c.1 : ℝ) 2,
          ← Real.rpow_mul hc_pos.le,
          show (2 : ℕ) * (((k : ℝ) - 1) / 2) = ((k - 1 : ℕ) : ℝ) by push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; ring,
          Real.rpow_natCast]
      have hcz : (c.1 : ℂ) ^ (-(k : ℤ)) * (c.1 : ℂ) ^ (k - 1) = (c.1 : ℂ)⁻¹ := by
        rw [← zpow_natCast (c.1 : ℂ) (k - 1), ← zpow_add₀ (Nat.cast_ne_zero.mpr c.2.1.ne'),
          show -(k : ℤ) + ((k - 1 : ℕ) : ℤ) = (-1 : ℤ) by omega, zpow_neg_one]
      rw [hreal, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast, ← hcz]; ring
    rw [hsqrt_eq, show 4 * π * (Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ)) =
        4 * π * Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ) by ring,
      show kloostermanSumChi q χ (m : ℤ) (n : ℤ) c.1 *
          ((c.1 : ℂ) ^ (-(k : ℤ)) * (2 * π * Complex.I ^ (-(k : ℤ)) *
            ((((n : ℝ) / ((m : ℝ) / (c.1 : ℝ) ^ 2)) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) *
            Complex.besselJ ((k - 1 : ℕ) : ℂ) ((4 * π * Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ) : ℝ) : ℂ))) =
        (2 * π * Complex.I ^ (-(k : ℤ))) *
          ((c.1 : ℂ) ^ (-(k : ℤ)) * ((((n : ℝ) / ((m : ℝ) / (c.1 : ℝ) ^ 2)) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)) *
          (kloostermanSumChi q χ (m : ℤ) (n : ℤ) c.1 *
            Complex.besselJ ((k - 1 : ℕ) : ℂ) ((4 * π * Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ) : ℝ) : ℂ)) by ring,
      hpow_c, div_eq_mul_inv]; ring
  rw [hunit_term, hpos_term]
  have hdiag : (if m = n then (1 : ℂ) else 0) =
      ((((n : ℝ) / (m : ℝ)) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) * (if m = n then (1 : ℂ) else 0) := by
    by_cases hmn : m = n
    · subst hmn; simp [div_self (Nat.cast_ne_zero.mpr (by omega : m ≠ 0) : (m : ℝ) ≠ 0)]
    · simp [hmn]
  conv_lhs => rw [hdiag]
  rw [← mul_add]

/-- **Exact Fourier Coefficients of the `Γ₀(q)` Poincaré Series `P_m` (`n ≥ 1`, even `k ≥ 4`):**
`a_n(P_m) = (n / m)^((k - 1)/2) * (δ_{m,n} + 2π i^(-k) ∑'_{c > 0, q ∣ c} (S(m, n; c) / c) J_{k-1}(4π √(mn)/c))`. -/
theorem coeff_poincareSeriesGamma0 (q : ℕ) [NeZero q] {k : ℕ} (hk : 3 ≤ k) (heven : Even k)
    {m : ℕ} (hm : 1 ≤ m) {n : ℕ} (hn : 1 ≤ n) :
    RamanujanPeterssonGeneral.coeff (poincareSeriesGamma0 q k hk heven m hm) n =
      ((((n : ℝ) / (m : ℝ)) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) *
        ((if m = n then (1 : ℂ) else 0) +
          2 * π * Complex.I ^ (-(k : ℤ)) *
            ∑' c : PosMult q,
              (kloostermanSum (m : ℤ) (n : ℤ) c.1 / (c.1 : ℂ)) *
                Complex.besselJ ((k - 1 : ℕ) : ℂ)
                  ((4 * π * Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ) : ℝ) : ℂ)) := by
  have h := coeff_poincareSeriesChi q hk
    (χ := (1 : DirichletCharacter ℂ q)) (by rw [heven.neg_one_pow, MulChar.one_apply isUnit_one.neg])
    hm hn
  have hcoeff_eq : ∀ (P : nebentypusSubmodule q (k : ℤ) 1),
      RamanujanPeterssonGeneral.coeff ((gamma0EquivNebentypusOne q (k : ℤ)).symm P) n =
        RamanujanPeterssonNebentypus.coeff P.1 n := fun _ => rfl
  have hS_eq : ∀ c : PosMult q,
      kloostermanSumChi q 1 (m : ℤ) (n : ℤ) c.1 = kloostermanSum (m : ℤ) (n : ℤ) c.1 := fun c => by
    have : NeZero c.1 := ⟨c.2.1.ne'⟩
    rw [kloostermanSumChi_eq_sum, kloostermanSum_eq_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hu : IsUnit ((d.val.val : ℕ) : ZMod q) :=
      (ZMod.isUnit_iff_coprime _ _).mpr (((ZMod.isUnit_iff_coprime _ _).mp (by simp)).coprime_dvd_right c.2.2)
    rw [MulChar.one_apply hu, map_one, one_mul]
  rw [poincareSeriesGamma0, hcoeff_eq, h]; simp_rw [hS_eq]

/-! ## 5. Concrete Non-Vacuity Witness (`non-vacuity witness check`) -/

/-- Witness: `a_1(P_1)` for level `1`, weight `12` equals `1 + 2π ∑'_{c ≥ 1} (S(1,1;c)/c) J_{11}(4π/c)`. -/
example :
    RamanujanPeterssonGeneral.coeff (poincareSeriesGamma0 1 12 (by omega) ⟨6, rfl⟩ 1 le_rfl) 1 =
      1 + 2 * π * ∑' c : PosMult 1,
        (kloostermanSum 1 1 c.1 / (c.1 : ℂ)) *
          Complex.besselJ ((11 : ℕ) : ℂ) ((4 * π / (c.1 : ℝ) : ℝ) : ℂ) := by
  have h := coeff_poincareSeriesGamma0 1 (k := 12) (by omega) ⟨6, rfl⟩ (m := 1) le_rfl (n := 1) le_rfl
  have hI12 : (Complex.I : ℂ) ^ (-(12 : ℤ)) = 1 := by
    rw [zpow_neg, show (12 : ℤ) = (12 : ℕ) by rfl, zpow_natCast,
      show (12 : ℕ) = 4 * 3 by norm_num, pow_mul, Complex.I_pow_four, one_pow, inv_one]
  simpa [hI12] using h

end Foundations.LibGL2
