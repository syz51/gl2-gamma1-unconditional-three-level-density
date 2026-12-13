/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Foundations.LibGL2.EisensteinContinuation
import Foundations.LibGL2.PoincareUnfolding
import Foundations.LibGL2.Weight2Petersson.Weight2CuspForm

/-!
# Weight-`2` Hecke `s → 0⁺` Petersson Unfolding & Reproducing Formulas

Unfolds the `s > 0` Petersson inner product of `poincareWeight2Cont q χ m · (s : ℂ)` against
any `f ∈ nebentypusSubmodule q (2 : ℤ) χ` onto `stripInf = [0, 1) × (0, ∞)` to obtain
`(4π m)^{-(1 + s)} Γ(1 + s) a_m(f)`, and passes to `s → 0⁺` via dominated convergence on `𝒟`
(using `petersson_poincareCont_uniform_bound`) to prove the exact weight-`2` reproducing formulas:

* `petersson_poincareCont_unfold_pos`: exact `s > 0` unfolding identity.
* `peterssonInner_poincareSeriesWeight2Chi_eq`: `[SL(2,ℤ):Γ₀(q)] ⟨P_{2,m,χ}, f⟩_norm = (1/(4πm)) a_m(f)`.
* `peterssonInnerNorm_poincareSeriesWeight2Chi_eq`: index-normalized reproducing identity on `S₂(Γ₁(q), χ)`.
* `peterssonInner_poincareSeriesWeight2Gamma0_eq`: `⟨P_{2,m}, f⟩_{Γ₀(q)} = (1/(4πm)) a_m(f)` on `S₂(Γ₀(q))`.
-/

set_option autoImplicit false

namespace Foundations.LibGL2.Weight2Petersson

open MeasureTheory Complex UpperHalfPlane ModularForm ModularGroup CongruenceSubgroup
open Matrix.SpecialLinearGroup Filter Set FormalMath.ModularForms
open Foundations.LibGL2
open scoped MatrixGroups Modular ModularForm Topology ENNReal NNReal Real ComplexConjugate
open scoped BigOperators Pointwise

/-! ## 1. Pointwise Unfolding & Strip Integrability for `s > 0` -/

/-- Pointwise unfolding identity for a single `s > 0` weight-`2` Poincaré summand `γ ∈ Γ₀(q)`. -/
private lemma conj_poincareWeight2Term_mul_petersson {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (f : nebentypusSubmodule q (2 : ℤ) χ)
    {m : ℕ} {s : ℝ} (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 q) (τ : ℍ) :
    conj (poincareWeight2Term q χ m γ τ (s : ℂ)) * f.1 τ * ((τ.im : ℝ) : ℂ) ^ (2 : ℤ) =
      Complex.exp (-2 * π * Complex.I * (m : ℂ) * conj (((γ • τ : ℍ) : ℂ))) *
        ((((γ • τ : ℍ).im ^ s : ℝ) : ℂ)) * f.1 (γ • τ) * (((γ • τ : ℍ).im : ℝ) : ℂ) ^ (2 : ℤ) := by
  have hfγ := congrFun (f.2 γ hγ) τ
  rw [ModularForm.SL_slash_apply, Pi.smul_apply, smul_eq_mul] at hfγ
  have hunit : IsUnit ((γ 1 1 : ℤ) : ZMod q) := by
    have hdet := γ.2; rw [Matrix.det_fin_two] at hdet
    have hcast := congrArg (Int.cast (R := ZMod q)) hdet
    have hc0 : ((γ 1 0 : ℤ) : ZMod q) = 0 := Gamma0_mem.mp hγ
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_one, hc0, mul_zero, sub_zero] at hcast
    exact isUnit_iff_exists_inv.mpr ⟨((γ 0 0 : ℤ) : ZMod q), by rw [mul_comm]; exact hcast⟩
  have hchi_sq : χ ((γ 1 1 : ℤ) : ZMod q) * conj (χ ((γ 1 1 : ℤ) : ZMod q)) = 1 := by
    rw [mul_comm, Complex.conj_mul', show ‖χ ((γ 1 1 : ℤ) : ZMod q)‖ = 1 from by
      simpa using χ.unit_norm_eq_one hunit.unit]; norm_num
  have hf_eq : f.1 τ = conj (χ ((γ 1 1 : ℤ) : ZMod q)) *
      (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ) ^ (-(2 : ℤ)) * f.1 (γ • τ) := by
    have hmul := congrArg (conj (χ ((γ 1 1 : ℤ) : ZMod q)) * ·) hfγ
    have h1 : conj (χ ((γ 1 1 : ℤ) : ZMod q)) * (χ ((γ 1 1 : ℤ) : ZMod q) * f.1 τ) = f.1 τ := by
      rw [← mul_assoc, mul_comm (conj _), hchi_sq, one_mul]
    rw [h1] at hmul; rw [← hmul]; ring
  have him : (((γ • τ : ℍ).im : ℝ) : ℂ) ^ (2 : ℤ) =
      conj (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ) ^ (-(2 : ℤ)) *
        (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ) ^ (-(2 : ℤ)) * ((τ.im : ℝ) : ℂ) ^ (2 : ℤ) := by
    have h1 : (γ • τ).im = τ.im / Complex.normSq (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ) := by
      simpa using UpperHalfPlane.im_smul_eq_div_normSq (γ : GL (Fin 2) ℝ) τ
    have hnormSq : ((Complex.normSq (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ) : ℝ) : ℂ) =
        conj (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ) * UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ := by
      rw [mul_comm, Complex.mul_conj]
    rw [h1, Complex.ofReal_div, div_zpow, hnormSq, div_eq_mul_inv, ← zpow_neg, mul_zpow]; ring
  have hexp : conj (Complex.exp (2 * π * Complex.I * (m : ℂ) * ((γ • τ : ℍ) : ℂ))) =
      Complex.exp (-2 * π * Complex.I * (m : ℂ) * conj (((γ • τ : ℍ) : ℂ))) := by
    rw [← Complex.exp_conj]; congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.conj_natCast]; ring
  have hcpow : conj (((((γ • τ : ℍ).im : ℝ) : ℂ)) ^ (s : ℂ)) = ((((γ • τ : ℍ).im ^ s : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_cpow (γ • τ).im_pos.le, Complex.conj_ofReal]
  have halg : ∀ (a b c1 c2 e1 e2 e3 f1 : ℂ), a * b = 1 →
      (a * c1 * e2 * e1) * (b * c2 * f1) * e3 = e1 * e2 * f1 * (c1 * c2 * e3) :=
    fun _ _ c1 c2 e1 e2 e3 f1 h => by linear_combination (c1 * c2 * e1 * e2 * e3 * f1) * h
  rw [poincareWeight2Term, map_mul, map_mul, map_mul, Complex.conj_conj, map_zpow₀, hexp, hcpow, hf_eq, him]
  exact halg _ _ _ _ _ _ _ _ hchi_sq

/-- Strip integrability of the `s > 0` unfolded weight-`2` Poincaré–Petersson integrand. -/
private lemma integrableOn_stripInf_weight2Integrand {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : 0 < s)
    (f : nebentypusSubmodule q (2 : ℤ) χ) :
    IntegrableOn (fun w : ℍ =>
      Complex.exp (-2 * π * Complex.I * (m : ℂ) * conj (w : ℂ)) * (((w.im ^ s : ℝ) : ℂ)) *
        f.1 w * ((w.im : ℝ) : ℂ) ^ (2 : ℤ)) stripInf volume := by
  let h : ℍ → ℂ := fun w =>
    Complex.exp (-2 * π * Complex.I * (m : ℂ) * conj (w : ℂ)) * (((w.im ^ s : ℝ) : ℂ)) *
      f.1 w * ((w.im : ℝ) : ℂ) ^ (2 : ℤ)
  have hh_cont : Continuous h := by
    have h1 : Continuous fun w : ℍ => Complex.exp (-2 * π * Complex.I * (m : ℂ) * conj (w : ℂ)) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_conj.comp UpperHalfPlane.continuous_coe))
    have h2 : Continuous fun w : ℍ => ((w.im ^ s : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_im.rpow_const fun w => Or.inl w.im_pos.ne')
    have h3 : Continuous fun w : ℍ => ((w.im : ℝ) : ℂ) ^ (2 : ℤ) := by
      simp_rw [zpow_ofNat]; exact (Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im).pow 2
    exact ((h1.mul h2).mul f.1.holo'.continuous).mul h3
  rw [integrableOn_stripInf_iff]
  obtain ⟨M, hM⟩ := CuspFormClass.petersson_bounded_left (2 : ℤ) (Gamma1 q : Subgroup (GL (Fin 2) ℝ)) f.1 f.1
  let M₀ : ℝ := max M 0
  have hf_bd : ∀ w : ℍ, ‖f.1 w‖ * w.im ≤ Real.sqrt M₀ := fun w => by
    have h1 : ‖f.1 w‖ ^ 2 * w.im ^ 2 ≤ M₀ := by
      have h' := hM w
      rw [petersson_self_eq_ofReal, Complex.norm_real, Real.norm_of_nonneg
        (mul_nonneg (sq_nonneg _) (zpow_nonneg w.im_pos.le _)), zpow_ofNat] at h'
      exact h'.trans (le_max_left _ _)
    rw [← Real.sqrt_sq (mul_nonneg (norm_nonneg _) w.im_pos.le), mul_pow]
    exact Real.sqrt_le_sqrt h1
  have hy_int : IntegrableOn (fun y : ℝ => Real.sqrt M₀ * (Real.exp (-(2 * π * (m : ℝ)) * y) * y ^ (s - 1)))
      (Ioi (0 : ℝ)) volume :=
    (integrableOn_Ioi_exp_neg_mul_rpow (a := 2 * π * (m : ℝ)) (r := s)
      (by have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega); positivity) hs).const_mul (Real.sqrt M₀)
  have hdom : IntegrableOn (fun p : ℝ × ℝ =>
      (1 : ℝ) * (Real.sqrt M₀ * (Real.exp (-(2 * π * (m : ℝ)) * p.2) * p.2 ^ (s - 1))))
      (Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) volume := by
    rw [IntegrableOn, show (volume : Measure (ℝ × ℝ)).restrict (Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) =
      (volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ))) from by rw [Measure.prod_restrict]; rfl]
    exact (integrableOn_const (hs := measure_Ico_lt_top.ne)).mul_prod hy_int
  have hmeas_p : AEStronglyMeasurable
      (fun p : ℝ × ℝ => (p.2 ^ 2)⁻¹ • h (UpperHalfPlane.ofComplex (p.1 + p.2 * Complex.I)))
      (volume.restrict (Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ))) := by
    have hc0 : ContinuousOn (fun p : ℝ × ℝ => (p.2 ^ 2)⁻¹) (Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) :=
      (continuousOn_snd.pow 2).inv₀ fun p hp => pow_ne_zero 2 (Set.mem_Ioi.mp hp.2).ne'
    have hc1 : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by fun_prop
    have hmaps : Set.MapsTo (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
        (Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) UpperHalfPlane.ofComplex.source := fun p hp =>
      ⟨⟨(p.1 : ℂ) + (p.2 : ℂ) * Complex.I, by simpa using Set.mem_Ioi.mp hp.2⟩, trivial, rfl⟩
    have hcomp := hh_cont.comp_continuousOn (UpperHalfPlane.ofComplex.continuousOn.comp hc1.continuousOn hmaps)
    exact (hc0.smul hcomp).aestronglyMeasurable (measurableSet_Ico.prod measurableSet_Ioi)
  refine Integrable.mono' hdom hmeas_p ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ioi)] with p hp
  have hy0 : 0 < p.2 := Set.mem_Ioi.mp hp.2
  let w : ℍ := ⟨(p.1 : ℂ) + (p.2 : ℂ) * Complex.I, by simpa using hy0⟩
  have hw_eq : UpperHalfPlane.ofComplex ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) = w :=
    UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using hy0)
  have hw_im : w.im = p.2 := by simp [w]
  rw [hw_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hnorm_h : ‖h w‖ ≤ Real.sqrt M₀ * (Real.exp (-(2 * π * (m : ℝ)) * p.2) * p.2 ^ (s + 1)) := by
    have hre_exp : (-2 * π * Complex.I * (m : ℂ) * conj (w : ℂ)).re = -(2 * π * (m : ℝ)) * p.2 := by
      simp [w, Complex.mul_re, Complex.mul_im]
    simp only [h, norm_mul, Complex.norm_exp, hre_exp, zpow_ofNat, norm_pow, Complex.norm_real, hw_im,
      Real.norm_of_nonneg (Real.rpow_nonneg hy0.le s), Real.norm_of_nonneg hy0.le]
    have hfw := hf_bd w; rw [hw_im] at hfw
    have hpow : p.2 ^ s * p.2 = p.2 ^ (s + 1) := by rw [Real.rpow_add hy0, Real.rpow_one]
    calc Real.exp (-(2 * π * (m : ℝ)) * p.2) * p.2 ^ s * ‖f.1 w‖ * p.2 ^ 2
        = Real.exp (-(2 * π * (m : ℝ)) * p.2) * (‖f.1 w‖ * p.2) * (p.2 ^ s * p.2) := by ring
      _ ≤ Real.exp (-(2 * π * (m : ℝ)) * p.2) * Real.sqrt M₀ * p.2 ^ (s + 1) := by rw [hpow]; gcongr
      _ = Real.sqrt M₀ * (Real.exp (-(2 * π * (m : ℝ)) * p.2) * p.2 ^ (s + 1)) := by ring
  have hpow2 : (p.2 ^ 2)⁻¹ * p.2 ^ (s + 1) = p.2 ^ (s - 1) := by
    rw [← Real.rpow_natCast p.2 2, ← Real.rpow_neg hy0.le, ← Real.rpow_add hy0]
    congr 1; push_cast; ring
  calc (p.2 ^ 2)⁻¹ * ‖h w‖
      ≤ (p.2 ^ 2)⁻¹ * (Real.sqrt M₀ * (Real.exp (-(2 * π * (m : ℝ)) * p.2) * p.2 ^ (s + 1))) := by gcongr
    _ = 1 * (Real.sqrt M₀ * (Real.exp (-(2 * π * (m : ℝ)) * p.2) * ((p.2 ^ 2)⁻¹ * p.2 ^ (s + 1)))) := by ring
    _ = _ := by rw [hpow2]

/-! ## 2. Exact `s > 0` Petersson Unfolding -/

/-- Exact `s > 0` Petersson unfolding for `poincareWeight2Cont q χ m · (s : ℂ)` against any
`f ∈ nebentypusSubmodule q (2 : ℤ) χ`. -/
theorem petersson_poincareCont_unfold_pos {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ (-1) = 1) {m : ℕ} (hm : 1 ≤ m) (f : nebentypusSubmodule q (2 : ℤ) χ)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ((Gamma0 q).index : ℂ) *
        ∫ τ in 𝒟, avgSL (Gamma0 q)
          (UpperHalfPlane.petersson (2 : ℤ) (fun w => poincareWeight2Cont q χ m w (s : ℂ)) f.1)
          (petersson_poincareCont_gamma0_inv hχ hm f (by simp; linarith)) τ =
      (((4 * π * (m : ℝ)) ^ (-(1 + s)) * Real.Gamma (1 + s) : ℝ) : ℂ) *
        RamanujanPeterssonNebentypus.coeff f.1 m := by
  have hs_re : (0 : ℝ) < (s : ℂ).re := by simp [hs0]
  have hs_gt : -(1 / 4 : ℝ) < (s : ℂ).re := by simp; linarith
  have hPeq : ∀ w : ℍ, poincareWeight2Cont q χ m w (s : ℂ) = poincareWeight2Fun q χ m w (s : ℂ) := fun w => by
    have h1 := poincareWeight2CuspCont_eq_slash_of_re_pos (q := q) (χ := χ) hχ hm 1 w hs_re
    simpa [poincareWeight2Cont, ModularForm.SL_slash_apply] using h1
  have hcont_P : Continuous (fun w : ℍ => poincareWeight2Cont q χ m w (s : ℂ)) := by
    rw [show (fun w : ℍ => poincareWeight2Cont q χ m w (s : ℂ)) =
      fun w => poincareWeight2Fun q χ m w (s : ℂ) from funext hPeq]
    simpa [ModularForm.SL_slash_apply] using
      continuous_poincareWeight2Fun_slash (q := q) (χ := χ) (α := 1) (m := m) hs_re
  obtain ⟨B, _, hB⟩ := petersson_poincareCont_uniform_bound hχ hm f
  have hinv := petersson_poincareCont_gamma0_inv hχ hm f hs_gt
  have hLHS : ((Gamma0 q).index : ℂ) *
        ∫ τ in 𝒟, avgSL (Gamma0 q)
          (UpperHalfPlane.petersson (2 : ℤ) (fun w => poincareWeight2Cont q χ m w (s : ℂ)) f.1) hinv τ =
      ∫ τ in subgroupFD (pslSubgroup (Gamma0 q)),
        UpperHalfPlane.petersson (2 : ℤ) (fun w => poincareWeight2Cont q χ m w (s : ℂ)) f.1 τ := by
    rw [← pslIndex_gamma0 q]
    exact (setIntegral_subgroupFD_eq_pslIndex_mul_avgSL
      (UpperHalfPlane.petersson_continuous (2 : ℤ) hcont_P f.1.holo'.continuous)
      ⟨B, hB s hs0.le hs1⟩ hinv).symm
  rw [hLHS]
  let h : ℍ → ℂ := fun w =>
    Complex.exp (-2 * π * Complex.I * (m : ℂ) * conj (w : ℂ)) * (((w.im ^ s : ℝ) : ℂ)) *
      f.1 w * ((w.im : ℝ) : ℂ) ^ (2 : ℤ)
  have hh_inv : ∀ (g : pslGammaInf) (w : ℍ), h (g • w) = h w := by
    intro g w
    obtain ⟨n, hn⟩ := (mem_pslGammaInf_iff g.1).mp g.2
    change h (g.1 • w) = h w
    rw [hn, toPSL2Z_smul]
    have hT_mem : ModularGroup.T ^ n ∈ Gamma1 q := by rw [Gamma1_mem]; simp [ModularGroup.coe_T_zpow]
    have hf_per : f.1 (ModularGroup.T ^ n • w) = f.1 w := by
      have h1 := congrFun (f.1.slash_action_eq' _ ⟨ModularGroup.T ^ n, hT_mem, rfl⟩) w
      have hden : UpperHalfPlane.denom ((ModularGroup.T ^ n : SL(2, ℤ)) : GL (Fin 2) ℝ) w = 1 := by
        rw [denom_sl2z_apply]; simp [ModularGroup.coe_T_zpow]
      change (f.1.toFun ∣[(2 : ℤ)] (ModularGroup.T ^ n : SL(2, ℤ))) w = f.1 w at h1
      rw [ModularForm.SL_slash_apply, hden, one_zpow, mul_one] at h1; exact h1
    have him : (ModularGroup.T ^ n • w).im = w.im := by
      rw [UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.vadd_im]
    have hexp : Complex.exp (-2 * π * Complex.I * (m : ℂ) * conj (((ModularGroup.T ^ n • w : ℍ) : ℂ))) =
        Complex.exp (-2 * π * Complex.I * (m : ℂ) * conj (w : ℂ)) := by
      rw [UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.coe_vadd, map_add, Complex.conj_ofReal,
        Complex.ofReal_intCast, mul_add, Complex.exp_add]
      have h1 : Complex.exp (-2 * π * Complex.I * (m : ℂ) * (n : ℂ)) = 1 := by
        rw [show -2 * π * Complex.I * (m : ℂ) * (n : ℂ) = (((-(m : ℤ) * n) : ℤ) : ℂ) * (2 * π * Complex.I) by
          push_cast; ring]
        exact Complex.exp_int_mul_two_pi_mul_I (-(m : ℤ) * n)
      rw [h1, one_mul]
    simp only [h, hf_per, him, hexp]
  have hpt_unfold : ∀ τ : ℍ,
      UpperHalfPlane.petersson (2 : ℤ) (fun w => poincareWeight2Cont q χ m w (s : ℂ)) f.1 τ =
        ∑' r : PoincareBottomRow q, h (toPSL2Z (poincareRep r) • τ) := fun τ => by
    simp only [UpperHalfPlane.petersson, hPeq τ, poincareWeight2Fun]
    rw [Complex.conj_tsum, ← tsum_mul_right, ← tsum_mul_right]
    refine tsum_congr fun r => ?_
    rw [toPSL2Z_smul]
    exact conj_poincareWeight2Term_mul_petersson f (poincareRep r) (poincareRep_mem_gamma0 r) τ
  have hh_int_strip : IntegrableOn h stripInf volume := integrableOn_stripInf_weight2Integrand hm hs0 f
  have hh_int_unfold : IntegrableOn h (unfoldedFD q) volume :=
    ((isFundamentalDomain_unfoldedFD q).integrableOn_iff isFundamentalDomain_stripInf hh_inv).mpr hh_int_strip
  have hmeas_piece : ∀ r : PoincareBottomRow q,
      MeasurableSet (toPSL2Z (poincareRep r) • subgroupFD (pslSubgroup (Gamma0 q))) := fun r => by
    rw [show toPSL2Z (poincareRep r) • subgroupFD (pslSubgroup (Gamma0 q)) =
      (fun τ : ℍ => (toPSL2Z (poincareRep r))⁻¹ • τ) ⁻¹' subgroupFD (pslSubgroup (Gamma0 q)) by
      ext τ; simp [Set.mem_smul_set_iff_inv_smul_mem]]
    exact (measurableSet_subgroupFD _).preimage (measurable_const_smul _)
  have hsmul_int : ∀ (r : PoincareBottomRow q) (G : ℍ → ℂ),
      ∫ τ in subgroupFD (pslSubgroup (Gamma0 q)), G (toPSL2Z (poincareRep r) • τ) =
        ∫ w in toPSL2Z (poincareRep r) • subgroupFD (pslSubgroup (Gamma0 q)), G w := fun r G => by
    rw [← Set.image_smul]
    exact ((MeasureTheory.measurePreserving_smul (toPSL2Z (poincareRep r)) volume).setIntegral_image_emb
      (MeasurableEquiv.smul (toPSL2Z (poincareRep r))).measurableEmbedding G _).symm
  have hh_piece_int : ∀ r : PoincareBottomRow q,
      IntegrableOn (fun τ => h (toPSL2Z (poincareRep r) • τ)) (subgroupFD (pslSubgroup (Gamma0 q))) volume := fun r => by
    have h2 := ((MeasureTheory.measurePreserving_smul (toPSL2Z (poincareRep r)) volume).integrableOn_comp_preimage
      (MeasurableEquiv.smul (toPSL2Z (poincareRep r))).measurableEmbedding
      (s := toPSL2Z (poincareRep r) • subgroupFD (pslSubgroup (Gamma0 q))) (f := h)).mpr
        (hh_int_unfold.mono_set (by
          rw [unfoldedFD]
          exact Set.subset_iUnion (fun r' : PoincareBottomRow q =>
            toPSL2Z (poincareRep r') • subgroupFD (pslSubgroup (Gamma0 q))) r))
    rwa [← Set.image_smul, Set.preimage_image_eq _ (MulAction.injective _)] at h2
  have hsum_norm : (∑' r : PoincareBottomRow q,
      ∫⁻ τ in subgroupFD (pslSubgroup (Gamma0 q)), ‖h (toPSL2Z (poincareRep r) • τ)‖ₑ) ≠ ⊤ := by
    have hlin : ∀ r : PoincareBottomRow q,
        ∫⁻ τ in subgroupFD (pslSubgroup (Gamma0 q)), ‖h (toPSL2Z (poincareRep r) • τ)‖ₑ =
          ∫⁻ w in toPSL2Z (poincareRep r) • subgroupFD (pslSubgroup (Gamma0 q)), ‖h w‖ₑ := fun r => by
      have h' := (MeasureTheory.measurePreserving_smul (toPSL2Z (poincareRep r)) (volume : Measure ℍ)).setLIntegral_comp_preimage_emb
        (MeasurableEquiv.smul (toPSL2Z (poincareRep r))).measurableEmbedding (fun w => ‖h w‖ₑ)
        (toPSL2Z (poincareRep r) • subgroupFD (pslSubgroup (Gamma0 q)))
      rwa [← Set.image_smul, Set.preimage_image_eq _ (MulAction.injective _)] at h'
    simp_rw [hlin]
    rw [← MeasureTheory.lintegral_sum_measure,
      ← MeasureTheory.Measure.restrict_iUnion_ae (pairwise_aedisjoint_unfoldedFD q)
        (fun r => (hmeas_piece r).nullMeasurableSet)]
    exact hh_int_unfold.2.ne
  have hunfold_eq :
      (∫ τ in subgroupFD (pslSubgroup (Gamma0 q)),
        UpperHalfPlane.petersson (2 : ℤ) (fun w => poincareWeight2Cont q χ m w (s : ℂ)) f.1 τ) =
      ∫ w in stripInf, h w := by
    rw [setIntegral_congr_fun (measurableSet_subgroupFD _) fun τ _ => hpt_unfold τ]
    rw [MeasureTheory.integral_tsum (fun r => (hh_piece_int r).aestronglyMeasurable) hsum_norm]
    simp_rw [hsmul_int]
    rw [← MeasureTheory.integral_iUnion_ae (fun r => (hmeas_piece r).nullMeasurableSet)
      (pairwise_aedisjoint_unfoldedFD q) hh_int_unfold]
    exact (isFundamentalDomain_unfoldedFD q).setIntegral_eq isFundamentalDomain_stripInf hh_inv
  rw [hunfold_eq, setIntegral_stripInf_eq_iterated h hh_int_strip]
  have hinner : ∀ y ∈ Ioi (0 : ℝ),
      (∫ x in Ico (0 : ℝ) 1, (y ^ 2)⁻¹ • h (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * Complex.I))) =
        (((Real.exp (-(4 * π * (m : ℝ)) * y) * y ^ s : ℝ) : ℂ)) *
          RamanujanPeterssonNebentypus.coeff f.1 m := fun y hy => by
    have hy0 : 0 < y := Set.mem_Ioi.mp hy
    have hcoeff := ModularFormClass.qExpansion_coeff_eq_intervalIntegral (f := f.1) one_pos
      (one_mem_strictPeriods_gamma1 q) m hy0
    have h1c : (1 : ℂ) / ((1 : ℝ) : ℂ) = 1 := by simp
    rw [h1c, one_mul, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Ico_eq_integral_Ioo] at hcoeff
    have hfactor : ∀ x ∈ Ico (0 : ℝ) 1,
        (y ^ 2)⁻¹ • h (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * Complex.I)) =
          (((Real.exp (-(4 * π * (m : ℝ)) * y) * y ^ s : ℝ) : ℂ)) *
            (1 / Function.Periodic.qParam 1 ((x : ℂ) + (y : ℂ) * Complex.I) ^ m *
              f.1 ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simpa using hy0⟩) := fun x _ => by
      let w : ℍ := ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simpa using hy0⟩
      have hw_eq : UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * Complex.I) = w :=
        UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using hy0)
      rw [hw_eq, Complex.real_smul]
      simp only [h, show w.im = y by simp [w], Complex.ofReal_inv, Complex.ofReal_pow,
        Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul, one_div,
        ← Complex.exp_neg, zpow_ofNat, Complex.ofReal_mul, Complex.ofReal_exp]
      have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0.ne'
      have hexp_eq : Complex.exp (-2 * π * Complex.I * (m : ℂ) * conj (w : ℂ)) =
          Complex.exp (((-(4 * π * (m : ℝ)) * y : ℝ) : ℂ)) *
            Complex.exp (-((m : ℂ) * (2 * π * Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I)))) := by
        rw [← Complex.exp_add]; congr 1
        simp only [w, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
        push_cast; linear_combination (4 * π * (m : ℂ) * (y : ℂ)) * Complex.I_sq
      rw [hexp_eq]; field_simp [hyC]
      have harg : ((-(4 * π * (m : ℝ) * y) : ℝ) : ℂ) = (y : ℂ) * ((-(4 * π * (m : ℝ)) : ℝ) : ℂ) := by
        push_cast; ring
      rw [harg]; ring
    rw [setIntegral_congr_fun measurableSet_Ico hfactor, integral_const_mul,
      show RamanujanPeterssonNebentypus.coeff f.1 m = (qExpansion 1 f.1).coeff m from rfl, hcoeff]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_mul_const]
  congr 1
  have hint_re : (∫ y in Ioi (0 : ℝ), (((Real.exp (-(4 * π * (m : ℝ)) * y) * y ^ s : ℝ) : ℂ))) =
      ((∫ y in Ioi (0 : ℝ), Real.exp (-(4 * π * (m : ℝ)) * y) * y ^ s : ℝ) : ℂ) :=
    integral_ofReal
  rw [hint_re]
  congr 1
  have hgam := integral_Ioi_exp_neg_mul_rpow (a := 4 * π * (m : ℝ)) (r := 1 + s)
    (by have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega); positivity) (by linarith)
  simpa only [add_sub_cancel_left] using hgam

/-! ## 3. Dominated Convergence `s → 0⁺` & Exact Weight-`2` Reproducing Formulas -/

private lemma tendsto_sum_finset_c {α : Type*} (s : Finset α) (f : α → ℕ → ℂ) (L : α → ℂ)
    (h : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 (L a))) :
    Tendsto (fun n => ∑ a ∈ s, f a n) atTop (𝓝 (∑ a ∈ s, L a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- **Exact Weight-`2` Petersson Reproducing Formula on `nebentypusSubmodule q (2 : ℤ) χ`:**
`[SL(2, ℤ) : Γ₀(q)] · ⟨P_{2,m,χ}, f⟩_norm = (1 / (4π m)) · a_m(f)`
for every `q ≥ 1`, even `χ` (`χ(-1) = 1`), `m ≥ 1`, and `f ∈ S₂(Γ₁(q), χ)`. -/
theorem peterssonInner_poincareSeriesWeight2Chi_eq (q : ℕ) [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ (-1) = 1) {m : ℕ} (hm : 1 ≤ m)
    (f : nebentypusSubmodule q (2 : ℤ) χ) :
    ((Gamma0 q).index : ℂ) *
        peterssonInnerNorm (Gamma1 q) (2 : ℤ) (poincareSeriesWeight2Chi q χ hχ m hm).1 f.1 =
      (1 / (4 * π * (m : ℂ))) * RamanujanPeterssonNebentypus.coeff f.1 m := by
  classical
  let _ : Fintype (SL(2, ℤ) ⧸ Gamma0 q) := Subgroup.fintypeQuotientOfFiniteIndex
  let sn : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hsn_pos : ∀ n : ℕ, 0 < sn n := fun n => by positivity
  have hsn_le1 : ∀ n : ℕ, sn n ≤ 1 := fun n => by
    dsimp only [sn]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsn_tend : Tendsto sn atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let F : ℕ → ℍ → ℂ := fun n =>
    avgSL (Gamma0 q)
      (UpperHalfPlane.petersson (2 : ℤ) (fun w => poincareWeight2Cont q χ m w (sn n : ℂ)) f.1)
      (petersson_poincareCont_gamma0_inv hχ hm f (by simp; linarith [hsn_pos n]))
  let F₀ : ℍ → ℂ :=
    avgSL (Gamma0 q)
      (UpperHalfPlane.petersson (2 : ℤ) (fun w => poincareWeight2Cont q χ m w 0) f.1)
      (petersson_poincareCont_gamma0_inv hχ hm f (by norm_num))
  obtain ⟨B, _, hB⟩ := petersson_poincareCont_uniform_bound hχ hm f
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (𝒟 : Set ℍ)) := fun n => by
    have hs_re : (0 : ℝ) < (sn n : ℂ).re := by simp [hsn_pos n]
    have hcont_P : Continuous (fun w : ℍ => poincareWeight2Cont q χ m w (sn n : ℂ)) := by
      have heq : (fun w : ℍ => poincareWeight2Cont q χ m w (sn n : ℂ)) =
          fun w => poincareWeight2Fun q χ m w (sn n : ℂ) := funext fun w => by
        have h1 := poincareWeight2CuspCont_eq_slash_of_re_pos (q := q) (χ := χ) hχ hm 1 w hs_re
        simpa [poincareWeight2Cont, ModularForm.SL_slash_apply] using h1
      rw [heq]
      simpa [ModularForm.SL_slash_apply] using
        continuous_poincareWeight2Fun_slash (q := q) (χ := χ) (α := 1) (m := m) hs_re
    exact (continuous_avgSL
      (UpperHalfPlane.petersson_continuous (2 : ℤ) hcont_P f.1.holo'.continuous) _).aestronglyMeasurable
  have hdom_int : Integrable (fun _ : ℍ => B) (volume.restrict (𝒟 : Set ℍ)) := by
    have : IsFiniteMeasure (volume.restrict (𝒟 : Set ℍ)) := ⟨by simpa using volume_fd_lt_top⟩
    exact integrable_const B
  have hF_bd : ∀ n : ℕ, ∀ᵐ τ ∂(volume.restrict (𝒟 : Set ℍ)), ‖F n τ‖ ≤ B := fun n =>
    Filter.Eventually.of_forall fun τ => bounded_avgSL (hB (sn n) (hsn_pos n).le (hsn_le1 n)) _ τ
  have hF_lim : ∀ᵐ τ ∂(volume.restrict (𝒟 : Set ℍ)), Tendsto (fun n => F n τ) atTop (𝓝 (F₀ τ)) := by
    refine Filter.Eventually.of_forall fun τ => ?_
    unfold F F₀ avgSL
    refine tendsto_const_nhds.mul (tendsto_sum_finset_c Finset.univ _ _ fun c _ => ?_)
    induction c using QuotientGroup.induction_on with
    | H g =>
      change Tendsto (fun n => UpperHalfPlane.petersson (2 : ℤ)
          (fun w => poincareWeight2Cont q χ m w (sn n : ℂ)) f.1 (g⁻¹ • τ)) atTop
        (𝓝 (UpperHalfPlane.petersson (2 : ℤ)
          (fun w => poincareWeight2Cont q χ m w 0) f.1 (g⁻¹ • τ)))
      simp only [UpperHalfPlane.petersson]
      have hP_lim : Tendsto (fun n => poincareWeight2Cont q χ m (g⁻¹ • τ) (sn n : ℂ)) atTop
          (𝓝 (poincareWeight2Cont q χ m (g⁻¹ • τ) 0)) :=
        (tendsto_poincareWeight2CuspCont_zero χ 1 hm (g⁻¹ • τ)).comp hsn_tend
      exact (((Complex.continuous_conj.tendsto _).comp hP_lim).mul tendsto_const_nhds).mul tendsto_const_nhds
  have hint_lim : Tendsto (fun n => ((Gamma0 q).index : ℂ) * ∫ τ in 𝒟, F n τ) atTop
      (𝓝 (((Gamma0 q).index : ℂ) * ∫ τ in 𝒟, F₀ τ)) :=
    tendsto_const_nhds.mul (MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun _ => B) hF_meas hdom_int hF_bd hF_lim)
  have hRHS_lim : Tendsto (fun n => (((4 * π * (m : ℝ)) ^ (-(1 + sn n)) * Real.Gamma (1 + sn n) : ℝ) : ℂ) *
      RamanujanPeterssonNebentypus.coeff f.1 m) atTop
      (𝓝 ((1 / (4 * π * (m : ℂ))) * RamanujanPeterssonNebentypus.coeff f.1 m)) := by
    have hm_pos : (0 : ℝ) < 4 * π * (m : ℝ) := by
      have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega); positivity
    have h1 : Tendsto (fun n : ℕ => 1 + sn n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hsn_tend
    have hpow : Tendsto (fun n : ℕ => (4 * π * (m : ℝ)) ^ (-(1 + sn n))) atTop
        (𝓝 ((4 * π * (m : ℝ)) ^ (-(1 : ℝ)))) :=
      (ContinuousAt.rpow continuousAt_const continuousAt_id (Or.inl hm_pos.ne')).tendsto.comp h1.neg
    have hgam : Tendsto (fun n : ℕ => Real.Gamma (1 + sn n)) atTop (𝓝 (Real.Gamma 1)) :=
      (Real.differentiableAt_Gamma (fun k hk => by linarith [Nat.cast_nonneg (α := ℝ) k])).continuousAt.tendsto.comp h1
    have hprod : Tendsto (fun n : ℕ => (4 * π * (m : ℝ)) ^ (-(1 + sn n)) * Real.Gamma (1 + sn n))
        atTop (𝓝 ((4 * π * (m : ℝ))⁻¹)) := by
      simpa [Real.rpow_neg_one, Real.Gamma_one] using hpow.mul hgam
    have hprodC : Tendsto (fun n : ℕ => (((4 * π * (m : ℝ)) ^ (-(1 + sn n)) * Real.Gamma (1 + sn n) : ℝ) : ℂ))
        atTop (𝓝 (1 / (4 * π * (m : ℂ)))) := by
      have h' : Tendsto (fun n : ℕ => (((4 * π * (m : ℝ)) ^ (-(1 + sn n)) * Real.Gamma (1 + sn n) : ℝ) : ℂ))
          atTop (𝓝 (((4 * π * (m : ℝ))⁻¹ : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto _).comp hprod
      rwa [show (((4 * π * (m : ℝ))⁻¹ : ℝ) : ℂ) = 1 / (4 * π * (m : ℂ)) by
        simp [Complex.ofReal_inv, one_div]] at h'
    exact hprodC.mul tendsto_const_nhds
  have heq_n : ∀ n : ℕ, ((Gamma0 q).index : ℂ) * ∫ τ in 𝒟, F n τ =
      (((4 * π * (m : ℝ)) ^ (-(1 + sn n)) * Real.Gamma (1 + sn n) : ℝ) : ℂ) *
        RamanujanPeterssonNebentypus.coeff f.1 m := fun n =>
    petersson_poincareCont_unfold_pos hχ hm f (hsn_pos n) (hsn_le1 n)
  have huniq := tendsto_nhds_unique (hint_lim.congr heq_n) hRHS_lim
  have havg0 : peterssonInnerNorm (Gamma1 q) (2 : ℤ) (poincareSeriesWeight2Chi q χ hχ m hm).1 f.1 =
      ∫ τ in 𝒟, F₀ τ := by
    unfold peterssonInnerNorm F₀
    refine setIntegral_congr_fun measurableSet_fd fun τ _ => ?_
    exact avgSL_eq_of_le (Gamma1_in_Gamma0 q)
      (petersson_poincareCont_gamma0_inv hχ hm f (by norm_num)) τ
  rw [havg0]; exact huniq

/-- Index-normalized form of the weight-`2` Petersson reproducing formula on `S₂(Γ₁(q), χ)`. -/
theorem peterssonInnerNorm_poincareSeriesWeight2Chi_eq (q : ℕ) [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ (-1) = 1) {m : ℕ} (hm : 1 ≤ m)
    (f : nebentypusSubmodule q (2 : ℤ) χ) :
    peterssonInnerNorm (Gamma1 q) (2 : ℤ) (poincareSeriesWeight2Chi q χ hχ m hm).1 f.1 =
      (((Gamma0 q).index : ℂ)⁻¹ * (1 / (4 * π * (m : ℂ)))) *
        RamanujanPeterssonNebentypus.coeff f.1 m := by
  have hidx : ((Gamma0 q).index : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Subgroup.FiniteIndex.index_ne_zero
  have hmul := congrArg (((Gamma0 q).index : ℂ)⁻¹ * ·)
    (peterssonInner_poincareSeriesWeight2Chi_eq q hχ hm f)
  rwa [← mul_assoc, inv_mul_cancel₀ hidx, one_mul, ← mul_assoc] at hmul

/-- **Exact Weight-`2` Petersson Reproducing Formula on `CuspForm (Gamma0 q) (2 : ℤ)`:**
`⟨P_{2,m}, f⟩_{Γ₀(q)} = (1 / (4π m)) · a_m(f)` for every `q ≥ 1`, `m ≥ 1`, and `f ∈ S₂(Γ₀(q))`. -/
theorem peterssonInner_poincareSeriesWeight2Gamma0_eq (q : ℕ) [NeZero q] {m : ℕ} (hm : 1 ≤ m)
    (f : CuspForm (Gamma0 q) (2 : ℤ)) :
    peterssonInner (Gamma0 q) (2 : ℤ) (poincareSeriesWeight2Gamma0 q m hm) f =
      (1 / (4 * π * (m : ℂ))) * RamanujanPeterssonGeneral.coeff f m := by
  rw [peterssonInner_gamma0_eq_index_mul]
  have h := peterssonInner_poincareSeriesWeight2Chi_eq q
    (χ := (1 : DirichletCharacter ℂ q)) (MulChar.one_apply isUnit_one.neg)
    hm (gamma0EquivNebentypusOne q (2 : ℤ) f)
  have hnorm : peterssonInnerNorm (Gamma0 q) (2 : ℤ) (poincareSeriesWeight2Gamma0 q m hm) f =
      peterssonInnerNorm (Gamma1 q) (2 : ℤ)
        (poincareSeriesWeight2Chi q 1 (MulChar.one_apply isUnit_one.neg) m hm).1
        (gamma0EquivNebentypusOne q (2 : ℤ) f).1 := by
    rw [← peterssonInnerNorm_restrict (Gamma1_in_Gamma0 q)]
    exact peterssonInnerNorm_congr (fun _ => rfl) (fun _ => rfl)
  rw [hnorm]; exact h

/-! ## 4. Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: exact weight-`2` Petersson reproducing property for every
`f ∈ S₂(Γ₀(11))` (the first nontrivial weight-`2` level, `dim S₂(Γ₀(11)) = 1`). -/
example (f : CuspForm (Gamma0 11) (2 : ℤ)) :
    peterssonInner (Gamma0 11) (2 : ℤ) (poincareSeriesWeight2Gamma0 11 1 le_rfl) f =
      (1 / (4 * π * (1 : ℂ))) * RamanujanPeterssonGeneral.coeff f 1 :=
  peterssonInner_poincareSeriesWeight2Gamma0_eq 11 le_rfl f

end Foundations.LibGL2.Weight2Petersson
