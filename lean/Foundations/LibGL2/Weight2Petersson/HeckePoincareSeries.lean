/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Foundations.LibGL2.PoincareFourier
import Foundations.LibGL2.Weight2Petersson.BruhatIntegralS
import Foundations.LibGL2.Weight2Petersson.CuspedKloostermanWeil

/-!
# Hecke `s`-Regularized Weight-`2` Poincaré Series `P_{2,m,χ}(z, s)` (`Re(s) > 0`)

Defines the Hecke `s`-regularized weight-`2` Poincaré series `poincareWeight2Fun q χ m z s`
for `Re(s) > 0`, proves its absolute/locally uniform convergence, exact `Γ₀(q)` nebentypus-`χ`
slash law, `q`-periodicity at every cusp `α ∈ SL(2, ℤ)`, and cusped bottom-row parameterization
(the cusp-`α` Bruhat Fourier coefficient identity `poincareWeight2Fun_cusp_fourierCoeff` follows in
`HeckePoincareFourier.lean`).

* `poincareWeight2Term` & `poincareWeight2Fun`: `∑_r conj(χ(d_r)) j(γ_r, z)^{-2} Im(γ_r • z)^s e(m (γ_r • z))`.
* `poincareWeight2Fun_slash_gamma0`: exact weight-`2` nebentypus-`χ` slash invariance on `Γ₀(q)` for `Re(s) > 0`.
* `poincareWeight2Fun_cusp_periodic`: `x ↦ (poincareWeight2Fun q χ m · s ∣[2] α)(x + iy)` is `q`-periodic and continuous.
* `CuspedBottomRow`, `cuspedRep`, `cuspedBottomRowEquiv`, & `poincareWeight2Term_cuspedRep`.
-/

set_option autoImplicit false

namespace Foundations.LibGL2.Weight2Petersson

open Complex Real MeasureTheory UpperHalfPlane ModularForm ModularGroup CongruenceSubgroup
open Matrix.SpecialLinearGroup EisensteinSeries Filter Set Topology
open Foundations.LibGL2 FormalMath.ModularForms
open scoped MatrixGroups Modular ModularForm Real ComplexConjugate BigOperators

/-! ## 1. Hecke `s`-Regularized Weight-`2` Poincaré Series (`Re(s) > 0`) -/

/-- Individual term of the Hecke `s`-regularized weight-`2` Poincaré series:
`conj (χ (γ 1 1)) * (denom γ z)^(-2) * ((γ • z).im : ℂ)^s * exp(2πi m (γ • z))`. -/
noncomputable def poincareWeight2Term (q : ℕ) (χ : DirichletCharacter ℂ q) (m : ℕ)
    (γ : SL(2, ℤ)) (z : ℍ) (s : ℂ) : ℂ :=
  conj (χ ((γ 1 1 : ℤ) : ZMod q)) *
    (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z) ^ (-(2 : ℤ)) *
    (((γ • z).im : ℝ) : ℂ) ^ s *
    Complex.exp (2 * π * Complex.I * (m : ℂ) * ((γ • z : ℍ) : ℂ))

/-- The raw Hecke `s`-regularized weight-`2` Poincaré series summed over `Γ̄_∞ \ Γ̄₀(q)`. -/
noncomputable def poincareWeight2Fun (q : ℕ) (χ : DirichletCharacter ℂ q) (m : ℕ)
    (z : ℍ) (s : ℂ) : ℂ :=
  ∑' r : PoincareBottomRow q, poincareWeight2Term q χ m (poincareRep r) z s

/-- Exact imaginary part transformation for `γ ∈ SL(2, ℤ)`: `(γ • z).im = z.im / ‖denom γ z‖^2`. -/
lemma sl2z_smul_im (γ : SL(2, ℤ)) (z : ℍ) :
    (γ • z).im = z.im / ‖UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z‖ ^ 2 := by
  change ((γ : GL (Fin 2) ℝ) • z).im = _
  rw [UpperHalfPlane.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq]
  simp

lemma poincareWeight2Term_T_zpow_mul (q : ℕ) (χ : DirichletCharacter ℂ q) (m : ℕ)
    (n : ℤ) (γ : SL(2, ℤ)) (z : ℍ) (s : ℂ) :
    poincareWeight2Term q χ m (ModularGroup.T ^ n * γ) z s = poincareWeight2Term q χ m γ z s := by
  have hc : (ModularGroup.T ^ n * γ) 1 0 = γ 1 0 := by
    change ((ModularGroup.T ^ n).1 * γ.1) 1 0 = γ 1 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T_zpow]
  have hd : (ModularGroup.T ^ n * γ) 1 1 = γ 1 1 := by
    change ((ModularGroup.T ^ n).1 * γ.1) 1 1 = γ 1 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T_zpow]
  have hden : UpperHalfPlane.denom ((ModularGroup.T ^ n * γ : SL(2, ℤ)) : GL (Fin 2) ℝ) z =
      UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z := by
    rw [denom_sl2z_apply, denom_sl2z_apply, hc, hd]
  have hsmul : (((ModularGroup.T ^ n * γ) • z : ℍ) : ℂ) = (n : ℂ) + ((γ • z : ℍ) : ℂ) := by
    rw [mul_smul, UpperHalfPlane.modular_T_zpow_smul]; simp
  have him : ((ModularGroup.T ^ n * γ) • z).im = (γ • z).im := by
    simpa [Complex.add_im] using congrArg Complex.im hsmul
  have hexp : Complex.exp (2 * π * Complex.I * (m : ℂ) * ((n : ℂ) + ((γ • z : ℍ) : ℂ))) =
      Complex.exp (2 * π * Complex.I * (m : ℂ) * ((γ • z : ℍ) : ℂ)) := by
    rw [mul_add, Complex.exp_add]
    have h1 : Complex.exp (2 * π * Complex.I * (m : ℂ) * (n : ℂ)) = 1 := by
      rw [show 2 * π * Complex.I * (m : ℂ) * (n : ℂ) = (((m : ℤ) * n : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I ((m : ℤ) * n)
    rw [h1, one_mul]
  unfold poincareWeight2Term
  rw [hd, hden, him, hsmul, hexp]

lemma poincareWeight2Term_neg_one_mul {q : ℕ} {χ : DirichletCharacter ℂ q}
    (hχ : χ (-1) = 1) (m : ℕ) (γ : SL(2, ℤ)) (z : ℍ) (s : ℂ) :
    poincareWeight2Term q χ m ((-1 : SL(2, ℤ)) * γ) z s = poincareWeight2Term q χ m γ z s := by
  have hc : ((-1 : SL(2, ℤ)) * γ) 1 0 = -(γ 1 0) := by simp
  have hd : ((-1 : SL(2, ℤ)) * γ) 1 1 = -(γ 1 1) := by simp
  have hden : UpperHalfPlane.denom (((-1 : SL(2, ℤ)) * γ : SL(2, ℤ)) : GL (Fin 2) ℝ) z =
      -(UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z) := by
    rw [denom_sl2z_apply, denom_sl2z_apply, hc, hd]; push_cast; ring
  have hsmul : ((-1 : SL(2, ℤ)) * γ) • z = γ • z := by
    rw [mul_smul]; apply UpperHalfPlane.ext; simp
  have hchi : conj (χ (((-(γ 1 1) : ℤ) : ZMod q))) = conj (χ ((γ 1 1 : ℤ) : ZMod q)) := by
    rw [Int.cast_neg, show -((γ 1 1 : ℤ) : ZMod q) = (-1 : ZMod q) * ((γ 1 1 : ℤ) : ZMod q) by ring,
      map_mul, hχ, one_mul]
  have hpow : (-(UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z)) ^ (-(2 : ℤ)) =
      (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z) ^ (-(2 : ℤ)) := by
    rw [show -(UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z) = (-1 : ℂ) * UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z by ring,
      mul_zpow]; norm_num
  unfold poincareWeight2Term
  rw [hd, hden, hsmul, hchi, hpow]

lemma poincareWeight2Term_mul_right {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (m : ℕ)
    {γ σ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 q) (hσ : σ ∈ Gamma0 q) (z : ℍ) (s : ℂ) :
    poincareWeight2Term q χ m γ (σ • z) s * (UpperHalfPlane.denom (σ : GL (Fin 2) ℝ) z) ^ (-(2 : ℤ)) =
      χ ((σ 1 1 : ℤ) : ZMod q) * poincareWeight2Term q χ m (γ * σ) z s := by
  have hden := denom_sl2z_mul γ σ z
  have hd_mul : (((γ * σ) 1 1 : ℤ) : ZMod q) = ((γ 1 1 : ℤ) : ZMod q) * ((σ 1 1 : ℤ) : ZMod q) := by
    change (((γ.1 * σ.1) 1 1 : ℤ) : ZMod q) = _
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul, Gamma0_mem.mp hγ,
      zero_mul, zero_add]
  have hunit : IsUnit ((σ 1 1 : ℤ) : ZMod q) := by
    have hdet := σ.2; rw [Matrix.det_fin_two] at hdet
    have hcast := congrArg (Int.cast (R := ZMod q)) hdet
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_one, Gamma0_mem.mp hσ, mul_zero, sub_zero] at hcast
    exact isUnit_iff_exists_inv.mpr ⟨((σ 0 0 : ℤ) : ZMod q), by rw [mul_comm]; exact hcast⟩
  have hchi_unit : χ ((σ 1 1 : ℤ) : ZMod q) * conj (χ ((σ 1 1 : ℤ) : ZMod q)) = 1 := by
    rw [mul_comm, Complex.conj_mul',
      show ‖χ ((σ 1 1 : ℤ) : ZMod q)‖ = 1 from by simpa using χ.unit_norm_eq_one hunit.unit]
    norm_num
  unfold poincareWeight2Term
  rw [hd_mul, map_mul, map_mul, hden, mul_zpow, mul_smul]
  calc conj (χ ((γ 1 1 : ℤ) : ZMod q)) * (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) ((σ • z : ℍ) : ℂ)) ^ (-(2 : ℤ)) *
        (((γ • (σ • z)).im : ℝ) : ℂ) ^ s *
        Complex.exp (2 * π * Complex.I * (m : ℂ) * ((γ • (σ • z) : ℍ) : ℂ)) *
        (UpperHalfPlane.denom (σ : GL (Fin 2) ℝ) z) ^ (-(2 : ℤ))
      = (χ ((σ 1 1 : ℤ) : ZMod q) * conj (χ ((σ 1 1 : ℤ) : ZMod q))) *
        (conj (χ ((γ 1 1 : ℤ) : ZMod q)) *
          ((UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) ((σ • z : ℍ) : ℂ)) ^ (-(2 : ℤ)) *
            (UpperHalfPlane.denom (σ : GL (Fin 2) ℝ) z) ^ (-(2 : ℤ))) *
          (((γ • (σ • z)).im : ℝ) : ℂ) ^ s *
          Complex.exp (2 * π * Complex.I * (m : ℂ) * ((γ • (σ • z) : ℍ) : ℂ))) := by
          rw [hchi_unit, one_mul]; ring
    _ = _ := by ring

/-- Pointwise norm bound for `poincareWeight2Term` slashed by any `α ∈ SL(2, ℤ)`. -/
lemma norm_poincareWeight2Term_slash_le (q : ℕ) (χ : DirichletCharacter ℂ q) (m : ℕ)
    (γ α : SL(2, ℤ)) (z : ℍ) (s : ℂ) :
    ‖poincareWeight2Term q χ m γ (α • z) s * (UpperHalfPlane.denom (α : GL (Fin 2) ℝ) z) ^ (-(2 : ℤ))‖ ≤
      z.im ^ s.re * ‖UpperHalfPlane.denom ((γ * α : SL(2, ℤ)) : GL (Fin 2) ℝ) z‖ ^ (-(2 + 2 * s.re)) := by
  have hden := denom_sl2z_mul γ α z
  have hpos_d : 0 < ‖UpperHalfPlane.denom ((γ * α : SL(2, ℤ)) : GL (Fin 2) ℝ) z‖ :=
    norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero _ z)
  have him : (γ • (α • z)).im = z.im / ‖UpperHalfPlane.denom ((γ * α : SL(2, ℤ)) : GL (Fin 2) ℝ) z‖ ^ 2 := by
    rw [← mul_smul, sl2z_smul_im]
  have hre : (2 * π * Complex.I * (m : ℂ) * ((γ • (α • z) : ℍ) : ℂ)).re = -2 * π * (m : ℝ) * (γ • (α • z)).im := by
    simp [Complex.mul_re, Complex.mul_im]
  have hexp_le : ‖Complex.exp (2 * π * Complex.I * (m : ℂ) * ((γ • (α • z) : ℍ) : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp, hre, Real.exp_le_one_iff]
    have : 0 ≤ 2 * π * (m : ℝ) * (γ • (α • z)).im := by have := (γ • (α • z)).im_pos; positivity
    linarith
  have hnorm_im : ‖(((γ • (α • z)).im : ℝ) : ℂ) ^ s‖ =
      z.im ^ s.re * ‖UpperHalfPlane.denom ((γ * α : SL(2, ℤ)) : GL (Fin 2) ℝ) z‖ ^ (-(2 * s.re)) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (γ • (α • z)).im_pos, him,
      Real.div_rpow z.im_pos.le (sq_nonneg _), div_eq_mul_inv,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos_d.le, ← Real.rpow_neg hpos_d.le]
    norm_cast
  have hden_norm : ‖(UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) ((α • z : ℍ) : ℂ)) ^ (-(2 : ℤ))‖ *
      ‖(UpperHalfPlane.denom (α : GL (Fin 2) ℝ) z) ^ (-(2 : ℤ))‖ =
      ‖UpperHalfPlane.denom ((γ * α : SL(2, ℤ)) : GL (Fin 2) ℝ) z‖ ^ (-(2 : ℝ)) := by
    rw [← norm_mul, ← mul_zpow, ← hden, norm_zpow, ← Real.rpow_intCast]; norm_cast
  unfold poincareWeight2Term
  rw [norm_mul, norm_mul, norm_mul, norm_mul, RCLike.norm_conj, hnorm_im]
  calc ‖χ ((γ 1 1 : ℤ) : ZMod q)‖ *
        ‖(UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) ((α • z : ℍ) : ℂ)) ^ (-(2 : ℤ))‖ *
        (z.im ^ s.re * ‖UpperHalfPlane.denom ((γ * α : SL(2, ℤ)) : GL (Fin 2) ℝ) z‖ ^ (-(2 * s.re))) *
        ‖Complex.exp _‖ * ‖(UpperHalfPlane.denom (α : GL (Fin 2) ℝ) z) ^ (-(2 : ℤ))‖
      ≤ 1 * ‖(UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) ((α • z : ℍ) : ℂ)) ^ (-(2 : ℤ))‖ *
        (z.im ^ s.re * ‖UpperHalfPlane.denom ((γ * α : SL(2, ℤ)) : GL (Fin 2) ℝ) z‖ ^ (-(2 * s.re))) *
        1 * ‖(UpperHalfPlane.denom (α : GL (Fin 2) ℝ) z) ^ (-(2 : ℤ))‖ := by
        have hχ := χ.norm_le_one ((γ 1 1 : ℤ) : ZMod q)
        gcongr
    _ = z.im ^ s.re * ((‖(UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) ((α • z : ℍ) : ℂ)) ^ (-(2 : ℤ))‖ *
          ‖(UpperHalfPlane.denom (α : GL (Fin 2) ℝ) z) ^ (-(2 : ℤ))‖) *
          ‖UpperHalfPlane.denom ((γ * α : SL(2, ℤ)) : GL (Fin 2) ℝ) z‖ ^ (-(2 * s.re))) := by ring
    _ = z.im ^ s.re * ‖UpperHalfPlane.denom ((γ * α : SL(2, ℤ)) : GL (Fin 2) ℝ) z‖ ^ (-(2 + 2 * s.re)) := by
        rw [hden_norm, ← Real.rpow_add hpos_d]; congr 2; ring

/-- Local uniform convergence on compacta of `ℍ` for `(poincareWeight2Fun q χ m · s ∣[2] α)` when `0 < s.re`. -/
theorem poincareWeight2Fun_slash_tendstoLocallyUniformly (q : ℕ) (χ : DirichletCharacter ℂ q) (m : ℕ)
    (α : SL(2, ℤ)) {s : ℂ} (hs : 0 < s.re) :
    TendstoLocallyUniformly
      (fun (F : Finset (PoincareBottomRow q)) (z : ℍ) =>
        ∑ r ∈ F, poincareWeight2Term q χ m (poincareRep r) (α • z) s *
          (UpperHalfPlane.denom (α : GL (Fin 2) ℝ) z) ^ (-(2 : ℤ)))
      (fun z : ℍ => ((fun w => poincareWeight2Fun q χ m w s) ∣[(2 : ℤ)] α) z) atTop := by
  have hσ : (2 : ℝ) < 2 + 2 * s.re := by linarith
  have hbase : Summable fun r : PoincareBottomRow q =>
      ‖(![(poincareRep r * α) 1 0, (poincareRep r * α) 1 1] : Fin 2 → ℤ)‖ ^ (-(2 + 2 * s.re)) := by
    refine (summable_bottomRowVec_rpow α hσ).congr fun r => ?_
    rw [Real.rpow_neg (norm_nonneg _)]
  simp only [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨A, B, hB, HABK⟩ := subset_verticalStrip_of_isCompact hK
  have hM : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ K, z.im ^ s.re ≤ M := by
    by_cases hKne : K.Nonempty
    · have hc : ContinuousOn (fun z : ℍ => z.im ^ s.re) K :=
        (UpperHalfPlane.continuous_im.rpow_const fun z => Or.inl z.im_pos.ne').continuousOn
      obtain ⟨z₀, _, hz₀⟩ := hK.exists_isMaxOn hKne hc
      exact ⟨z₀.im ^ s.re, Real.rpow_nonneg z₀.im_pos.le _, fun z hz => hz₀ hz⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hKne; subst hKne; exact ⟨0, le_rfl, fun _ h => h.elim⟩
  obtain ⟨M, hM0, hMK⟩ := hM
  have hlim : TendstoUniformlyOn
      (fun (F : Finset (PoincareBottomRow q)) (z : ℍ) =>
        ∑ r ∈ F, poincareWeight2Term q χ m (poincareRep r) (α • z) s *
          (UpperHalfPlane.denom (α : GL (Fin 2) ℝ) z) ^ (-(2 : ℤ)))
      (fun z : ℍ => ∑' r : PoincareBottomRow q,
        poincareWeight2Term q χ m (poincareRep r) (α • z) s *
          (UpperHalfPlane.denom (α : GL (Fin 2) ℝ) z) ^ (-(2 : ℤ))) atTop K := by
    refine tendstoUniformlyOn_tsum
      (hu := hbase.mul_left (M * EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ^ (-(2 + 2 * s.re))))
      (fun r z hz => ?_)
    refine (norm_poincareWeight2Term_slash_le q χ m (poincareRep r) α z s).trans ?_
    let v : Fin 2 → ℤ := ![(poincareRep r * α) 1 0, (poincareRep r * α) 1 1]
    have hden : ‖UpperHalfPlane.denom ((poincareRep r * α : SL(2, ℤ)) : GL (Fin 2) ℝ) z‖ =
        ‖(v 0 : ℂ) * (z : ℂ) + (v 1 : ℂ)‖ := by rw [denom_sl2z_apply]; simp [v]
    rw [hden]
    have hbd := EisensteinSeries.summand_bound_of_mem_verticalStrip (k := 2 + 2 * s.re)
      (by linarith) v hB (HABK hz)
    calc z.im ^ s.re * ‖(v 0 : ℂ) * (z : ℂ) + (v 1 : ℂ)‖ ^ (-(2 + 2 * s.re))
        ≤ M * (EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ^ (-(2 + 2 * s.re)) * ‖v‖ ^ (-(2 + 2 * s.re))) :=
          mul_le_mul (hMK z hz) hbd (Real.rpow_nonneg (norm_nonneg _) _) hM0
      _ = _ := by ring
  refine hlim.congr_right fun z _ => ?_
  dsimp only
  rw [ModularForm.SL_slash_apply, poincareWeight2Fun, ← tsum_mul_right]

lemma summable_poincareWeight2Term_slash (q : ℕ) (χ : DirichletCharacter ℂ q) (m : ℕ)
    (α : SL(2, ℤ)) (z : ℍ) {s : ℂ} (hs : 0 < s.re) :
    Summable fun r : PoincareBottomRow q =>
      poincareWeight2Term q χ m (poincareRep r) (α • z) s *
        (UpperHalfPlane.denom (α : GL (Fin 2) ℝ) z) ^ (-(2 : ℤ)) := by
  have hσ : (2 : ℝ) < 2 + 2 * s.re := by linarith
  have hbase : Summable fun r : PoincareBottomRow q =>
      ‖(![(poincareRep r * α) 1 0, (poincareRep r * α) 1 1] : Fin 2 → ℤ)‖ ^ (-(2 + 2 * s.re)) :=
    (summable_bottomRowVec_rpow α hσ).congr fun r => by rw [Real.rpow_neg (norm_nonneg _)]
  obtain ⟨A, B, hB, hz⟩ := subset_verticalStrip_of_isCompact (isCompact_singleton (x := z))
  refine Summable.of_norm_bounded
    (hbase.mul_left (z.im ^ s.re * EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ^ (-(2 + 2 * s.re)))) fun r => ?_
  refine (norm_poincareWeight2Term_slash_le q χ m (poincareRep r) α z s).trans ?_
  let v : Fin 2 → ℤ := ![(poincareRep r * α) 1 0, (poincareRep r * α) 1 1]
  have hden : ‖UpperHalfPlane.denom ((poincareRep r * α : SL(2, ℤ)) : GL (Fin 2) ℝ) z‖ =
      ‖(v 0 : ℂ) * (z : ℂ) + (v 1 : ℂ)‖ := by rw [denom_sl2z_apply]; simp [v]
  rw [hden]
  have hbd := EisensteinSeries.summand_bound_of_mem_verticalStrip (k := 2 + 2 * s.re)
    (by linarith) v hB (hz rfl)
  calc z.im ^ s.re * ‖(v 0 : ℂ) * (z : ℂ) + (v 1 : ℂ)‖ ^ (-(2 + 2 * s.re))
      ≤ z.im ^ s.re * (EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ^ (-(2 + 2 * s.re)) * ‖v‖ ^ (-(2 + 2 * s.re))) :=
        mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg z.im_pos.le _)
    _ = _ := by ring

lemma continuous_poincareWeight2Fun_slash (q : ℕ) (χ : DirichletCharacter ℂ q) (m : ℕ)
    (α : SL(2, ℤ)) {s : ℂ} (hs : 0 < s.re) :
    Continuous fun z : ℍ => ((fun w => poincareWeight2Fun q χ m w s) ∣[(2 : ℤ)] α) z := by
  have hterm_cont : ∀ r : PoincareBottomRow q,
      Continuous fun z : ℍ =>
        poincareWeight2Term q χ m (poincareRep r) (α • z) s *
          (UpperHalfPlane.denom (α : GL (Fin 2) ℝ) z) ^ (-(2 : ℤ)) := fun r => by
    have hact : Continuous fun z : ℍ => (poincareRep r • (α • z) : ℍ) :=
      (continuous_const_smul (poincareRep r : GL (Fin 2) ℝ)).comp (continuous_const_smul (α : GL (Fin 2) ℝ))
    have hden1 : Continuous fun z : ℍ => (UpperHalfPlane.denom (poincareRep r : GL (Fin 2) ℝ) ((α • z : ℍ) : ℂ)) ^ (-(2 : ℤ)) :=
      ((continuous_const.mul (UpperHalfPlane.continuous_coe.comp (continuous_const_smul (α : GL (Fin 2) ℝ)))).add continuous_const).zpow₀
        _ fun z => Or.inl (by simpa [denom_sl2z_apply] using UpperHalfPlane.denom_ne_zero (poincareRep r : GL (Fin 2) ℝ) (α • z))
    have hden2 : Continuous fun z : ℍ => (UpperHalfPlane.denom (α : GL (Fin 2) ℝ) z) ^ (-(2 : ℤ)) :=
      ((continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const).zpow₀
        _ fun z => Or.inl (by simpa [denom_sl2z_apply] using UpperHalfPlane.denom_ne_zero (α : GL (Fin 2) ℝ) z)
    have him : Continuous fun z : ℍ => (((poincareRep r • (α • z)).im : ℝ) : ℂ) ^ s :=
      Continuous.cpow (Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_im.comp hact))
        continuous_const fun z => Complex.mem_slitPlane_iff.mpr
          (Or.inl (by simp only [Complex.ofReal_re]; exact (poincareRep r • (α • z)).im_pos))
    have hexp : Continuous fun z : ℍ =>
        Complex.exp (2 * π * Complex.I * (m : ℂ) * ((poincareRep r • (α • z) : ℍ) : ℂ)) :=
      Complex.continuous_exp.comp (continuous_const.mul (UpperHalfPlane.continuous_coe.comp hact))
    unfold poincareWeight2Term
    exact (((continuous_const.mul hden1).mul him).mul hexp).mul hden2
  refine (poincareWeight2Fun_slash_tendstoLocallyUniformly q χ m α hs).continuous
    (Filter.Eventually.of_forall fun F => ?_).frequently
  classical
  induction F using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hterm_cont a).add ih

/-- Exact weight-`2` nebentypus-`χ` slash invariance of `poincareWeight2Fun q χ m · s` on `Γ₀(q)` for `Re(s) > 0`. -/
theorem poincareWeight2Fun_slash_gamma0 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ (-1) = 1) (m : ℕ) {σ : SL(2, ℤ)} (hσ : σ ∈ Gamma0 q) (z : ℍ)
    {s : ℂ} (_hs : 0 < s.re) :
    ((fun w => poincareWeight2Fun q χ m w s) ∣[(2 : ℤ)] σ) z =
      χ ((σ 1 1 : ℤ) : ZMod q) * poincareWeight2Fun q χ m z s := by
  have hterm : ∀ r : PoincareBottomRow q,
      poincareWeight2Term q χ m (poincareRep ((bottomRowMulEquiv σ hσ).symm r)) (σ • z) s *
          (UpperHalfPlane.denom (σ : GL (Fin 2) ℝ) z) ^ (-(2 : ℤ)) =
        χ ((σ 1 1 : ℤ) : ZMod q) * poincareWeight2Term q χ m (poincareRep r) z s := fun r => by
    let r' := (bottomRowMulEquiv σ hσ).symm r
    have hr_eq : bottomRowOf (poincareRep r' * σ) (mul_mem (poincareRep_mem_gamma0 r') hσ) = r :=
      (bottomRowMulEquiv σ hσ).apply_symm_apply r
    rw [poincareWeight2Term_mul_right m (poincareRep_mem_gamma0 r') hσ z s]
    refine congrArg (χ ((σ 1 1 : ℤ) : ZMod q) * ·) ?_
    obtain ⟨b, n, hfac⟩ := eq_sign_T_zpow_mul_poincareRep
      (poincareRep r' * σ) (mul_mem (poincareRep_mem_gamma0 r') hσ)
    rw [hfac, hr_eq, mul_assoc]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [poincareWeight2Term_neg_one_mul hχ, poincareWeight2Term_T_zpow_mul]
    · simp only [↓reduceIte, one_mul]
      rw [poincareWeight2Term_T_zpow_mul]
  rw [ModularForm.SL_slash_apply, poincareWeight2Fun, ← tsum_mul_right, poincareWeight2Fun, ← tsum_mul_left]
  refine (Equiv.tsum_eq (bottomRowMulEquiv σ hσ).symm _).symm.trans ?_
  exact tsum_congr hterm

/-- `q`-periodicity of `x ↦ (poincareWeight2Fun q χ m · s ∣[2] α) (x + iy)` at EVERY cusp `α ∈ SL(2, ℤ)`. -/
theorem poincareWeight2Fun_cusp_periodic {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ (-1) = 1) (m : ℕ) (α : SL(2, ℤ)) {y : ℝ} (hy : 0 < y) {s : ℂ} (hs : 0 < s.re) :
    Function.Periodic (fun x : ℝ =>
      ((fun w => poincareWeight2Fun q χ m w s) ∣[(2 : ℤ)] α) ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simp [hy]⟩)
      (q : ℝ) := by
  intro x
  let z : ℍ := ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simp [hy]⟩
  let τq : SL(2, ℤ) := ModularGroup.T ^ (q : ℤ)
  let σ : SL(2, ℤ) := α * τq * α⁻¹
  have hτq_z : τq • z = ⟨((x + (q : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I, by simp [hy]⟩ := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.modular_T_zpow_smul]
    simp [z]; ring
  have hτq_mat : τq.1 = !![1, (q : ℤ); 0, 1] := by
    simpa [τq] using ModularGroup.coe_T_zpow (q : ℤ)
  have hσ_mod : ∀ i j : Fin 2, ((σ i j : ℤ) : ZMod q) = if i = j then 1 else 0 := by
    have hτ1 : τq.1.map (Int.castRingHom (ZMod q)) = 1 := by
      rw [hτq_mat]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hmul_id : (α.1.map (Int.castRingHom (ZMod q))) * (α⁻¹.1.map (Int.castRingHom (ZMod q))) = 1 := by
      rw [← Matrix.map_mul, show α.1 * α⁻¹.1 = 1 from congrArg Subtype.val (mul_inv_cancel α)]
      exact Matrix.map_one (Int.castRingHom (ZMod q)) (map_zero _) (map_one _)
    have hσ_map : σ.1.map (Int.castRingHom (ZMod q)) = 1 := by
      change (α.1 * τq.1 * α⁻¹.1).map (Int.castRingHom (ZMod q)) = 1
      rw [Matrix.map_mul, Matrix.map_mul, hτ1, Matrix.mul_one, hmul_id]
    intro i j
    simpa [Matrix.one_apply] using congrFun (congrFun hσ_map i) j
  have hσ_mem : σ ∈ Gamma0 q := by rw [Gamma0_mem]; simpa using hσ_mod 1 0
  have hσ_11 : ((σ 1 1 : ℤ) : ZMod q) = 1 := by simpa using hσ_mod 1 1
  have hcomm : α * τq = σ * α := by simp [σ, mul_assoc]
  have hden_τq : UpperHalfPlane.denom (τq : GL (Fin 2) ℝ) z = 1 := by
    rw [denom_sl2z_apply]
    have h10 : τq 1 0 = 0 := by simpa using congrFun (congrFun hτq_mat 1) 0
    have h11 : τq 1 1 = 1 := by simpa using congrFun (congrFun hτq_mat 1) 1
    simp [h10, h11]
  have hden_eq : UpperHalfPlane.denom (α : GL (Fin 2) ℝ) ((τq • z : ℍ) : ℂ) =
      UpperHalfPlane.denom (σ : GL (Fin 2) ℝ) ((α • z : ℍ) : ℂ) * UpperHalfPlane.denom (α : GL (Fin 2) ℝ) z := by
    calc UpperHalfPlane.denom (α : GL (Fin 2) ℝ) ((τq • z : ℍ) : ℂ)
        = UpperHalfPlane.denom (α : GL (Fin 2) ℝ) ((τq • z : ℍ) : ℂ) * UpperHalfPlane.denom (τq : GL (Fin 2) ℝ) z := by
            rw [hden_τq, mul_one]
      _ = UpperHalfPlane.denom ((α * τq : SL(2, ℤ)) : GL (Fin 2) ℝ) z := (denom_sl2z_mul α τq z).symm
      _ = UpperHalfPlane.denom ((σ * α : SL(2, ℤ)) : GL (Fin 2) ℝ) z := by rw [hcomm]
      _ = UpperHalfPlane.denom (σ : GL (Fin 2) ℝ) ((α • z : ℍ) : ℂ) * UpperHalfPlane.denom (α : GL (Fin 2) ℝ) z :=
            denom_sl2z_mul σ α z
  dsimp only
  rw [← hτq_z, ModularForm.SL_slash_apply, ModularForm.SL_slash_apply]
  have hact : α • (τq • z) = σ • (α • z) := by rw [← mul_smul, hcomm, mul_smul]
  have hinv := poincareWeight2Fun_slash_gamma0 hχ m hσ_mem (α • z) hs
  rw [ModularForm.SL_slash_apply, hσ_11, map_one, one_mul] at hinv
  rw [hact, hden_eq, mul_zpow, ← mul_assoc, hinv]

/-! ## 2. Cusp-`α` Bottom-Row Bruhat Bijection & Periodized Fourier Coefficient (`Re(s) > 0`) -/

/-- Normalized bottom rows of `γ * α` as `γ` runs over `Γ̄_∞ \ Γ̄₀(q)`. -/
abbrev CuspedBottomRow (q : ℕ) (α : SL(2, ℤ)) : Type :=
  { r : ℤ × ℤ // (q : ℤ) ∣ r.1 * α 1 1 - r.2 * α 1 0 ∧ IsCoprime r.1 r.2 ∧
      (0 < r.1 ∨ (r.1 = 0 ∧ r.2 = 1)) }

/-- Canonical `SL(2, ℤ)` lift of a `CuspedBottomRow q α` via `poincareRep` at level `1`. -/
noncomputable def cuspedRep {q : ℕ} {α : SL(2, ℤ)} (r : CuspedBottomRow q α) : SL(2, ℤ) :=
  poincareRep (q := 1) ⟨r.1, one_dvd _, r.2.2.1, r.2.2.2⟩

lemma cuspedRep_10 {q : ℕ} {α : SL(2, ℤ)} (r : CuspedBottomRow q α) : (cuspedRep r) 1 0 = r.1.1 :=
  poincareRep_10 _

lemma cuspedRep_11 {q : ℕ} {α : SL(2, ℤ)} (r : CuspedBottomRow q α) : (cuspedRep r) 1 1 = r.1.2 :=
  poincareRep_11 _

lemma cuspedRep_mul_inv_mem_gamma0 {q : ℕ} {α : SL(2, ℤ)} (r : CuspedBottomRow q α) :
    cuspedRep r * α⁻¹ ∈ Gamma0 q := by
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h10 : (cuspedRep r * α⁻¹) 1 0 = r.1.1 * α 1 1 - r.1.2 * α 1 0 := by
    change ((cuspedRep r).1 * α⁻¹.1) 1 0 = _
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.SL2_inv_expl,
      Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, cuspedRep_10, cuspedRep_11]
    ring
  rw [h10]; exact r.2.1

lemma cuspedRep_mul_inv_11 {q : ℕ} {α : SL(2, ℤ)} (r : CuspedBottomRow q α) :
    (cuspedRep r * α⁻¹) 1 1 = -(r.1.1 * α 0 1) + r.1.2 * α 0 0 := by
  change ((cuspedRep r).1 * α⁻¹.1) 1 1 = _
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.SL2_inv_expl,
    Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, cuspedRep_10, cuspedRep_11]
  ring

/-- Map `PoincareBottomRow q → CuspedBottomRow q α` via right multiplication by `α`. -/
noncomputable def cuspedBottomRowOf (q : ℕ) (α : SL(2, ℤ)) (r : PoincareBottomRow q) :
    CuspedBottomRow q α :=
  let β := poincareRep r * α
  have h1 : (q : ℤ) ∣ β 1 0 * α 1 1 - β 1 1 * α 1 0 := by
    have heq : β 1 0 * α 1 1 - β 1 1 * α 1 0 = (poincareRep r) 1 0 := by
      have h : (β * α⁻¹) 1 0 = (poincareRep r) 1 0 := by simp [β]
      rw [← h]; symm; change (β.1 * α⁻¹.1) 1 0 = _
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.SL2_inv_expl,
        Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
    rw [heq, poincareRep_10]; exact r.2.1
  have hcop : IsCoprime (β 1 0) (β 1 1) := by
    refine ⟨-(β 0 1), β 0 0, ?_⟩; have hdet := β.2; rw [Matrix.det_fin_two] at hdet; linarith
  if h : 0 < β 1 0 ∨ (β 1 0 = 0 ∧ 0 < β 1 1) then
    ⟨(β 1 0, β 1 1), h1, hcop, by
      rcases h with hpos | ⟨hc0, hdpos⟩
      · exact Or.inl hpos
      · right; refine ⟨hc0, ?_⟩
        rw [hc0] at hcop
        rcases Int.isUnit_iff.mp (isCoprime_zero_left.mp hcop) with hd1 | hdm1 <;> omega⟩
  else
    ⟨(-(β 1 0), -(β 1 1)), by
      have : -(β 1 0) * α 1 1 - -(β 1 1) * α 1 0 = -(β 1 0 * α 1 1 - β 1 1 * α 1 0) := by ring
      rw [this]; exact dvd_neg.mpr h1, hcop.neg_left.neg_right, by
      push Not at h
      rcases lt_or_eq_of_le h.1 with hneg | hc0
      · exact Or.inl (by omega)
      · right; refine ⟨by omega, ?_⟩
        rw [hc0] at hcop
        rcases Int.isUnit_iff.mp (isCoprime_zero_left.mp hcop) with hd1 | hdm1
        · exfalso; have := h.2 hc0; omega
        · omega⟩

private lemma cuspedBottomRowOf_val_pos {q : ℕ} {α : SL(2, ℤ)} {r : PoincareBottomRow q}
    (h : 0 < (poincareRep r * α) 1 0 ∨ ((poincareRep r * α) 1 0 = 0 ∧ 0 < (poincareRep r * α) 1 1)) :
    (cuspedBottomRowOf q α r).1 = ((poincareRep r * α) 1 0, (poincareRep r * α) 1 1) := by
  unfold cuspedBottomRowOf; simp only [h, ↓reduceDIte]

private lemma cuspedBottomRowOf_val_neg {q : ℕ} {α : SL(2, ℤ)} {r : PoincareBottomRow q}
    (h : ¬ (0 < (poincareRep r * α) 1 0 ∨ ((poincareRep r * α) 1 0 = 0 ∧ 0 < (poincareRep r * α) 1 1))) :
    (cuspedBottomRowOf q α r).1 = (-((poincareRep r * α) 1 0), -((poincareRep r * α) 1 1)) := by
  unfold cuspedBottomRowOf; simp only [h, ↓reduceDIte]

/-- Bijection between `PoincareBottomRow q` and `CuspedBottomRow q α` via right multiplication by `α`. -/
noncomputable def cuspedBottomRowEquiv (q : ℕ) (α : SL(2, ℤ)) :
    PoincareBottomRow q ≃ CuspedBottomRow q α where
  toFun := cuspedBottomRowOf q α
  invFun r := bottomRowOf (cuspedRep r * α⁻¹) (cuspedRep_mul_inv_mem_gamma0 r)
  left_inv r := by
    dsimp only
    let β := poincareRep r * α
    let c_r : CuspedBottomRow q α := cuspedBottomRowOf q α r
    have hrel : ∃ (s : Bool) (n : ℤ),
        cuspedRep c_r = (if s then (1 : SL(2, ℤ)) else (-1 : SL(2, ℤ))) * ModularGroup.T ^ n * β := by
      by_cases h : 0 < β 1 0 ∨ (β 1 0 = 0 ∧ 0 < β 1 1)
      · have hv := cuspedBottomRowOf_val_pos h
        have hc : (cuspedRep c_r) 1 0 = β 1 0 := by rw [cuspedRep_10]; exact congrArg Prod.fst hv
        have hd : (cuspedRep c_r) 1 1 = β 1 1 := by rw [cuspedRep_11]; exact congrArg Prod.snd hv
        obtain ⟨n, hn⟩ := sl2z_eq_T_zpow_mul_of_bottomRow hc hd
        exact ⟨true, n, by simpa using hn⟩
      · have hv := cuspedBottomRowOf_val_neg h
        have hc : (cuspedRep c_r) 1 0 = ((-1 : SL(2, ℤ)) * β) 1 0 := by
          rw [cuspedRep_10, congrArg Prod.fst hv]; simp [β]
        have hd : (cuspedRep c_r) 1 1 = ((-1 : SL(2, ℤ)) * β) 1 1 := by
          rw [cuspedRep_11, congrArg Prod.snd hv]; simp [β]
        obtain ⟨n, hn⟩ := sl2z_eq_T_zpow_mul_of_bottomRow hc hd
        refine ⟨false, n, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hcomm_neg : ModularGroup.T ^ n * (-1 : SL(2, ℤ)) = (-1 : SL(2, ℤ)) * ModularGroup.T ^ n := by
          ext i j; simp
        calc cuspedRep c_r = ModularGroup.T ^ n * ((-1 : SL(2, ℤ)) * β) := hn
          _ = (ModularGroup.T ^ n * (-1 : SL(2, ℤ))) * β := (mul_assoc _ _ _).symm
          _ = (-1 : SL(2, ℤ)) * ModularGroup.T ^ n * β := by rw [hcomm_neg]
    obtain ⟨b, n, hb⟩ := hrel
    have hmul : cuspedRep c_r * α⁻¹ =
        (if b then (1 : SL(2, ℤ)) else (-1 : SL(2, ℤ))) * ModularGroup.T ^ n * poincareRep r := by
      rw [hb]; simp only [β, mul_assoc, mul_inv_cancel, mul_one]
    have hmem : (if b then (1 : SL(2, ℤ)) else (-1 : SL(2, ℤ))) * ModularGroup.T ^ n * poincareRep r ∈ Gamma0 q := by
      rw [← hmul]; exact cuspedRep_mul_inv_mem_gamma0 c_r
    have hTmem : ModularGroup.T ^ n * poincareRep r ∈ Gamma0 q := by
      rw [Gamma0_mem]
      change (((ModularGroup.T ^ n).1 * (poincareRep r).1) 1 0 : ZMod q) = 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T_zpow, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        zero_mul, one_mul, zero_add]
      exact Gamma0_mem.mp (poincareRep_mem_gamma0 r)
    calc bottomRowOf (cuspedRep c_r * α⁻¹) (cuspedRep_mul_inv_mem_gamma0 c_r)
        = bottomRowOf ((if b then (1 : SL(2, ℤ)) else (-1 : SL(2, ℤ))) * (ModularGroup.T ^ n * poincareRep r))
            (by simpa [mul_assoc] using hmem) := by simp only [hmul, mul_assoc]
      _ = bottomRowOf (ModularGroup.T ^ n * poincareRep r) hTmem := by
            cases b
            · exact bottomRowOf_neg_one_mul hTmem (by simpa [mul_assoc] using hmem)
            · simp
      _ = bottomRowOf (poincareRep r) (poincareRep_mem_gamma0 r) :=
            bottomRowOf_T_zpow_mul n (poincareRep_mem_gamma0 r) hTmem
      _ = r := bottomRowOf_poincareRep r
  right_inv r := by
    dsimp only [cuspedBottomRowOf]
    obtain ⟨b, n, hfac⟩ := eq_sign_T_zpow_mul_poincareRep (cuspedRep r * α⁻¹) (cuspedRep_mul_inv_mem_gamma0 r)
    let eps : SL(2, ℤ) := if b then 1 else -1
    have heps_inv : eps * eps = 1 := by cases b <;> simp [eps]
    have hβ : poincareRep (bottomRowOf (cuspedRep r * α⁻¹) (cuspedRep_mul_inv_mem_gamma0 r)) * α =
        ModularGroup.T ^ (-n) * (eps * cuspedRep r) := by
      have h1 := congrArg (fun g => ModularGroup.T ^ (-n) * eps * g * α) hfac
      have hL : ModularGroup.T ^ (-n) * eps * (cuspedRep r * α⁻¹) * α =
          ModularGroup.T ^ (-n) * (eps * cuspedRep r) := by group
      have hR : ModularGroup.T ^ (-n) * eps * (eps * ModularGroup.T ^ n *
            poincareRep (bottomRowOf (cuspedRep r * α⁻¹) (cuspedRep_mul_inv_mem_gamma0 r))) * α =
          poincareRep (bottomRowOf (cuspedRep r * α⁻¹) (cuspedRep_mul_inv_mem_gamma0 r)) * α := by
        calc _ = (ModularGroup.T ^ (-n) * (eps * eps) * ModularGroup.T ^ n) *
              poincareRep (bottomRowOf (cuspedRep r * α⁻¹) (cuspedRep_mul_inv_mem_gamma0 r)) * α := by group
          _ = (ModularGroup.T ^ (-n) * ModularGroup.T ^ n) *
              poincareRep (bottomRowOf (cuspedRep r * α⁻¹) (cuspedRep_mul_inv_mem_gamma0 r)) * α := by rw [heps_inv, mul_one]
          _ = _ := by rw [← zpow_add, neg_add_cancel, zpow_zero, one_mul]
      rw [hL, hR] at h1; exact h1.symm
    have h10 : (poincareRep (bottomRowOf (cuspedRep r * α⁻¹) (cuspedRep_mul_inv_mem_gamma0 r)) * α) 1 0 =
        if b then r.1.1 else -r.1.1 := by
      rw [hβ]
      change ((ModularGroup.T ^ (-n)).1 * (eps * cuspedRep r).1) 1 0 = _
      simp only [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T_zpow]
      cases b <;> simp [eps, cuspedRep_10]
    have h11 : (poincareRep (bottomRowOf (cuspedRep r * α⁻¹) (cuspedRep_mul_inv_mem_gamma0 r)) * α) 1 1 =
        if b then r.1.2 else -r.1.2 := by
      rw [hβ]
      change ((ModularGroup.T ^ (-n)).1 * (eps * cuspedRep r).1) 1 1 = _
      simp only [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T_zpow]
      cases b <;> simp [eps, cuspedRep_11]
    have hr_pos : 0 < r.1.1 ∨ (r.1.1 = 0 ∧ 0 < r.1.2) := by
      rcases r.2.2.2 with h1 | ⟨h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h1, by omega⟩
    apply Subtype.ext
    cases b
    · have hnot : ¬ (0 < -r.1.1 ∨ (-r.1.1 = 0 ∧ 0 < -r.1.2)) := by omega
      simp only [h10, h11, Bool.false_eq_true, ↓reduceIte, hnot, ↓reduceDIte, neg_neg]
    · simp only [h10, h11, ↓reduceIte, hr_pos, ↓reduceDIte]

/-- Transporting `poincareWeight2Term` along `cuspedBottomRowEquiv`. -/
lemma poincareWeight2Term_cuspedRep {q : ℕ} {χ : DirichletCharacter ℂ q} (hχ : χ (-1) = 1)
    (m : ℕ) (α : SL(2, ℤ)) (r : CuspedBottomRow q α) (z : ℍ) (s : ℂ) :
    poincareWeight2Term q χ m (poincareRep ((cuspedBottomRowEquiv q α).symm r)) (α • z) s *
        (UpperHalfPlane.denom (α : GL (Fin 2) ℝ) z) ^ (-(2 : ℤ)) =
      conj (χ (((( -(r.1.1 * α 0 1) + r.1.2 * α 0 0 : ℤ) : ZMod q)))) *
        (UpperHalfPlane.denom (cuspedRep r : GL (Fin 2) ℝ) z) ^ (-(2 : ℤ)) *
        (((cuspedRep r • z).im : ℝ) : ℂ) ^ s *
        Complex.exp (2 * π * Complex.I * (m : ℂ) * ((cuspedRep r • z : ℍ) : ℂ)) := by
  have heq : poincareWeight2Term q χ m (poincareRep ((cuspedBottomRowEquiv q α).symm r)) (α • z) s =
      poincareWeight2Term q χ m (cuspedRep r * α⁻¹) (α • z) s := by
    have hsymm : (cuspedBottomRowEquiv q α).symm r =
        bottomRowOf (cuspedRep r * α⁻¹) (cuspedRep_mul_inv_mem_gamma0 r) := rfl
    rw [hsymm]
    symm
    obtain ⟨b, n, hfac⟩ := eq_sign_T_zpow_mul_poincareRep (cuspedRep r * α⁻¹) (cuspedRep_mul_inv_mem_gamma0 r)
    conv_lhs => rw [hfac]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_assoc]
      rw [poincareWeight2Term_neg_one_mul hχ, poincareWeight2Term_T_zpow_mul]
    · simp only [↓reduceIte, one_mul]
      rw [poincareWeight2Term_T_zpow_mul]
  rw [heq]
  unfold poincareWeight2Term
  have hact : (cuspedRep r * α⁻¹) • (α • z) = cuspedRep r • z := by rw [← mul_smul, inv_mul_cancel_right]
  have hden := denom_sl2z_mul (cuspedRep r * α⁻¹) α z
  rw [inv_mul_cancel_right] at hden
  rw [hact, cuspedRep_mul_inv_11]
  have hpow : (UpperHalfPlane.denom ((cuspedRep r * α⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ) ((α • z : ℍ) : ℂ)) ^ (-(2 : ℤ)) *
      (UpperHalfPlane.denom (α : GL (Fin 2) ℝ) z) ^ (-(2 : ℤ)) =
      (UpperHalfPlane.denom (cuspedRep r : GL (Fin 2) ℝ) z) ^ (-(2 : ℤ)) := by
    rw [← mul_zpow, ← hden]
  calc _ = conj (χ ((-(r.1.1 * α 0 1) + r.1.2 * α 0 0 : ℤ) : ZMod q)) *
          ((UpperHalfPlane.denom ((cuspedRep r * α⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ) ((α • z : ℍ) : ℂ)) ^ (-(2 : ℤ)) *
            (UpperHalfPlane.denom (α : GL (Fin 2) ℝ) z) ^ (-(2 : ℤ))) *
          (((cuspedRep r • z).im : ℝ) : ℂ) ^ s *
          Complex.exp (2 * π * Complex.I * (m : ℂ) * ((cuspedRep r • z : ℍ) : ℂ)) := by ring
    _ = _ := by rw [hpow]

/-! ## 3. Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: exact `Γ₀(5)` nebentypus slash invariance on non-identity `T ∈ Γ₀(5)`
(exercising `poincareWeight2Fun_slash_gamma0`) and `5`-periodicity at cusp `S` for
`poincareWeight2Fun 5 χ 1` at `s = 1`, for every even Dirichlet character `χ` mod `5`. -/
example (χ : DirichletCharacter ℂ 5) (hχ : χ (-1) = 1) (z : ℍ) :
    ((fun w => poincareWeight2Fun 5 χ 1 w 1) ∣[(2 : ℤ)] ModularGroup.T) z =
      χ ((ModularGroup.T 1 1 : ℤ) : ZMod 5) * poincareWeight2Fun 5 χ 1 z 1 ∧
    Function.Periodic (fun x : ℝ =>
      ((fun w => poincareWeight2Fun 5 χ 1 w 1) ∣[(2 : ℤ)] ModularGroup.S) ⟨(x : ℂ) + Complex.I, by simp⟩)
      (5 : ℝ) := by
  have hT : ModularGroup.T ∈ Gamma0 5 := by rw [Gamma0_mem]; simp [ModularGroup.T]
  refine ⟨poincareWeight2Fun_slash_gamma0 hχ 1 hT z (s := 1) (by norm_num), ?_⟩
  simpa using poincareWeight2Fun_cusp_periodic hχ 1 ModularGroup.S zero_lt_one (s := 1) (by norm_num)

end Foundations.LibGL2.Weight2Petersson
