/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-GL2` :
Completed `L`-function `Λ(s, f)` of a level-`q` cusp form `f : CuspForm (Gamma0 q) k` (`0 < k`)
built directly atop Mathlib's `ModularForms/LFunction.lean` (`WeakFEPair` / `IsStrongFEPair`),
with analytic continuation (`Differentiable ℂ`), functional equation
`Λ_std(s, f) = I^k Λ_std(1 - s, W_q f)` (and `ε_f Λ_std(1 - s, conjCuspForm f)`), exact link
to Mathlib's `ModularForm.Λ`, Dirichlet series `HasSum` for `Re s > 3/2`, and uniform
vertical-strip boundedness `‖Λ_std(z, f)‖ ≤ M` on every vertical strip `σ₁ ≤ Re z ≤ σ₂`.
-/
import Foundations.LibGL2.Steinberg
import Mathlib.NumberTheory.ModularForms.LFunction

/-!
# Level-`q` Completed `L`-Function, Analytic Continuation, Functional Equation & Vertical Strip Bounds

* `levelQFEPair q hk f`, `isStrongFEPair_levelQ q hk f`: Mathlib `IsStrongFEPair` from
  `t ↦ f (i t / √q)` and `t ↦ (W_q f) (i t / √q)`.
* `completedL q hk f`, `completedLStd q hk f`: completed `L`-function centered at `s ↔ k - s`
  and analytically normalized `Λ_std(s, f) := Λ(s + (k - 1)/2, f)` centered at `s ↔ 1 - s`.
* `differentiable_completedL`, `differentiable_completedLStd`: entirety on `ℂ`.
* `completedLStd_functional_equation`, `completedLStd_functional_equation_eigen`:
  functional equation `Λ_std(s, f) = I^k Λ_std(1 - s, W_q f)` and self-dual/eigenform form.
* `conjCuspForm f`: conjugate cusp form `f̄(τ) = conj (f (-conj τ))` via `GL₂(ℝ)` reflection.
* `completedL_eq_rpow_mul_mathlib_Λ` and `hasSum_completedLStd`: exact Dirichlet series for `Re s > 3/2`.
* `completedL_bounded_on_strip` and `completedLStd_bounded_on_strip`: uniform boundedness on
  every vertical strip `σ₁ ≤ Re z ≤ σ₂`.
-/

set_option autoImplicit false

namespace Foundations.LibGL2

open Complex UpperHalfPlane ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open Filter Asymptotics MeasureTheory Set
open FormalMath.ModularForms
open scoped MatrixGroups ModularForm Real Pointwise ComplexConjugate Topology

/-! ## 1. Imaginary-Axis Rapid Decay and Level-`q` `IsStrongFEPair` -/

private lemma tendsto_ofComplex_I_mul_div_sqrt (q : ℕ) [NeZero q] :
    Tendsto (fun t : ℝ => UpperHalfPlane.ofComplex (Complex.I * ((t / Real.sqrt q : ℝ) : ℂ)))
      atTop UpperHalfPlane.atImInfty := by
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q)))
  rw [UpperHalfPlane.atImInfty, tendsto_comap_iff]
  have hdiv : Tendsto (fun t : ℝ => t / Real.sqrt q) atTop atTop :=
    tendsto_id.atTop_div_const hsq
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hpos : 0 < t / Real.sqrt q := div_pos ht hsq
  have him : 0 < (Complex.I * ((t / Real.sqrt q : ℝ) : ℂ)).im := by simpa [Complex.mul_im] using hpos
  change t / Real.sqrt q = (UpperHalfPlane.ofComplex (Complex.I * ((t / Real.sqrt q : ℝ) : ℂ))).im
  rw [← UpperHalfPlane.coe_im, UpperHalfPlane.ofComplex_apply_of_im_pos him]
  simp [Complex.mul_im]

private lemma isBigO_cuspForm_imag_axis_div_sqrt {q : ℕ} [NeZero q] {k : ℤ}
    (f : CuspForm (Gamma0 q) k) (r : ℝ) :
    (fun t : ℝ => f (UpperHalfPlane.ofComplex (Complex.I * ((t / Real.sqrt q : ℝ) : ℂ))))
      =O[atTop] fun t : ℝ => t ^ r := by
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q)))
  obtain ⟨C, hCpos, hCO⟩ := ModularFormClass.exp_decay_sub_atImInfty' f
  have hval0 : valueAtInfty f = 0 := (CuspFormClass.zero_at_infty f).valueAtInfty_eq_zero
  have hCO' : (fun z : ℍ => f z) =O[UpperHalfPlane.atImInfty] fun z : ℍ => Real.exp (-C * z.im) := by
    simpa [hval0] using hCO
  refine (hCO'.comp_tendsto (tendsto_ofComplex_I_mul_div_sqrt q)).trans ?_
  have hC' : 0 < C / Real.sqrt q := div_pos hCpos hsq
  refine (EventuallyEq.isBigO ?_).trans (isLittleO_exp_neg_mul_rpow_atTop hC' r).isBigO
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hpos : 0 < t / Real.sqrt q := div_pos ht hsq
  have him : 0 < (Complex.I * ((t / Real.sqrt q : ℝ) : ℂ)).im := by simpa [Complex.mul_im] using hpos
  simp only [Function.comp_apply, ← UpperHalfPlane.coe_im,
    UpperHalfPlane.ofComplex_apply_of_im_pos him, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add]
  congr 1; ring

private lemma continuousOn_imag_axis_div_sqrt {q : ℕ} [NeZero q] {k : ℤ}
    (h : CuspForm (Gamma0 q) k) :
    ContinuousOn
      (fun t : ℝ => h (UpperHalfPlane.ofComplex (Complex.I * ((t / Real.sqrt q : ℝ) : ℂ))))
      (Ioi 0) := by
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q)))
  have hbase : ContinuousOn (fun u : ℝ => h (UpperHalfPlane.ofComplex (Complex.I * (u : ℂ)))) (Ioi 0) :=
    h.holo'.continuous.comp_continuousOn UpperHalfPlane.continuousOn_ofComplex_I_mul
  exact hbase.comp (continuousOn_id.div_const (Real.sqrt q)) fun t ht => div_pos ht hsq

/-- Mathlib `WeakFEPair` for a level-`q` cusp form `f ∈ S_k(Γ₀(q))` (`0 < k`),
pairing `t ↦ f (i t / √q)` with `t ↦ (W_q f) (i t / √q)`. -/
@[simps] noncomputable def levelQFEPair (q : ℕ) [NeZero q] {k : ℤ} (hk : 0 < k)
    (f : CuspForm (Gamma0 q) k) : WeakFEPair ℂ where
  f t := f (UpperHalfPlane.ofComplex (Complex.I * ((t / Real.sqrt q : ℝ) : ℂ)))
  g t := (frickeOp q k f) (UpperHalfPlane.ofComplex (Complex.I * ((t / Real.sqrt q : ℝ) : ℂ)))
  k := k
  hk := mod_cast hk
  ε := Complex.I ^ k
  hε := zpow_ne_zero _ Complex.I_ne_zero
  f₀ := 0
  g₀ := 0
  hf_int := (continuousOn_imag_axis_div_sqrt f).locallyIntegrableOn measurableSet_Ioi
  hg_int := (continuousOn_imag_axis_div_sqrt (frickeOp q k f)).locallyIntegrableOn measurableSet_Ioi
  h_feq t ht := by
    simpa [smul_eq_mul] using frickeOp_imag_axis q k f ht
  hf_top r := by simpa using isBigO_cuspForm_imag_axis_div_sqrt f r
  hg_top r := by simpa using isBigO_cuspForm_imag_axis_div_sqrt (frickeOp q k f) r

/-- For every level-`q` cusp form `f`, `levelQFEPair q hk f` is an `IsStrongFEPair` (`f₀ = g₀ = 0`). -/
lemma isStrongFEPair_levelQ (q : ℕ) [NeZero q] {k : ℤ} (hk : 0 < k)
    (f : CuspForm (Gamma0 q) k) : IsStrongFEPair (levelQFEPair q hk f) where
  hf₀ := rfl
  hg₀ := rfl

/-! ## 2. Completed `L`-Functions `completedL` & `completedLStd` and Functional Equation -/

/-- Level-`q` completed `L`-function `Λ(s, f) = ∫₀^∞ f(i t / √q) t^(s - 1) dt`
(centered at `s ↔ k - s`, equal to `q^(s/2) · ModularForm.Λ hk f s`). -/
noncomputable def completedL (q : ℕ) [NeZero q] {k : ℤ} (hk : 0 < k)
    (f : CuspForm (Gamma0 q) k) : ℂ → ℂ :=
  (levelQFEPair q hk f).Λ

/-- Analytically normalized completed `L`-function `Λ_std(s, f) := Λ(s + (k - 1)/2, f)`
(centered at `s ↔ 1 - s`, critical line `Re s = 1/2`). -/
noncomputable def completedLStd (q : ℕ) [NeZero q] {k : ℤ} (hk : 0 < k)
    (f : CuspForm (Gamma0 q) k) (s : ℂ) : ℂ :=
  completedL q hk f (s + ((k : ℂ) - 1) / 2)

lemma completedL_eq_mellin (q : ℕ) [NeZero q] {k : ℤ} (hk : 0 < k)
    (f : CuspForm (Gamma0 q) k) :
    completedL q hk f =
      mellin (fun t : ℝ => f (UpperHalfPlane.ofComplex (Complex.I * ((t / Real.sqrt q : ℝ) : ℂ)))) :=
  (isStrongFEPair_levelQ q hk f).Λ_eq

/-- Entirety (analytic continuation to all of `ℂ`) of `completedL`. -/
@[fun_prop]
theorem differentiable_completedL (q : ℕ) [NeZero q] {k : ℤ} (hk : 0 < k)
    (f : CuspForm (Gamma0 q) k) : Differentiable ℂ (completedL q hk f) :=
  (isStrongFEPair_levelQ q hk f).differentiable_Λ

/-- Entirety (analytic continuation to all of `ℂ`) of `completedLStd`. -/
@[fun_prop]
theorem differentiable_completedLStd (q : ℕ) [NeZero q] {k : ℤ} (hk : 0 < k)
    (f : CuspForm (Gamma0 q) k) : Differentiable ℂ (completedLStd q hk f) :=
  (differentiable_completedL q hk f).comp (differentiable_id.add (differentiable_const _))

/-- Exact link between `completedL` and Mathlib's `ModularForm.Λ`:
`completedL q hk f s = (Real.sqrt q : ℂ) ^ s * ModularForm.Λ hk f s`. -/
theorem completedL_eq_rpow_mul_mathlib_Λ (q : ℕ) [NeZero q] {k : ℤ} (hk : 0 < k)
    (f : CuspForm (Gamma0 q) k) (s : ℂ) :
    completedL q hk f s = ((Real.sqrt q : ℝ) : ℂ) ^ s * ModularForm.Λ hk f s := by
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q)))
  rw [completedL_eq_mellin, CuspForm.Λ_eq_mellin]
  have hcomp : (fun t : ℝ => f (UpperHalfPlane.ofComplex (Complex.I * ((t / Real.sqrt q : ℝ) : ℂ)))) =
      fun t : ℝ => f (UpperHalfPlane.ofComplex (Complex.I * (((Real.sqrt q)⁻¹ * t : ℝ) : ℂ))) := by
    ext t; simp [div_eq_inv_mul]
  rw [hcomp]
  have hmul := mellin_comp_mul_left (fun u : ℝ => f (UpperHalfPlane.ofComplex (Complex.I * (u : ℂ))))
    s (inv_pos.mpr hsq)
  rw [hmul]
  simp only [smul_eq_mul]
  congr 1
  rw [Complex.ofReal_inv, Complex.inv_cpow_eq_ite]
  have harg : (Real.sqrt q : ℂ).arg ≠ π := by
    rw [Complex.arg_ofReal_of_nonneg hsq.le]; exact Real.pi_ne_zero.symm
  simp only [harg, ↓reduceIte, Complex.cpow_neg, inv_inv]

/-- Linearity of `completedL` in `f` (scalar multiplication). -/
lemma completedL_smul (q : ℕ) [NeZero q] {k : ℤ} (hk : 0 < k)
    (c : ℂ) (f : CuspForm (Gamma0 q) k) (s : ℂ) :
    completedL q hk (c • f) s = c * completedL q hk f s := by
  rw [completedL_eq_mellin, completedL_eq_mellin]
  unfold mellin
  have hfn : (fun t : ℝ => (t : ℂ) ^ (s - 1) •
      (c • f) (UpperHalfPlane.ofComplex (Complex.I * ((t / Real.sqrt q : ℝ) : ℂ)))) =
      fun t : ℝ => c • ((t : ℂ) ^ (s - 1) •
        f (UpperHalfPlane.ofComplex (Complex.I * ((t / Real.sqrt q : ℝ) : ℂ)))) := by
    ext t; simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
  rw [hfn, integral_smul, smul_eq_mul]

/-- **Completed `L`-Function Functional Equation (`s ↔ k - s`):**
`Λ(k - s, f) = I^k · Λ(s, W_q f)`. -/
theorem completedL_functional_equation (q : ℕ) [NeZero q] {k : ℤ} (hk : 0 < k)
    (f : CuspForm (Gamma0 q) k) (s : ℂ) :
    completedL q hk f ((k : ℂ) - s) = Complex.I ^ k * completedL q hk (frickeOp q k f) s := by
  have hfe := (levelQFEPair q hk f).functional_equation s
  have hsymm : (levelQFEPair q hk f).symm.Λ s = completedL q hk (frickeOp q k f) s := by
    have hstrong : IsStrongFEPair (levelQFEPair q hk f).symm :=
      { hf₀ := rfl, hg₀ := rfl }
    rw [hstrong.Λ_eq, completedL_eq_mellin]
    rfl
  change (levelQFEPair q hk f).Λ (((levelQFEPair q hk f).k : ℂ) - s) = _
  rw [hfe, hsymm]
  rfl

/-- **Analytically Normalized Functional Equation (`s ↔ 1 - s`):**
`Λ_std(s, f) = I^k · Λ_std(1 - s, W_q f)`. -/
theorem completedLStd_functional_equation (q : ℕ) [NeZero q] {k : ℤ} (hk : 0 < k)
    (f : CuspForm (Gamma0 q) k) (s : ℂ) :
    completedLStd q hk f s = Complex.I ^ k * completedLStd q hk (frickeOp q k f) (1 - s) := by
  unfold completedLStd
  have harg : s + ((k : ℂ) - 1) / 2 = (k : ℂ) - ((1 - s) + ((k : ℂ) - 1) / 2) := by ring
  rw [harg]
  exact completedL_functional_equation q hk f ((1 - s) + ((k : ℂ) - 1) / 2)

/-- **Self-Dual / `W_q`-Eigenform Functional Equation:**
If `W_q f = w • f`, then `Λ_std(s, f) = ε_f · Λ_std(1 - s, f)` with `ε_f = I^k · w`. -/
theorem completedLStd_functional_equation_eigen (q : ℕ) [NeZero q] {k : ℤ} (hk : 0 < k)
    {f : CuspForm (Gamma0 q) k} {w : ℂ} (heig : frickeOp q k f = w • f) (s : ℂ) :
    completedLStd q hk f s = (Complex.I ^ k * w) * completedLStd q hk f (1 - s) := by
  rw [completedLStd_functional_equation q hk f s, heig]
  unfold completedLStd
  rw [completedL_smul, mul_assoc]

/-! ## 3. Conjugate Cusp Form `f̄(τ) = conj (f (-conj τ))` and General Dual FE -/

/-- Reflection matrix `R = [[-1, 0], [0, 1]] ∈ GL(2, ℝ)` (`det R = -1`). -/
noncomputable def reflectionGL : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(-1 : ℝ), 0; 0, 1] (by
    rw [Matrix.det_fin_two_of]; norm_num)

lemma reflectionGL_conj_gamma0 (q : ℕ) :
    (Gamma0 q : Subgroup (GL (Fin 2) ℝ)) ≤
      ConjAct.toConjAct reflectionGL⁻¹ • (Gamma0 q : Subgroup (GL (Fin 2) ℝ)) := by
  intro g hg
  rcases hg with ⟨γ, hγ, rfl⟩
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, map_inv, inv_inv, ConjAct.toConjAct_smul]
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h := γ.2; rw [Matrix.det_fin_two] at h; exact h
  let δ : SL(2, ℤ) := ⟨!![γ 0 0, -γ 0 1; -γ 1 0, γ 1 1], by rw [Matrix.det_fin_two_of]; linarith⟩
  have hδ : δ ∈ Gamma0 q := by
    rw [Gamma0_mem]; simp [δ, Gamma0_mem.mp hγ]
  refine ⟨δ, hδ, ?_⟩
  have hinv : reflectionGL⁻¹ = reflectionGL := by
    apply mul_left_cancel (a := reflectionGL); rw [mul_inv_cancel]
    apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [reflectionGL, Matrix.mul_apply]
  rw [hinv]
  have hval : ∀ (τ : SL(2, ℤ)) r s, ((Matrix.SpecialLinearGroup.mapGL ℝ τ).val) r s = (τ.1 r s : ℝ) :=
    fun _ _ _ => rfl
  apply Units.ext; ext i j
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hval]
  fin_cases i <;> fin_cases j <;> simp [reflectionGL, δ]

/-- Conjugate cusp form `f̄(τ) = conj (f (-conj τ))` on `CuspForm (Gamma0 q) k`,
constructed cleanly via Mathlib's `CuspForm.translate f reflectionGL`. -/
noncomputable def conjCuspForm {q : ℕ} {k : ℤ} (f : CuspForm (Gamma0 q) k) :
    CuspForm (Gamma0 q) k :=
  CuspForm.restrict (reflectionGL_conj_gamma0 q) (CuspForm.translate f reflectionGL)

/-- Functional equation in dual form `Λ_std(s, f) = ε_f · Λ_std(1 - s, f̄)` whenever
`W_q f = w • conjCuspForm f` (`ε_f = I^k · w`). -/
theorem completedLStd_functional_equation_conj (q : ℕ) [NeZero q] {k : ℤ} (hk : 0 < k)
    {f : CuspForm (Gamma0 q) k} {w : ℂ} (heig : frickeOp q k f = w • conjCuspForm f) (s : ℂ) :
    completedLStd q hk f s = (Complex.I ^ k * w) * completedLStd q hk (conjCuspForm f) (1 - s) := by
  rw [completedLStd_functional_equation q hk f s, heig]
  unfold completedLStd
  rw [completedL_smul, mul_assoc]

/-! ## 4. Dirichlet Series for `completedLStd` (`Re s > 3/2`) -/

/-- `strictWidthInfty` of `Gamma0 q` equals `1`. -/
lemma strictWidthInfty_gamma0 (q : ℕ) :
    (Gamma0 q : Subgroup (GL (Fin 2) ℝ)).strictWidthInfty = 1 :=
  Subgroup.strictWidthInfty_eq_one_of_T_mem (by rw [Gamma0_mem]; simp [ModularGroup.T])

/-- **Dirichlet Series for `completedLStd` (`Re s > 3/2`):**
`∑'_{n : ℕ} (√q)^(s + (k-1)/2) · (2π)^(-(s + (k-1)/2)) · Γ(s + (k-1)/2) · λ_f(n) / n^s = Λ_std(s, f)`. -/
theorem hasSum_completedLStd (q : ℕ) [NeZero q] {k : ℤ} (hk : 0 < k)
    (f : CuspForm (Gamma0 q) k) {s : ℂ} (hs : (3 / 2 : ℝ) < s.re) :
    HasSum
      (fun n : ℕ =>
        ((Real.sqrt q : ℝ) : ℂ) ^ (s + ((k : ℂ) - 1) / 2) *
          (2 * (π : ℂ)) ^ (-(s + ((k : ℂ) - 1) / 2)) *
          Complex.Gamma (s + ((k : ℂ) - 1) / 2) *
          normHeckeCoeff f n / (n : ℂ) ^ s)
      (completedLStd q hk f s) := by
  set z : ℂ := s + ((k : ℂ) - 1) / 2
  have hz_re : (k : ℝ) / 2 + 1 < z.re := by
    simp only [z, Complex.add_re, Complex.div_ofNat_re, Complex.sub_re, Complex.intCast_re,
      Complex.one_re]
    linarith
  have hM := (CuspForm.hasSum_Λ f hk hz_re).mul_left (((Real.sqrt q : ℝ) : ℂ) ^ z)
  rw [← completedL_eq_rpow_mul_mathlib_Λ q hk f z] at hM
  refine hM.congr_fun fun n => ?_
  rw [strictWidthInfty_gamma0 q, div_one]
  rcases eq_or_ne n 0 with rfl | hn
  · have ha0 : (qExpansion 1 f).coeff 0 = 0 := by
      rw [qExpansion_coeff_zero one_pos
        (ModularFormClass.analyticAt_cuspFunction_zero f one_pos (one_mem_strictPeriods_gamma0 q))
        (SlashInvariantFormClass.periodic_comp_ofComplex f (one_mem_strictPeriods_gamma0 q))]
      exact (CuspFormClass.zero_at_infty f).valueAtInfty_eq_zero
    simp [normHeckeCoeff, ha0]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have h2pi_pow : (2 * (π : ℂ)) ^ (-z) = (π : ℂ) ^ (-z) / (2 : ℂ) ^ z := by
      rw [Complex.cpow_neg, show (2 : ℂ) * (π : ℂ) = ((2 : ℝ) : ℂ) * ((π : ℝ) : ℂ) by simp,
        Complex.mul_cpow_ofReal_nonneg zero_le_two Real.pi_pos.le,
        mul_inv, Complex.cpow_neg, div_eq_mul_inv, mul_comm]
      simp
    have h2n_pow : ((2 * (n : ℝ) : ℝ) : ℂ) ^ z = (2 : ℂ) ^ z * (n : ℂ) ^ z := by
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg zero_le_two hn_pos.le]
      simp
    have hnz : (n : ℂ) ^ z = (n : ℂ) ^ s * (((n : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) := by
      rw [show z = s + (((k : ℝ) - 1) / 2 : ℝ) by simp [z],
        Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn)]
      congr 1
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hn_pos.le]
    unfold normHeckeCoeff
    simp only [hn, ↓reduceIte, RamanujanPeterssonGeneral.coeff]
    rw [h2pi_pow, h2n_pow, hnz]
    have h2ne : (2 : ℂ) ^ z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
    have hns_ne : (n : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hn))
    have hnk_ne : (((n : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hn_pos _).ne'
    field_simp [h2ne, hns_ne, hnk_ne]

/-! ## 5. Uniform Vertical-Strip Boundedness of `completedL` and `completedLStd` -/

/-- **Uniform Vertical-Strip Bound for `completedL`:**
On every vertical strip `σ₁ ≤ Re z ≤ σ₂`, `‖completedL q hk f z‖` is uniformly bounded by a
constant `M ≥ 0` independent of `Im z` (via direct `L¹` Mellin bound). -/
theorem completedL_bounded_on_strip (q : ℕ) [NeZero q] {k : ℤ} (hk : 0 < k)
    (f : CuspForm (Gamma0 q) k) (σ₁ σ₂ : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, σ₁ ≤ z.re → z.re ≤ σ₂ → ‖completedL q hk f z‖ ≤ M := by
  let P := levelQFEPair q hk f
  have hstrong := isStrongFEPair_levelQ q hk f
  have h1 : MellinConvergent P.f (σ₁ : ℂ) := (hstrong.hasMellin (σ₁ : ℂ)).1
  have h2 : MellinConvergent P.f (σ₂ : ℂ) := (hstrong.hasMellin (σ₂ : ℂ)).1
  have hint1 : IntegrableOn (fun t : ℝ => t ^ (σ₁ - 1) * ‖P.f t‖) (Ioi 0) := by
    refine IntegrableOn.congr_fun h1.norm (fun t ht => ?_) measurableSet_Ioi
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht]
    simp
  have hint2 : IntegrableOn (fun t : ℝ => t ^ (σ₂ - 1) * ‖P.f t‖) (Ioi 0) := by
    refine IntegrableOn.congr_fun h2.norm (fun t ht => ?_) measurableSet_Ioi
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht]
    simp
  let dom : ℝ → ℝ := fun t => (t ^ (σ₁ - 1) + t ^ (σ₂ - 1)) * ‖P.f t‖
  have hdom_int : IntegrableOn dom (Ioi 0) := by
    have : dom = (fun t => t ^ (σ₁ - 1) * ‖P.f t‖) + (fun t => t ^ (σ₂ - 1) * ‖P.f t‖) := by
      ext t; simp [dom, add_mul]
    rw [this]; exact hint1.add hint2
  refine ⟨∫ t in Ioi (0 : ℝ), dom t,
    setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (add_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg ht.le _)) (norm_nonneg _), ?_⟩
  · intro z hz₁ hz₂
    rw [completedL_eq_mellin]
    unfold mellin
    calc ‖∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (z - 1) • P.f t‖
        ≤ ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (z - 1) • P.f t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi (0 : ℝ), dom t := by
          refine setIntegral_mono_on (hstrong.hasMellin z).1.norm hdom_int measurableSet_Ioi fun t ht => ?_
          rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht]
          simp only [Complex.sub_re, Complex.one_re, dom]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rcases le_or_gt t 1 with ht1 | ht1
          · exact le_add_of_le_of_nonneg
              (Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith))
              (Real.rpow_nonneg ht.le _)
          · exact le_add_of_nonneg_of_le (Real.rpow_nonneg ht.le _)
              (Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith))

/-- **Uniform Vertical-Strip Bound for `completedLStd`.** -/
theorem completedLStd_bounded_on_strip (q : ℕ) [NeZero q] {k : ℤ} (hk : 0 < k)
    (f : CuspForm (Gamma0 q) k) (σ₁ σ₂ : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, σ₁ ≤ z.re → z.re ≤ σ₂ → ‖completedLStd q hk f z‖ ≤ M := by
  obtain ⟨M, hM, hbound⟩ := completedL_bounded_on_strip q hk f
    (σ₁ + ((k : ℝ) - 1) / 2) (σ₂ + ((k : ℝ) - 1) / 2)
  refine ⟨M, hM, fun z hz₁ hz₂ => ?_⟩
  apply hbound (z + ((k : ℂ) - 1) / 2)
  · simp only [Complex.add_re, Complex.div_ofNat_re, Complex.sub_re, Complex.intCast_re, Complex.one_re]
    linarith
  · simp only [Complex.add_re, Complex.div_ofNat_re, Complex.sub_re, Complex.intCast_re, Complex.one_re]
    linarith

/-- Concrete non-vacuity witness: `Λ_std(s, Δ)` is entire and satisfies `Λ_std(s, Δ) = Λ_std(1 - s, W_1 Δ)`. -/
example (s : ℂ) :
    Differentiable ℂ (completedLStd 1 (by decide : (0 : ℤ) < 12)
        FormalMath.ModularForms.discriminantGamma0) ∧
      completedLStd 1 (by decide : (0 : ℤ) < 12)
          FormalMath.ModularForms.discriminantGamma0 s =
        completedLStd 1 (by decide : (0 : ℤ) < 12)
          (frickeOp 1 12 FormalMath.ModularForms.discriminantGamma0) (1 - s) :=
  ⟨differentiable_completedLStd 1 (by decide) _, by
    simpa [show (Complex.I : ℂ) ^ (12 : ℤ) = 1 by
      rw [show (12 : ℤ) = 4 * 3 by norm_num, zpow_mul]; simp] using
      completedLStd_functional_equation 1 (by decide)
        FormalMath.ModularForms.discriminantGamma0 s⟩

end Foundations.LibGL2
