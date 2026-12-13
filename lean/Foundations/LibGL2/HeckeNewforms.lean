/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-GL2` :
Degeneracy maps `B_d : S_k(Γ₀(M)) →ₗ[ℂ] S_k(Γ₀(q))` (`d * M ∣ q`), Atkin–Lehner oldform/newform
subspaces `oldSubspace q k` and `newSubspace q k = (oldSubspace q k)ᗮ`, orthogonal decomposition
`S_k(Γ₀(q)) = S_k^old ⊕ S_k^new`, level-1 triviality, and Hecke-stability of both subspaces under
`T_n` for `Nat.Coprime n q`.
-/
import Foundations.LibGL2.HeckeAdjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Degeneracy Maps `B_d` and Atkin–Lehner Oldform/Newform Orthogonal Decomposition

* `degeneracyMap d M q k hd hdiv`: linear map `B_d : CuspForm (Gamma0 M) k →ₗ[ℂ] CuspForm (Gamma0 q) k`
  given by `(B_d f) τ = f (d τ)`, with exact `q`-expansion `a_n(B_d f) = 1_{d ∣ n} a_{n/d}(f)`.
* `heckeOpGamma0_degeneracyMap`: intertwining `T_n (B_d f) = B_d (T_n f)` for `Nat.Coprime n q`.
* `oldSubspace q k` and `newSubspace q k := (oldSubspace q k)ᗮ`.
* `atkinLehner_isCompl`, `atkinLehner_decomp`, `atkinLehner_pythagoras`: orthogonal decomposition
  `S_k(Γ₀(q)) = S_k^old(Γ₀(q)) ⊕ S_k^new(Γ₀(q))`.
* `heckeOpGamma0_mapsTo_oldSubspace` and `heckeOpGamma0_mapsTo_newSubspace`: Hecke stability.
-/

set_option autoImplicit false

namespace Foundations.LibGL2

open Complex UpperHalfPlane ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open FormalMath.ModularForms
open scoped MatrixGroups ModularForm Real Pointwise

/-! ## 1. Degeneracy Maps `B_d : S_k(Γ₀(M)) → S_k(Γ₀(q))` -/

/-- Raw function `(B_d f) τ = d^(1 - k) · (f ∣[k] [[d, 0], [0, 1]]) τ = f (d τ)`. -/
noncomputable def degeneracyFun (d : ℕ) (hd : d ≠ 0) (k : ℤ) (f : ℍ → ℂ) : ℍ → ℂ :=
  ((d : ℂ) ^ (1 - k)) • (f ∣[k] ((heckeMatInf d hd).map (Rat.castHom ℝ)))

lemma degeneracyFun_apply (d : ℕ) (hd : d ≠ 0) (k : ℤ) (f : ℍ → ℂ) (τ : ℍ) :
    degeneracyFun d hd k f τ = f (((heckeMatInf d hd).map (Rat.castHom ℝ)) • τ) := by
  simp only [degeneracyFun, Pi.smul_apply, smul_eq_mul, slash_heckeMatInf]
  rw [← mul_assoc, ← zpow_add₀ (Nat.cast_ne_zero.mpr hd)]
  have hexp : (1 - k) + (k - 1) = 0 := by ring
  rw [hexp, zpow_zero, one_mul]

/-- The degeneracy map `B_d : CuspForm (Gamma0 M) k →ₗ[ℂ] CuspForm (Gamma0 q) k`
defined by `(B_d f) τ = f (d * τ)` whenever `d ≠ 0` and `d * M ∣ q`. -/
noncomputable def degeneracyMap (d M q : ℕ) [NeZero M] [NeZero q] (k : ℤ)
    (hd : d ≠ 0) (hdiv : d * M ∣ q) :
    CuspForm (Gamma0 M) k →ₗ[ℂ] CuspForm (Gamma0 q) k where
  toFun f :=
    { toFun := degeneracyFun d hd k f
      slash_action_eq' := fun g hg => by
        rcases hg with ⟨γ, hγ, rfl⟩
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
          have hval : ∀ (σ : SL(2, ℤ)) i j, ((σ : GL (Fin 2) ℝ).val) i j = (σ.1 i j : ℝ) :=
            fun _ _ _ => rfl
          apply Units.ext; ext i j
          simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hval]
          fin_cases i <;> fin_cases j <;>
            simp [heckeMatInf, upperTriGL, δ] <;>
            exact_mod_cast (by linarith [hc'] : _)
        change (degeneracyFun d hd k f) ∣[k] (γ : GL (Fin 2) ℝ) = degeneracyFun d hd k f
        unfold degeneracyFun
        rw [ModularForm.smul_slash]
        have hdet_γ : 0 < (γ : GL (Fin 2) ℝ).val.det := by
          have : ((γ : GL (Fin 2) ℝ).val).det = 1 :=
            (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).2
          linarith
        have hσ : UpperHalfPlane.σ (γ : GL (Fin 2) ℝ) = ContinuousAlgEquiv.refl ℝ ℂ := by
          unfold UpperHalfPlane.σ; exact ite_eq_left_iff.mpr fun h => absurd hdet_γ h
        rw [hσ, ContinuousAlgEquiv.refl_apply]
        congr 1
        calc ((f : ℍ → ℂ) ∣[k] ((heckeMatInf d hd).map (Rat.castHom ℝ))) ∣[k] (γ : GL (Fin 2) ℝ)
            = (f : ℍ → ℂ) ∣[k] (((heckeMatInf d hd).map (Rat.castHom ℝ)) * (γ : GL (Fin 2) ℝ)) :=
                (SlashAction.slash_mul k _ _ _).symm
          _ = (f : ℍ → ℂ) ∣[k] ((δ : GL (Fin 2) ℝ) * ((heckeMatInf d hd).map (Rat.castHom ℝ))) := by
                rw [hGL]
          _ = ((f : ℍ → ℂ) ∣[k] (δ : GL (Fin 2) ℝ)) ∣[k] ((heckeMatInf d hd).map (Rat.castHom ℝ)) :=
                SlashAction.slash_mul k _ _ _
          _ = (f : ℍ → ℂ) ∣[k] ((heckeMatInf d hd).map (Rat.castHom ℝ)) := by
                have hinv : (f : ℍ → ℂ) ∣[k] (δ : GL (Fin 2) ℝ) = f :=
                  f.slash_action_eq' (δ : GL (Fin 2) ℝ) ⟨δ, hδ, rfl⟩
                rw [hinv]
      holo' := (f.holo'.slash k _).const_smul ((d : ℂ) ^ (1 - k))
      zero_at_cusps' := fun {c} hc γ hγ => by
        have : (ConjAct.toConjAct ((heckeMatInf d hd).map (Rat.castHom ℝ))⁻¹ •
            (Gamma0 M : Subgroup (GL (Fin 2) ℝ))).IsArithmetic := by
          simpa [map_inv] using
            Subgroup.IsArithmetic.conj (Gamma0 M : Subgroup (GL (Fin 2) ℝ)) (heckeMatInf d hd)⁻¹
        have hc' : IsCusp c (ConjAct.toConjAct ((heckeMatInf d hd).map (Rat.castHom ℝ))⁻¹ •
            (Gamma0 M : Subgroup (GL (Fin 2) ℝ))) := by
          rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc ⊢
          exact hc
        have htr : Filter.Tendsto (fun x : ℍ =>
            (((f : ℍ → ℂ) ∣[k] ((heckeMatInf d hd).map (Rat.castHom ℝ))) ∣[k] γ) x)
            UpperHalfPlane.atImInfty (nhds 0) :=
          (CuspForm.translate f ((heckeMatInf d hd).map (Rat.castHom ℝ))).zero_at_cusps' hc' γ hγ
        unfold degeneracyFun
        rw [ModularForm.smul_slash]
        change Filter.Tendsto (fun x : ℍ => UpperHalfPlane.σ γ ((d : ℂ) ^ (1 - k)) •
          (((f : ℍ → ℂ) ∣[k] ((heckeMatInf d hd).map (Rat.castHom ℝ))) ∣[k] γ) x)
          UpperHalfPlane.atImInfty (nhds 0)
        simpa using htr.const_smul (UpperHalfPlane.σ γ ((d : ℂ) ^ (1 - k))) }
  map_add' f g := by
    ext τ
    change degeneracyFun d hd k ((f : ℍ → ℂ) + (g : ℍ → ℂ)) τ =
      degeneracyFun d hd k f τ + degeneracyFun d hd k g τ
    simp [degeneracyFun_apply]
  map_smul' c f := by
    ext τ
    change degeneracyFun d hd k (c • (f : ℍ → ℂ)) τ = c * degeneracyFun d hd k f τ
    simp [degeneracyFun_apply]

lemma degeneracyMap_apply {d M q : ℕ} [NeZero M] [NeZero q] {k : ℤ}
    (hd : d ≠ 0) (hdiv : d * M ∣ q) (f : CuspForm (Gamma0 M) k) (τ : ℍ) :
    degeneracyMap d M q k hd hdiv f τ = f (((heckeMatInf d hd).map (Rat.castHom ℝ)) • τ) :=
  degeneracyFun_apply d hd k f τ

/-- Exact `q`-expansion of `B_d f`: `a_n(B_d f) = a_{n/d}(f)` if `d ∣ n` else `0`. -/
theorem coeff_degeneracyMap {d M q : ℕ} [NeZero M] [NeZero q] {k : ℤ}
    (hd : d ≠ 0) (hdiv : d * M ∣ q) (f : CuspForm (Gamma0 M) k) (n : ℕ) :
    RamanujanPeterssonGeneral.coeff (degeneracyMap d M q k hd hdiv f) n =
      if d ∣ n then RamanujanPeterssonGeneral.coeff f (n / d) else 0 := by
  let a : ℕ → ℂ := RamanujanPeterssonGeneral.coeff f
  let c : ℕ → ℂ := fun m => if d ∣ m then a (m / d) else 0
  suffices hsum : ∀ τ : ℍ,
      HasSum (fun m => c m • Function.Periodic.qParam 1 τ ^ m) (degeneracyMap d M q k hd hdiv f τ) by
    exact (ModularFormClass.qExpansion_coeff_unique one_pos (one_mem_strictPeriods_gamma0 q) hsum n).symm
  intro τ
  rw [degeneracyMap_apply]
  have hq := ModularForm.hasSum_qExpansion f one_pos (one_mem_strictPeriods_gamma0 M)
    (((heckeMatInf d hd).map (Rat.castHom ℝ)) • τ)
  have hcoe : ((((heckeMatInf d hd).map (Rat.castHom ℝ)) • τ : ℍ) : ℂ) = (d : ℂ) * (τ : ℂ) := by
    simpa [heckeMatInf] using upperTriGL_smul_coe hd one_ne_zero 0 τ
  have hinj : Function.Injective (fun m : ℕ => d * m) := mul_right_injective₀ hd
  have hsupp : ∀ m ∉ Set.range (fun t : ℕ => d * t),
      c m • Function.Periodic.qParam 1 τ ^ m = 0 := by
    intro m hm
    have hndvd : ¬ d ∣ m := fun ⟨t, ht⟩ => hm ⟨t, ht.symm⟩
    simp [c, hndvd]
  refine (hinj.hasSum_iff hsupp).mp (hq.congr_fun fun m => ?_)
  simp only [Function.comp_apply, c, dvd_mul_right, ↓reduceIte,
    Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd), smul_eq_mul, Function.Periodic.qParam,
    Complex.ofReal_one, div_one, hcoe, ← Complex.exp_nat_mul, Nat.cast_mul, a,
    RamanujanPeterssonGeneral.coeff]
  congr 2; ring

/-- `B_1` is the canonical restriction from `Gamma0 M` to `Gamma0 q` when `M ∣ q`. -/
lemma degeneracyMap_one_apply {M q : ℕ} [NeZero M] [NeZero q] {k : ℤ} (hdiv : 1 * M ∣ q)
    (f : CuspForm (Gamma0 M) k) (τ : ℍ) :
    degeneracyMap 1 M q k one_ne_zero hdiv f τ = f τ := by
  rw [degeneracyMap_apply]
  congr 1
  apply UpperHalfPlane.ext
  simpa [heckeMatInf] using upperTriGL_smul_coe one_ne_zero one_ne_zero 0 τ

/-- Prime Hecke operators `T_p` (`p ∤ q`) intertwine with degeneracy maps `B_d`. -/
theorem heckePrimeOpGamma0_degeneracyMap {d M q : ℕ} [NeZero M] [NeZero q] {k : ℤ}
    (hd : d ≠ 0) (hdiv : d * M ∣ q) {p : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ q)
    (f : CuspForm (Gamma0 M) k) :
    heckePrimeOpGamma0 q k p hp (degeneracyMap d M q k hd hdiv f) =
      degeneracyMap d M q k hd hdiv (heckePrimeOpGamma0 M k p hp f) := by
  have hpM : ¬ p ∣ M := fun h => hpq (dvd_trans (dvd_mul_of_dvd_right h d) hdiv)
  have hpd : ¬ p ∣ d := fun h => hpq (dvd_trans (dvd_mul_of_dvd_left h M) hdiv)
  have hcop_pd : Nat.Coprime p d := hp.coprime_iff_not_dvd.mpr hpd
  refine cuspForm_gamma0_ext_coeff fun n => ?_
  rw [coeff_heckePrimeOpGamma0_of_not_dvd hp hpq, coeff_degeneracyMap, coeff_degeneracyMap,
    coeff_degeneracyMap]
  by_cases hdn : d ∣ n
  · have hdpn : d ∣ p * n := dvd_mul_of_dvd_right hdn p
    have hpn_div : (p * n) / d = p * (n / d) := Nat.mul_div_assoc p hdn
    simp only [hdpn, hdn, ↓reduceIte, hpn_div, coeff_heckePrimeOpGamma0_of_not_dvd hp hpM]
    by_cases hpn : p ∣ n
    · have hpn_d : p ∣ n / d := by
        obtain ⟨m, hm⟩ := hcop_pd.mul_dvd_of_dvd_of_dvd hpn hdn
        exact ⟨m, by rw [hm, mul_right_comm, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hd)]⟩
      have hd_np : d ∣ n / p := by
        obtain ⟨m, hm⟩ := hcop_pd.mul_dvd_of_dvd_of_dvd hpn hdn
        exact ⟨m, by rw [hm, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]⟩
      have hdiv_comm : (n / p) / d = (n / d) / p := by
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
      simp only [hpn, hpn_d, ↓reduceIte, hd_np, hdiv_comm]
    · have hpn_d : ¬ p ∣ n / d := fun h => hpn (dvd_trans h (Nat.div_dvd_of_dvd hdn))
      simp only [hpn, hpn_d, ↓reduceIte]
  · have hdpn : ¬ d ∣ p * n := fun h => hdn (hcop_pd.symm.dvd_of_dvd_mul_left h)
    simp only [hdpn, hdn, ↓reduceIte, zero_add]
    by_cases hpn : p ∣ n
    · have hd_np : ¬ d ∣ n / p := fun h => hdn (dvd_trans h (Nat.div_dvd_of_dvd hpn))
      simp only [hpn, ↓reduceIte, hd_np, mul_zero]
    · simp only [hpn, ↓reduceIte]

/-- Full Hecke intertwining `T_n (B_d f) = B_d (T_n f)` for all `Nat.Coprime n q`. -/
theorem heckeOpGamma0_degeneracyMap {d M q : ℕ} [NeZero M] [NeZero q] {k : ℤ}
    (hd : d ≠ 0) (hdiv : d * M ∣ q) {n : ℕ} (hcop : Nat.Coprime n q)
    (f : CuspForm (Gamma0 M) k) :
    heckeOpGamma0 q k n (degeneracyMap d M q k hd hdiv f) =
      degeneracyMap d M q k hd hdiv (heckeOpGamma0 M k n f) := by
  induction n using Nat.recOnPosPrimePosCoprime generalizing f with
  | zero => simp [heckeOpGamma0]
  | one => simp [heckeOpGamma0]
  | prime_pow p r hp hr =>
    have hpq : ¬ p ∣ q := hp.coprime_iff_not_dvd.mp (hcop.coprime_dvd_left (dvd_pow_self p hr.ne'))
    have hpM : ¬ p ∣ M := fun h => hpq (dvd_trans (dvd_mul_of_dvd_right h d) hdiv)
    have hunit_q : IsUnit (p : ZMod q) := (ZMod.isUnit_iff_coprime p q).mpr (hp.coprime_iff_not_dvd.mpr hpq)
    have hunit_M : IsUnit (p : ZMod M) := (ZMod.isUnit_iff_coprime p M).mpr (hp.coprime_iff_not_dvd.mpr hpM)
    clear hr hcop
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      match r with
      | 0 => simp [heckeOpGamma0]
      | 1 =>
        simpa [pow_one, heckeOpGamma0_prime hp] using
          heckePrimeOpGamma0_degeneracyMap hd hdiv hp hpq f
      | s + 2 =>
        rw [heckeOpGamma0_prime_pow_succ hp s, heckeOpGamma0_prime_pow_succ hp s]
        simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
          MulChar.one_apply hunit_q, MulChar.one_apply hunit_M, one_mul, map_sub, map_smul,
          heckeOpGamma0_prime hp]
        rw [ih (s + 1) (by omega), heckePrimeOpGamma0_degeneracyMap hd hdiv hp hpq, ih s (by omega)]
  | coprime a b _ _ hcab iha ihb =>
    rw [heckeOpGamma0_mul_coprime hcab, heckeOpGamma0_mul_coprime hcab,
      mul_apply_eq_comp, mul_apply_eq_comp,
      ihb (hcop.coprime_dvd_left (dvd_mul_left b a)),
      iha (hcop.coprime_dvd_left (dvd_mul_right a b))]

/-! ## 2. Atkin–Lehner Oldform & Newform Orthogonal Decomposition -/

/-- The oldform subspace `S_k^old(Γ₀(q)) ≤ CuspForm (Gamma0 q) k`, spanned by all images
`B_d(S_k(Γ₀(M)))` for proper divisors `M < q` with `d * M ∣ q` (`d ≠ 0`). -/
noncomputable def oldSubspace (q : ℕ) [NeZero q] (k : ℤ) :
    Submodule ℂ (CuspForm (Gamma0 q) k) :=
  ⨆ (M : ℕ) (_ : M < q) (_ : NeZero M) (d : ℕ) (hd : d ≠ 0) (hdiv : d * M ∣ q),
    LinearMap.range (degeneracyMap d M q k hd hdiv)

/-- The newform subspace `S_k^new(Γ₀(q)) := (S_k^old(Γ₀(q)))ᗮ` with respect to the
Petersson inner product on `CuspForm (Gamma0 q) k`. -/
noncomputable def newSubspace (q : ℕ) [NeZero q] (k : ℤ) :
    Submodule ℂ (CuspForm (Gamma0 q) k) :=
  (oldSubspace q k)ᗮ

/-- Any image `B_d f` from a strictly smaller level `M < q` (`d * M ∣ q`) lies in `oldSubspace q k`. -/
lemma degeneracyMap_mem_oldSubspace {d M q : ℕ} [NeZero M] [NeZero q] {k : ℤ}
    (hMq : M < q) (hd : d ≠ 0) (hdiv : d * M ∣ q) (f : CuspForm (Gamma0 M) k) :
    degeneracyMap d M q k hd hdiv f ∈ oldSubspace q k := by
  refine Submodule.mem_iSup_of_mem M (Submodule.mem_iSup_of_mem hMq
    (Submodule.mem_iSup_of_mem ‹NeZero M› (Submodule.mem_iSup_of_mem d
      (Submodule.mem_iSup_of_mem hd (Submodule.mem_iSup_of_mem hdiv ⟨f, rfl⟩)))))

/-- **Atkin–Lehner Orthogonal Complementarity:**
`S_k(Γ₀(q)) = S_k^old(Γ₀(q)) ⊕⊥ S_k^new(Γ₀(q))` for every `q ≥ 1` and `k : ℤ`. -/
theorem atkinLehner_isCompl (q : ℕ) [NeZero q] (k : ℤ) :
    IsCompl (oldSubspace q k) (newSubspace q k) := by
  have : CompleteSpace (oldSubspace q k) := FiniteDimensional.completeSpace ℂ _
  exact (oldSubspace q k).isCompl_orthogonal

theorem atkinLehner_sup_eq_top (q : ℕ) [NeZero q] (k : ℤ) :
    oldSubspace q k ⊔ newSubspace q k = ⊤ :=
  (atkinLehner_isCompl q k).sup_eq_top

theorem atkinLehner_inf_eq_bot (q : ℕ) [NeZero q] (k : ℤ) :
    oldSubspace q k ⊓ newSubspace q k = ⊥ :=
  (atkinLehner_isCompl q k).inf_eq_bot

/-- Every `f ∈ S_k(Γ₀(q))` admits a unique orthogonal decomposition `f = f_old + f_new`
with `f_old ∈ oldSubspace q k`, `f_new ∈ newSubspace q k`, and `⟨f_old, f_new⟩_norm = 0`. -/
theorem atkinLehner_decomp (q : ℕ) [NeZero q] (k : ℤ) (f : CuspForm (Gamma0 q) k) :
    ∃! p : oldSubspace q k × newSubspace q k,
      (p.1 : CuspForm (Gamma0 q) k) + (p.2 : CuspForm (Gamma0 q) k) = f ∧
        peterssonInnerNorm (Gamma0 q) k p.1.1 p.2.1 = 0 := by
  have hsup : f ∈ oldSubspace q k ⊔ newSubspace q k := by
    rw [atkinLehner_sup_eq_top]; trivial
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hsup
  refine ⟨(⟨u, hu⟩, ⟨v, hv⟩), ⟨huv, ?_⟩, ?_⟩
  · exact (Submodule.mem_orthogonal (oldSubspace q k) v).mp hv u hu
  · rintro ⟨⟨u', hu'⟩, ⟨v', hv'⟩⟩ ⟨hsum', _⟩
    have hdiff : u' - u = v - v' := by
      have : u' + v' = u + v := hsum'.trans huv.symm
      rw [sub_eq_sub_iff_add_eq_add]
      exact this.trans (add_comm u v)
    have hmem : u' - u ∈ oldSubspace q k ⊓ newSubspace q k :=
      ⟨Submodule.sub_mem _ hu' hu, hdiff ▸ Submodule.sub_mem _ hv hv'⟩
    rw [atkinLehner_inf_eq_bot, Submodule.mem_bot] at hmem
    have hu_eq : u' = u := sub_eq_zero.mp hmem
    have hv_eq : v' = v := (sub_eq_zero.mp (hdiff.symm.trans hmem)).symm
    exact Prod.ext (Subtype.ext hu_eq) (Subtype.ext hv_eq)

/-- Pythagorean theorem for the Atkin–Lehner decomposition:
`‖f_old + f_new‖² = ‖f_old‖² + ‖f_new‖²`. -/
theorem atkinLehner_pythagoras {q : ℕ} [NeZero q] {k : ℤ}
    {f_old f_new : CuspForm (Gamma0 q) k}
    (hold : f_old ∈ oldSubspace q k) (hnew : f_new ∈ newSubspace q k) :
    ‖f_old + f_new‖ ^ 2 = ‖f_old‖ ^ 2 + ‖f_new‖ ^ 2 := by
  have horth : @inner ℂ _ _ f_old f_new = 0 :=
    (Submodule.mem_orthogonal (oldSubspace q k) f_new).mp hnew f_old hold
  have h := @norm_add_sq ℂ _ _ _ _ f_old f_new
  rw [horth] at h
  simp at h
  linarith

/-- At level `q = 1`, there are no oldforms: `S_k^old(Γ₀(1)) = ⊥` and `S_k^new(Γ₀(1)) = ⊤`. -/
theorem oldSubspace_one_eq_bot (k : ℤ) : oldSubspace 1 k = ⊥ := by
  unfold oldSubspace
  rw [iSup_eq_bot]; intro M
  rw [iSup_eq_bot]; intro hM1
  rw [iSup_eq_bot]; intro hM0
  exfalso
  exact hM0.out (Nat.lt_one_iff.mp hM1)

theorem newSubspace_one_eq_top (k : ℤ) : newSubspace 1 k = ⊤ := by
  rw [newSubspace, oldSubspace_one_eq_bot, Submodule.bot_orthogonal_eq_top]

/-- `oldSubspace q k` is stable under `T_n` for all `Nat.Coprime n q`. -/
theorem heckeOpGamma0_mapsTo_oldSubspace {q : ℕ} [NeZero q] {k : ℤ} {n : ℕ}
    (hcop : Nat.Coprime n q) {f : CuspForm (Gamma0 q) k} (hf : f ∈ oldSubspace q k) :
    heckeOpGamma0 q k n f ∈ oldSubspace q k := by
  have hle : Submodule.map (heckeOpGamma0 q k n) (oldSubspace q k) ≤ oldSubspace q k := by
    unfold oldSubspace
    simp only [Submodule.map_iSup, iSup_le_iff]
    intro M hMq hM0 d hd hdiv
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    rw [heckeOpGamma0_degeneracyMap hd hdiv hcop g]
    exact degeneracyMap_mem_oldSubspace hMq hd hdiv (heckeOpGamma0 M k n g)
  exact hle ⟨f, hf, rfl⟩

/-- `newSubspace q k` is stable under `T_n` for all `Nat.Coprime n q` (by Petersson self-adjointness). -/
theorem heckeOpGamma0_mapsTo_newSubspace {q : ℕ} [NeZero q] {k : ℤ} {n : ℕ}
    (hcop : Nat.Coprime n q) {f : CuspForm (Gamma0 q) k} (hf : f ∈ newSubspace q k) :
    heckeOpGamma0 q k n f ∈ newSubspace q k := by
  rw [newSubspace, Submodule.mem_orthogonal]
  intro u hu
  change peterssonInnerNorm (Gamma0 q) k u (heckeOpGamma0 q k n f) = 0
  rw [← peterssonInnerNorm_heckeOpGamma0_coprime hcop u f]
  exact (Submodule.mem_orthogonal (oldSubspace q k) f).mp hf
    (heckeOpGamma0 q k n u) (heckeOpGamma0_mapsTo_oldSubspace hcop hu)

/-- Concrete non-vacuity witness: `Δ ∈ S₁₂^new(Γ₀(1))`, while `B₁ Δ ∈ S₁₂^old(Γ₀(2))`. -/
example :
    FormalMath.ModularForms.discriminantGamma0 ∈ newSubspace 1 12 ∧
      degeneracyMap 1 1 2 12 one_ne_zero (by decide : 1 * 1 ∣ 2)
        FormalMath.ModularForms.discriminantGamma0 ∈ oldSubspace 2 12 :=
  ⟨by rw [newSubspace_one_eq_top]; trivial,
    degeneracyMap_mem_oldSubspace (by decide : 1 < 2) one_ne_zero (by decide) _⟩

end Foundations.LibGL2
