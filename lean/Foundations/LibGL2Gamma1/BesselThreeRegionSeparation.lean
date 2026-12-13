/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-GL2 Gamma1` :
Complete 3-Region Bessel `J_{k-1}(4π √p / q')` Separation for ALL weights `k ≥ 2`:
1. Common Cauchy–Schwarz + Log-Free Dyadic Farey ALS bilinear bound (`dyadic_als_bilinear_bound`).
2. **Region I (`Q' ≤ √P`, ALL `k ≥ 2`):** Pure-Mathlib uniform `O_k(1)` Mellin/Fourier `L¹`
   separation (`BesselMellinL1.besselJ_uniform_mellin_l1_separation`) + ALS → `O_k(√P · L₂^{1/2} · ‖α‖₂)`.
3. **Region II (`Q' ≥ √P`, ALL `k ≥ 2`):** Exact `J_{k-1}` power series (`LibGL2.BesselJ.besselJ_nat_hasSum`)
   + term-by-term ALS → `O_k(√P · (√P / Q')^{k-2} · L₂^{1/2} · ‖α‖₂)` (uniformly summable over ALL
   `Q' ≥ √P` for `k ≥ 3` via geometric series, with ZERO Weil bound needed!).
4. **Region III (`q' > P`, ALL `k ≥ 2`):** Coprime CRT congruence-Kloosterman reduction
   `‖K_1(p; c, m)‖ = ‖S(1, p · m̄_c²; c)‖ ≤ τ(c) √c` (via `LibGL2.KloostermanWeil.weil_kloosterman_bound`)
   + small-argument Bessel bound (`LibGL2.BesselJ.norm_besselJ_ofReal_le_pow`) + convergent `r`-tail
   `∑_{r > R₁} r^{-(k - 1/2)} ≤ 4 R₁^{-(k - 3/2)}` for ALL `k ≥ 2` (including `k = 2`).
-/
import Foundations.LibGL2Gamma1.AdditiveLargeSieve
import Foundations.LibGL2Gamma1.BesselMellinL1
import Foundations.LibGL2Gamma1.ReducedFractionPetersson
import Foundations.LibGL2.KloostermanWeil

set_option autoImplicit false

namespace Foundations.LibGL2Gamma1

open Complex Real Finset
open Foundations.LibGL2
open scoped Real BigOperators Classical

/-! ## 1. Common Bilinear Cauchy–Schwarz + Dyadic Farey ALS Engine -/

/-- Dyadic-shell reduced-fraction bilinear sum with general `(q', y)` weight `c` and kernel `F(q', p)`:
`∑_{q' ∈ [Q', 2Q')} ∑_{y ∈ (ZMod q')ˣ} c(q', y) ∑_{p ∈ S} a_p F(q', p) e(p y / q')`. -/
noncomputable def dyadicBilinearSum (Q' : ℕ) (S : Finset ℕ)
    (c : (q' : ℕ) → [NeZero q'] → (ZMod q')ˣ → ℂ) (a : ℕ → ℂ) (F : ℕ → ℕ → ℂ) : ℂ :=
  ∑ q' ∈ Finset.Ico Q' (2 * Q'),
    if hq' : q' = 0 then (0 : ℂ) else
      letI : NeZero q' := ⟨hq'⟩
      ∑ y : (ZMod q')ˣ, c q' y *
        ∑ p ∈ S, a p * F q' p * addCharMod q' ((p : ZMod q') * (y : ZMod q'))

/-- Total `ℓ²` mass of `c` on the dyadic shell `q' ∈ [Q', 2Q')`. -/
noncomputable def dyadicCoeffMass (Q' : ℕ)
    (c : (q' : ℕ) → [NeZero q'] → (ZMod q')ˣ → ℂ) : ℝ :=
  ∑ q' ∈ Finset.Ico Q' (2 * Q'),
    if hq' : q' = 0 then (0 : ℝ) else
      letI : NeZero q' := ⟨hq'⟩
      ∑ y : (ZMod q')ˣ, ‖c q' y‖ ^ 2

lemma dyadicCoeffMass_nonneg (Q' : ℕ) (c : (q' : ℕ) → [NeZero q'] → (ZMod q')ˣ → ℂ) :
    0 ≤ dyadicCoeffMass Q' c := by
  refine Finset.sum_nonneg fun _ _ => ?_
  split_ifs
  · exact le_rfl
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **Bilinear Cauchy–Schwarz + Log-Free Dyadic Farey ALS Bound (`F ≡ 1`):**
For EVERY `Q' ≥ 1`, `S ⊆ Ico M (M + L)`, and any `c`, `a`:
`‖∑_{q' ∈ [Q', 2Q')} ∑_y^* c(q', y) ∑_{p ∈ S} a_p e(p y / q')‖`
`≤ √(L + 116 Q'²) · √(dyadicCoeffMass Q' c) · √(∑_{p ∈ S} ‖a_p‖²)`. -/
theorem dyadic_als_bilinear_bound {Q' : ℕ} (hQ' : 1 ≤ Q')
    {M L : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Ico M (M + L))
    (c : (q' : ℕ) → [NeZero q'] → (ZMod q')ˣ → ℂ) (a : ℕ → ℂ) :
    ‖dyadicBilinearSum Q' S c a (fun _ _ => 1)‖ ≤
      Real.sqrt ((L : ℝ) + 116 * (Q' : ℝ) ^ 2) *
        Real.sqrt (dyadicCoeffMass Q' c) *
        Real.sqrt (∑ p ∈ S, ‖a p‖ ^ 2) := by
  -- Step 1: Per-modulus Cauchy–Schwarz in `y`, then Cauchy–Schwarz in `q'`.
  let Mq : ℕ → ℝ := fun q' =>
    if hq' : q' = 0 then 0 else letI : NeZero q' := ⟨hq'⟩; ∑ y : (ZMod q')ˣ, ‖c q' y‖ ^ 2
  have hMq_nn : ∀ q', 0 ≤ Mq q' := fun q' => by
    dsimp only [Mq]; split_ifs
    · exact le_rfl
    · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpt : ∀ q' ∈ Finset.Ico Q' (2 * Q'),
      ‖if hq' : q' = 0 then (0 : ℂ) else
          letI : NeZero q' := ⟨hq'⟩
          ∑ y : (ZMod q')ˣ, c q' y *
            ∑ p ∈ S, a p * 1 * addCharMod q' ((p : ZMod q') * (y : ZMod q'))‖ ≤
        Real.sqrt (Mq q') * Real.sqrt (unitExpEnergy q' S a) := by
    intro q' hq'
    have hq'0 : q' ≠ 0 := by have := (Finset.mem_Ico.mp hq').1; omega
    let _ : NeZero q' := ⟨hq'0⟩
    rw [dite_eq_right hq'0]
    have hMq_eq : Mq q' = ∑ y : (ZMod q')ˣ, ‖c q' y‖ ^ 2 := by dsimp only [Mq]; rw [dite_eq_right hq'0]
    have hE_eq : unitExpEnergy q' S a =
        ∑ y : (ZMod q')ˣ, ‖∑ p ∈ S, a p * addCharMod q' ((p : ZMod q') * (y : ZMod q'))‖ ^ 2 := by
      unfold unitExpEnergy; rw [dite_eq_right hq'0]
    have htri : ‖∑ y : (ZMod q')ˣ, c q' y *
          ∑ p ∈ S, a p * 1 * addCharMod q' ((p : ZMod q') * (y : ZMod q'))‖ ≤
        ∑ y : (ZMod q')ˣ, ‖c q' y‖ * ‖∑ p ∈ S, a p * addCharMod q' ((p : ZMod q') * (y : ZMod q'))‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => by rw [norm_mul]; simp only [mul_one, le_refl])
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod q')ˣ)
      (fun y => ‖c q' y‖) (fun y => ‖∑ p ∈ S, a p * addCharMod q' ((p : ZMod q') * (y : ZMod q'))‖)
    rw [← hMq_eq, ← hE_eq] at hcs
    exact le_of_sq_le_sq (by
      rw [mul_pow, Real.sq_sqrt (hMq_nn q'), Real.sq_sqrt (unitExpEnergy_nonneg q' S a)]
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs) (by positivity)
  have hsum_cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico Q' (2 * Q'))
    (fun q' => Real.sqrt (Mq q')) (fun q' => Real.sqrt (unitExpEnergy q' S a))
  have hsq1 : ∑ q' ∈ Finset.Ico Q' (2 * Q'), Real.sqrt (Mq q') ^ 2 = dyadicCoeffMass Q' c :=
    Finset.sum_congr rfl fun q' _ => Real.sq_sqrt (hMq_nn q')
  have hsq2 : ∑ q' ∈ Finset.Ico Q' (2 * Q'), Real.sqrt (unitExpEnergy q' S a) ^ 2 =
      ∑ q' ∈ Finset.Ico Q' (2 * Q'), unitExpEnergy q' S a :=
    Finset.sum_congr rfl fun q' _ => Real.sq_sqrt (unitExpEnergy_nonneg q' S a)
  rw [hsq1, hsq2] at hsum_cs
  have hals := dyadic_farey_additive_large_sieve hQ' hS a
  have hnorm_le : ‖dyadicBilinearSum Q' S c a (fun _ _ => 1)‖ ≤
      ∑ q' ∈ Finset.Ico Q' (2 * Q'), Real.sqrt (Mq q') * Real.sqrt (unitExpEnergy q' S a) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum hpt)
  have hsq_all : ‖dyadicBilinearSum Q' S c a (fun _ _ => 1)‖ ^ 2 ≤
      (Real.sqrt ((L : ℝ) + 116 * (Q' : ℝ) ^ 2) * Real.sqrt (dyadicCoeffMass Q' c) *
        Real.sqrt (∑ p ∈ S, ‖a p‖ ^ 2)) ^ 2 := by
    have hRHS_sq : (Real.sqrt ((L : ℝ) + 116 * (Q' : ℝ) ^ 2) * Real.sqrt (dyadicCoeffMass Q' c) *
        Real.sqrt (∑ p ∈ S, ‖a p‖ ^ 2)) ^ 2 =
        dyadicCoeffMass Q' c * (((L : ℝ) + 116 * (Q' : ℝ) ^ 2) * ∑ p ∈ S, ‖a p‖ ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (dyadicCoeffMass_nonneg Q' c),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      ring
    rw [hRHS_sq]
    calc ‖dyadicBilinearSum Q' S c a (fun _ _ => 1)‖ ^ 2
        ≤ (∑ q' ∈ Finset.Ico Q' (2 * Q'), Real.sqrt (Mq q') * Real.sqrt (unitExpEnergy q' S a)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ ≤ dyadicCoeffMass Q' c * ∑ q' ∈ Finset.Ico Q' (2 * Q'), unitExpEnergy q' S a := hsum_cs
      _ ≤ dyadicCoeffMass Q' c * (((L : ℝ) + 116 * (Q' : ℝ) ^ 2) * ∑ p ∈ S, ‖a p‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hals (dyadicCoeffMass_nonneg Q' c)
  exact le_of_sq_le_sq hsq_all (by positivity)

/-! ## 2. Region I (`Q' ≤ √P`, ALL `k ≥ 2`): Uniform `O_k(1)` Mellin/Fourier `L¹` + ALS -/

/-- **Region I Bessel-ALS Separation Bound (`Q' ≤ √(m P)`, ALL `k ≥ 2`, `m ≥ 1`, ZERO external-hypothesis):** -/
theorem bessel_region1_als_bound {k m P Q' : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) (hP : 1 ≤ P) (hQ' : 1 ≤ Q')
    (hreg1 : Q' ^ 2 ≤ m * P) {S : Finset ℕ} (hS : S ⊆ Finset.Ico P (2 * P))
    (c : (q' : ℕ) → [NeZero q'] → (ZMod q')ˣ → ℂ) (α : ℕ → ℂ) :
    ‖dyadicBilinearSum Q' S c α (fun q' p =>
        Complex.besselJ ((k - 1 : ℕ) : ℂ) ((4 * π * Real.sqrt ((m * p : ℕ) : ℝ) / (q' : ℝ) : ℝ) : ℂ))‖ ≤
      besselMellinL1Const k * Real.sqrt (117 * ((m * P : ℕ) : ℝ)) *
        Real.sqrt (dyadicCoeffMass Q' c) * Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2) := by
  have _ : Fact (0 < 2 * π) := two_pi_pos_fact
  let X : ℝ := Real.sqrt ((m * P : ℕ) : ℝ) / (Q' : ℝ)
  have hQ'_pos : (0 : ℝ) < (Q' : ℝ) := by exact_mod_cast (by omega : 0 < Q')
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hX1 : 1 ≤ X := by
    rw [one_le_div hQ'_pos, Real.le_sqrt hQ'_pos.le (by positivity)]
    exact_mod_cast hreg1
  obtain ⟨hsum_fc, hL1_le, hsep⟩ := besselJ_uniform_mellin_l1_separation hk hX1
  let fc : ℤ → ℂ := fun n => fourierCoeff (besselLogCircle k X) n
  let cShift : ℤ → (q' : ℕ) → [NeZero q'] → (ZMod q')ˣ → ℂ := fun n q' _ y =>
    c q' y * Complex.exp (-(Complex.I * (n : ℂ) * (Real.log (q' : ℝ) : ℂ)))
  let αShift : ℤ → ℕ → ℂ := fun n p =>
    α p * Complex.exp (Complex.I * (n : ℂ) * (Real.log (Real.sqrt ((m * p : ℕ) : ℝ)) : ℂ))
  let term : ℤ → ℂ := fun n =>
    (fc n * Complex.exp (-(Complex.I * (n : ℂ) * (Real.log X : ℂ)))) *
      dyadicBilinearSum Q' S (cShift n) (αShift n) (fun _ _ => 1)
  have hHasSum : HasSum term (dyadicBilinearSum Q' S c α (fun q' p =>
      Complex.besselJ ((k - 1 : ℕ) : ℂ) ((4 * π * Real.sqrt ((m * p : ℕ) : ℝ) / (q' : ℝ) : ℝ) : ℂ))) := by
    have hterm_eq : ∀ n : ℤ, term n =
        ∑ q' ∈ Finset.Ico Q' (2 * Q'),
          if hq' : q' = 0 then (0 : ℂ) else
            letI : NeZero q' := ⟨hq'⟩
            ∑ y : (ZMod q')ˣ, ∑ p ∈ S,
              c q' y * (α p *
                ((fc n * Complex.exp (-(Complex.I * (n : ℂ) * (Real.log X : ℂ)))) *
                  Complex.exp (Complex.I * (n : ℂ) * (Real.log (Real.sqrt ((m * p : ℕ) : ℝ)) : ℂ)) *
                  Complex.exp (-(Complex.I * (n : ℂ) * (Real.log (q' : ℝ) : ℂ)))) *
                addCharMod q' ((p : ZMod q') * (y : ZMod q'))) := fun n => by
      simp only [term, dyadicBilinearSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q' _ => ?_
      split_ifs with hq'
      · simp
      · let _ : NeZero q' := ⟨hq'⟩
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [cShift, αShift, mul_one]; ring
    refine HasSum.congr_fun ?_ hterm_eq
    unfold dyadicBilinearSum
    refine hasSum_sum fun q' hq' => ?_
    have hq'0 : q' ≠ 0 := by have := (Finset.mem_Ico.mp hq').1; omega
    have ⟨hq'_lo, hq'_hi⟩ := Finset.mem_Ico.mp hq'
    simp only [hq'0, ↓reduceDIte]
    let _ : NeZero q' := ⟨hq'0⟩
    refine hasSum_sum fun y _ => ?_
    rw [Finset.mul_sum]
    refine hasSum_sum fun p hp => ?_
    have ⟨hp_lo, hp_hi⟩ := Finset.mem_Ico.mp (hS hp)
    have hlog : |Real.log (Real.sqrt ((m * p : ℕ) : ℝ) / (X * (q' : ℝ)))| ≤ 1 := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      have hq'_p : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast (by omega : 0 < q')
      have hratio : Real.sqrt ((m * p : ℕ) : ℝ) / (X * (q' : ℝ)) =
          (Real.sqrt (p : ℝ) / Real.sqrt (P : ℝ)) * ((Q' : ℝ) / (q' : ℝ)) := by
        simp only [X, Nat.cast_mul, Real.sqrt_mul hm_pos.le]
        have hsm : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
        field_simp [hsm, hQ'_pos.ne', hq'_p.ne', (Real.sqrt_pos.mpr hP_pos).ne']
      have hlo : Real.exp (-1) ≤ Real.sqrt ((m * p : ℕ) : ℝ) / (X * (q' : ℝ)) := by
        rw [hratio]
        have h1 : (1 : ℝ) ≤ Real.sqrt (p : ℝ) / Real.sqrt (P : ℝ) :=
          (one_le_div (Real.sqrt_pos.mpr hP_pos)).mpr (Real.sqrt_le_sqrt (by exact_mod_cast hp_lo))
        have h2 : (1 / 2 : ℝ) ≤ (Q' : ℝ) / (q' : ℝ) := by
          rw [div_le_div_iff₀ (by norm_num) hq'_p]
          have : (q' : ℝ) ≤ 2 * (Q' : ℝ) := by exact_mod_cast hq'_hi.le
          linarith
        have he1 : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 1 / 2)]
          norm_num; linarith [Real.add_one_le_exp (1 : ℝ)]
        nlinarith
      have hhi : Real.sqrt ((m * p : ℕ) : ℝ) / (X * (q' : ℝ)) ≤ Real.exp 1 := by
        rw [hratio]
        have h1 : Real.sqrt (p : ℝ) / Real.sqrt (P : ℝ) ≤ 2 := by
          rw [div_le_iff₀ (Real.sqrt_pos.mpr hP_pos)]
          have hsq := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : p ≤ 4 * P) : (p : ℝ) ≤ 4 * (P : ℝ))
          rwa [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num] at hsq
        have h2 : (Q' : ℝ) / (q' : ℝ) ≤ 1 := (div_le_one hq'_p).mpr (by exact_mod_cast hq'_lo)
        have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        nlinarith [show 0 ≤ Real.sqrt (p : ℝ) / Real.sqrt (P : ℝ) by positivity]
      rw [abs_le]
      have hmp_pos : (0 : ℝ) < ((m * p : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 0 < m * p)
      have hsqmp : 0 < Real.sqrt ((m * p : ℕ) : ℝ) := Real.sqrt_pos.mpr hmp_pos
      exact ⟨by rw [← Real.log_exp (-1)]; exact Real.log_le_log (Real.exp_pos _) hlo,
        by rw [← Real.log_exp 1]; exact Real.log_le_log (by positivity) hhi⟩
    exact HasSum.congr_fun ((((hsep (m * p) q' (by nlinarith) (by omega) hlog).mul_left (α p)).mul_right
      (addCharMod q' ((p : ZMod q') * (y : ZMod q')))).mul_left (c q' y)) fun n => by simp only [fc]
  have hunit_exp : ∀ (r : ℝ), ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := fun r => by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hunit_neg : ∀ (r : ℝ), ‖Complex.exp (-(Complex.I * (r : ℂ)))‖ = 1 := fun r => by
    rw [show -(Complex.I * (r : ℂ)) = ((-r : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hmass_eq : ∀ n : ℤ, dyadicCoeffMass Q' (cShift n) = dyadicCoeffMass Q' c := fun n => by
    unfold dyadicCoeffMass; refine Finset.sum_congr rfl fun q' _ => ?_; split_ifs with hq'
    · rfl
    · let _ : NeZero q' := ⟨hq'⟩
      refine Finset.sum_congr rfl fun y _ => ?_; simp only [cShift, norm_mul]
      rw [show -(Complex.I * (n : ℂ) * (Real.log (q' : ℝ) : ℂ)) =
        -(Complex.I * (((n : ℝ) * Real.log (q' : ℝ) : ℝ) : ℂ)) by push_cast; ring, hunit_neg, mul_one]
  have hα_eq : ∀ n : ℤ, ∑ p ∈ S, ‖αShift n p‖ ^ 2 = ∑ p ∈ S, ‖α p‖ ^ 2 := fun n =>
    Finset.sum_congr rfl fun p _ => by
      simp only [αShift, norm_mul]
      rw [show Complex.I * (n : ℂ) * (Real.log (Real.sqrt ((m * p : ℕ) : ℝ)) : ℂ) =
        Complex.I * (((n : ℝ) * Real.log (Real.sqrt ((m * p : ℕ) : ℝ)) : ℝ) : ℂ) by push_cast; ring, hunit_exp, mul_one]
  have hterm_le : ∀ n : ℤ, ‖term n‖ ≤
      ‖fc n‖ * (Real.sqrt (117 * ((m * P : ℕ) : ℝ)) * Real.sqrt (dyadicCoeffMass Q' c) *
        Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2)) := fun n => by
    have hexp1 : ‖Complex.exp (-(Complex.I * (n : ℂ) * (Real.log X : ℂ)))‖ = 1 := by
      rw [show -(Complex.I * (n : ℂ) * (Real.log X : ℂ)) =
        -(Complex.I * (((n : ℝ) * Real.log X : ℝ) : ℂ)) by push_cast; ring]; exact hunit_neg _
    have hals := dyadic_als_bilinear_bound hQ' (by simpa [two_mul] using hS) (cShift n) (αShift n)
    rw [hmass_eq n, hα_eq n] at hals
    have h117 : Real.sqrt ((P : ℝ) + 116 * (Q' : ℝ) ^ 2) ≤ Real.sqrt (117 * ((m * P : ℕ) : ℝ)) := by
      have hqp : (Q' : ℝ) ^ 2 ≤ ((m * P : ℕ) : ℝ) := by exact_mod_cast hreg1
      have hpm : (P : ℝ) ≤ ((m * P : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left P hm
      exact Real.sqrt_le_sqrt (by linarith)
    simp only [term, norm_mul, hexp1, mul_one]
    exact mul_le_mul_of_nonneg_left (hals.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h117 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))) (norm_nonneg _)
  have hsum_rhs : Summable fun n : ℤ => ‖fc n‖ * (Real.sqrt (117 * ((m * P : ℕ) : ℝ)) *
      Real.sqrt (dyadicCoeffMass Q' c) * Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2)) := hsum_fc.mul_right _
  have hsum_norm : Summable fun n : ℤ => ‖term n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hsum_rhs
  rw [← hHasSum.tsum_eq]
  calc ‖∑' n : ℤ, term n‖ ≤ ∑' n : ℤ, ‖term n‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ (∑' n : ℤ, ‖fc n‖) * (Real.sqrt (117 * ((m * P : ℕ) : ℝ)) * Real.sqrt (dyadicCoeffMass Q' c) *
          Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2)) := by
        rw [← tsum_mul_right]; exact hsum_norm.tsum_le_tsum hterm_le hsum_rhs
    _ ≤ besselMellinL1Const k * (Real.sqrt (117 * ((m * P : ℕ) : ℝ)) * Real.sqrt (dyadicCoeffMass Q' c) *
          Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2)) := mul_le_mul_of_nonneg_right hL1_le (by positivity)
    _ = _ := by ring

/-! ## 3. Region II (`Q' ≥ √P`, ALL `k ≥ 2`) & Full Geometric Tail (`k ≥ 3`) -/

/-- Explicit Region-II power-series separation constant:
`C_II(k) := √117 · ((2π √2)^{k-1} / (k - 1)!) · exp(8 π²)`. -/
noncomputable def besselRegion2Const (k : ℕ) : ℝ :=
  Real.sqrt 117 * ((2 * π * Real.sqrt 2) ^ (k - 1) / ((k - 1).factorial : ℝ)) * Real.exp (8 * π ^ 2)

lemma besselRegion2Const_pos (k : ℕ) : 0 < besselRegion2Const k := by
  unfold besselRegion2Const
  have hfac : (0 : ℝ) < ((k - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

/-- **Region II Exact Power-Series + ALS Bound (`Q' ≥ √(m P)`, ALL `k ≥ 2`, `m ≥ 1`, ZERO external-hypothesis):** -/
theorem bessel_region2_series_als_bound {k m P Q' : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) (hP : 1 ≤ P) (hQ' : 1 ≤ Q')
    (hreg2 : m * P ≤ Q' ^ 2) {S : Finset ℕ} (hS : S ⊆ Finset.Ico P (2 * P))
    (c : (q' : ℕ) → [NeZero q'] → (ZMod q')ˣ → ℂ) (α : ℕ → ℂ) :
    ‖dyadicBilinearSum Q' S c α (fun q' p =>
        Complex.besselJ ((k - 1 : ℕ) : ℂ) ((4 * π * Real.sqrt ((m * p : ℕ) : ℝ) / (q' : ℝ) : ℝ) : ℂ))‖ ≤
      besselRegion2Const k * Real.sqrt ((m * P : ℕ) : ℝ) * (Real.sqrt ((m * P : ℕ) : ℝ) / (Q' : ℝ)) ^ (k - 2) *
        Real.sqrt (dyadicCoeffMass Q' c) * Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2) := by
  let coeffJ : ℕ → ℂ := fun j =>
    (-1 : ℂ) ^ j / ((j.factorial : ℂ) * ((j + (k - 1)).factorial : ℂ)) * (2 * π : ℂ) ^ (2 * j + (k - 1))
  let cJ : ℕ → (q' : ℕ) → [NeZero q'] → (ZMod q')ˣ → ℂ := fun j q' _ y =>
    c q' y * (((q' : ℝ) ^ (2 * j + (k - 1)))⁻¹ : ℝ)
  let αJ : ℕ → ℕ → ℂ := fun j p =>
    α p * ((Real.sqrt ((m * p : ℕ) : ℝ) ^ (2 * j + (k - 1)) : ℝ) : ℂ)
  let term : ℕ → ℂ := fun j => coeffJ j * dyadicBilinearSum Q' S (cJ j) (αJ j) (fun _ _ => 1)
  have hHasSum : HasSum term (dyadicBilinearSum Q' S c α (fun q' p =>
      Complex.besselJ ((k - 1 : ℕ) : ℂ) ((4 * π * Real.sqrt ((m * p : ℕ) : ℝ) / (q' : ℝ) : ℝ) : ℂ))) := by
    have hterm_eq : ∀ j : ℕ, term j =
        ∑ q' ∈ Finset.Ico Q' (2 * Q'),
          if hq' : q' = 0 then (0 : ℂ) else
            letI : NeZero q' := ⟨hq'⟩
            ∑ y : (ZMod q')ˣ, ∑ p ∈ S,
              c q' y * (α p *
                ((-1 : ℂ) ^ j / ((j.factorial : ℂ) * ((j + (k - 1)).factorial : ℂ)) *
                  (((4 * π * Real.sqrt ((m * p : ℕ) : ℝ) / (q' : ℝ) : ℝ) : ℂ) / 2) ^ (2 * j + (k - 1))) *
                addCharMod q' ((p : ZMod q') * (y : ZMod q'))) := fun j => by
      simp only [term, dyadicBilinearSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q' _ => ?_
      split_ifs with hq'
      · simp
      · let _ : NeZero q' := ⟨hq'⟩
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        have harg : (((4 * π * Real.sqrt ((m * p : ℕ) : ℝ) / (q' : ℝ) : ℝ) : ℂ) / 2) =
            (2 * π : ℂ) * (Real.sqrt ((m * p : ℕ) : ℝ) : ℂ) * (((q' : ℝ) : ℂ))⁻¹ := by
          push_cast; rw [div_eq_mul_inv]; ring
        simp only [coeffJ, cJ, αJ, mul_one, harg, mul_pow, inv_pow, Complex.ofReal_inv, Complex.ofReal_pow]
        ring
    refine HasSum.congr_fun ?_ hterm_eq
    unfold dyadicBilinearSum
    refine hasSum_sum fun q' hq' => ?_
    have hq'0 : q' ≠ 0 := by have := (Finset.mem_Ico.mp hq').1; omega
    simp only [hq'0, ↓reduceDIte]
    let _ : NeZero q' := ⟨hq'0⟩
    refine hasSum_sum fun y _ => ?_
    rw [Finset.mul_sum]
    refine hasSum_sum fun p _ => ?_
    have hJ := besselJ_nat_hasSum (k - 1) ((4 * π * Real.sqrt ((m * p : ℕ) : ℝ) / (q' : ℝ) : ℝ) : ℂ)
    exact ((hJ.mul_left (α p)).mul_right (addCharMod q' ((p : ZMod q') * (y : ZMod q')))).mul_left (c q' y)
  have hQ'_pos : (0 : ℝ) < (Q' : ℝ) := by exact_mod_cast (by omega : 0 < Q')
  have hmP_pos : (0 : ℝ) < ((m * P : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 0 < m * P)
  have hratio_le1 : Real.sqrt ((m * P : ℕ) : ℝ) / (Q' : ℝ) ≤ 1 := by
    rw [div_le_one hQ'_pos, Real.sqrt_le_iff]; exact ⟨hQ'_pos.le, by exact_mod_cast hreg2⟩
  have hS_ico : S ⊆ Finset.Ico P (P + P) := by simpa [two_mul] using hS
  have hterm_le : ∀ j : ℕ, ‖term j‖ ≤
      ((8 * π ^ 2) ^ j / (j.factorial : ℝ)) *
        (Real.sqrt 117 * ((2 * π * Real.sqrt 2) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
          Real.sqrt ((m * P : ℕ) : ℝ) * (Real.sqrt ((m * P : ℕ) : ℝ) / (Q' : ℝ)) ^ (k - 2) *
          Real.sqrt (dyadicCoeffMass Q' c) * Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2)) := fun j => by
    have hals := dyadic_als_bilinear_bound hQ' hS_ico (cJ j) (αJ j)
    have hmass_le : dyadicCoeffMass Q' (cJ j) ≤ ((Q' : ℝ) ^ (2 * j + (k - 1)))⁻¹ ^ 2 * dyadicCoeffMass Q' c := by
      unfold dyadicCoeffMass; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q' hq' => ?_
      have hq'0 : q' ≠ 0 := by have := (Finset.mem_Ico.mp hq').1; omega
      have hq'_ge : (Q' : ℝ) ≤ (q' : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hq').1
      rw [dite_eq_right hq'0, dite_eq_right hq'0, Finset.mul_sum]
      let _ : NeZero q' := ⟨hq'0⟩
      refine Finset.sum_le_sum fun y _ => ?_
      simp only [cJ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ((q' : ℝ) ^ _)⁻¹), mul_pow]
      have hinv : ((q' : ℝ) ^ (2 * j + (k - 1)))⁻¹ ≤ ((Q' : ℝ) ^ (2 * j + (k - 1)))⁻¹ :=
        inv_anti₀ (pow_pos hQ'_pos _) (pow_le_pow_left₀ hQ'_pos.le hq'_ge _)
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hinv 2) (sq_nonneg _)
    have hα_le : ∑ p ∈ S, ‖αJ j p‖ ^ 2 ≤ (Real.sqrt (2 * ((m * P : ℕ) : ℝ)) ^ (2 * j + (k - 1))) ^ 2 * ∑ p ∈ S, ‖α p‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have hp_le : ((m * p : ℕ) : ℝ) ≤ 2 * ((m * P : ℕ) : ℝ) := by
        have h1 := (Finset.mem_Ico.mp (hS hp)).2.le
        exact_mod_cast (show m * p ≤ 2 * (m * P) by nlinarith)
      simp only [αJ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ Real.sqrt ((m * p : ℕ) : ℝ) ^ _), mul_pow]
      have hsq : Real.sqrt ((m * p : ℕ) : ℝ) ^ (2 * j + (k - 1)) ≤ Real.sqrt (2 * ((m * P : ℕ) : ℝ)) ^ (2 * j + (k - 1)) :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hp_le) _
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hsq 2) (sq_nonneg _)
    have hsqrt_len : Real.sqrt ((P : ℝ) + 116 * (Q' : ℝ) ^ 2) ≤ Real.sqrt 117 * (Q' : ℝ) := by
      have hpq : (P : ℝ) ≤ (Q' : ℝ) ^ 2 := by exact_mod_cast (Nat.le_mul_of_pos_left P hm).trans hreg2
      calc Real.sqrt ((P : ℝ) + 116 * (Q' : ℝ) ^ 2) ≤ Real.sqrt (117 * (Q' : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = Real.sqrt 117 * (Q' : ℝ) := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hQ'_pos.le]
    have hsqrt_m : Real.sqrt (dyadicCoeffMass Q' (cJ j)) ≤
        ((Q' : ℝ) ^ (2 * j + (k - 1)))⁻¹ * Real.sqrt (dyadicCoeffMass Q' c) :=
      (Real.sqrt_le_sqrt hmass_le).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)])
    have hsqrt_a : Real.sqrt (∑ p ∈ S, ‖αJ j p‖ ^ 2) ≤
        Real.sqrt (2 * ((m * P : ℕ) : ℝ)) ^ (2 * j + (k - 1)) * Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2) :=
      (Real.sqrt_le_sqrt hα_le).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)])
    have hfac_le : ((k - 1).factorial : ℝ) ≤ ((j + (k - 1)).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_add_left (k - 1) j)
    have hcoeff_norm : ‖coeffJ j‖ ≤
        (2 * π) ^ (2 * j + (k - 1)) / ((j.factorial : ℝ) * ((k - 1).factorial : ℝ)) := by
      simp only [coeffJ, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast,
        show ‖(2 * (π : ℂ))‖ = 2 * π by rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]]
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hfac_le (Nat.cast_nonneg _))
    have hpow_alg : (Q' : ℝ) * ((Q' : ℝ) ^ (2 * j + (k - 1)))⁻¹ *
        ((2 * π) ^ (2 * j + (k - 1)) * Real.sqrt (2 * ((m * P : ℕ) : ℝ)) ^ (2 * j + (k - 1))) =
        (8 * π ^ 2) ^ j * (2 * π * Real.sqrt 2) ^ (k - 1) *
          Real.sqrt ((m * P : ℕ) : ℝ) * (Real.sqrt ((m * P : ℕ) : ℝ) / (Q' : ℝ)) ^ (k - 2) *
          (Real.sqrt ((m * P : ℕ) : ℝ) / (Q' : ℝ)) ^ (2 * j) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_pow, pow_add, pow_add, pow_add, pow_add,
        mul_inv, show k - 1 = (k - 2) + 1 by omega, pow_succ, pow_succ, pow_succ, pow_succ,
        mul_inv, div_pow, div_pow, show (8 * π ^ 2 : ℝ) = (2 * π * Real.sqrt 2) ^ 2 by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring,
        ← pow_mul, mul_comm 2 j, mul_pow, mul_pow]
      field_simp [hQ'_pos.ne']; ring
    have hrpow_le : (Real.sqrt ((m * P : ℕ) : ℝ) / (Q' : ℝ)) ^ (2 * j) ≤ 1 :=
      pow_le_one₀ (by positivity) hratio_le1
    simp only [term, norm_mul]
    calc ‖coeffJ j‖ * ‖dyadicBilinearSum Q' S (cJ j) (αJ j) (fun _ _ => 1)‖
        ≤ ((2 * π) ^ (2 * j + (k - 1)) / ((j.factorial : ℝ) * ((k - 1).factorial : ℝ))) *
            (Real.sqrt 117 * (Q' : ℝ) * (((Q' : ℝ) ^ (2 * j + (k - 1)))⁻¹ * Real.sqrt (dyadicCoeffMass Q' c)) *
              (Real.sqrt (2 * ((m * P : ℕ) : ℝ)) ^ (2 * j + (k - 1)) * Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2))) :=
          mul_le_mul hcoeff_norm (hals.trans (mul_le_mul (mul_le_mul hsqrt_len hsqrt_m (Real.sqrt_nonneg _) (by positivity))
            hsqrt_a (Real.sqrt_nonneg _) (by positivity))) (norm_nonneg _) (by positivity)
      _ = ((Q' : ℝ) * ((Q' : ℝ) ^ (2 * j + (k - 1)))⁻¹ *
            ((2 * π) ^ (2 * j + (k - 1)) * Real.sqrt (2 * ((m * P : ℕ) : ℝ)) ^ (2 * j + (k - 1)))) *
            (Real.sqrt 117 / ((j.factorial : ℝ) * ((k - 1).factorial : ℝ)) *
              Real.sqrt (dyadicCoeffMass Q' c) * Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2)) := by ring
      _ = ((8 * π ^ 2) ^ j / (j.factorial : ℝ)) *
            (Real.sqrt 117 * ((2 * π * Real.sqrt 2) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
              Real.sqrt ((m * P : ℕ) : ℝ) * (Real.sqrt ((m * P : ℕ) : ℝ) / (Q' : ℝ)) ^ (k - 2) *
              Real.sqrt (dyadicCoeffMass Q' c) * Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2)) *
            (Real.sqrt ((m * P : ℕ) : ℝ) / (Q' : ℝ)) ^ (2 * j) := by rw [hpow_alg]; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hrpow_le
  have hsum_exp : Summable fun j : ℕ => (8 * π ^ 2) ^ j / (j.factorial : ℝ) :=
    Real.summable_pow_div_factorial (8 * π ^ 2)
  have hsum_norm : Summable fun j : ℕ => ‖term j‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le (hsum_exp.mul_right _)
  rw [← hHasSum.tsum_eq]
  calc ‖∑' j : ℕ, term j‖ ≤ ∑' j : ℕ, ‖term j‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ (∑' j : ℕ, (8 * π ^ 2) ^ j / (j.factorial : ℝ)) *
          (Real.sqrt 117 * ((2 * π * Real.sqrt 2) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
            Real.sqrt ((m * P : ℕ) : ℝ) * (Real.sqrt ((m * P : ℕ) : ℝ) / (Q' : ℝ)) ^ (k - 2) *
            Real.sqrt (dyadicCoeffMass Q' c) * Real.sqrt (∑ p ∈ S, ‖α p‖ ^ 2)) := by
        rw [← tsum_mul_right]; exact hsum_norm.tsum_le_tsum hterm_le (hsum_exp.mul_right _)
    _ = _ := by unfold besselRegion2Const; rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]; ring

/-- **Geometric Tail Summation for ALL `k ≥ 3` (Closes Region II + Region III to `∞` with ZERO Weil!):** -/
theorem bessel_tail_geometric_sum_le_two {k P Q'₀ : ℕ} (hk : 3 ≤ k) (hQ'₀ : 1 ≤ Q'₀)
    (hreg2 : P ≤ Q'₀ ^ 2) (M : ℕ) :
    ∑ m ∈ Finset.range M, (Real.sqrt (P : ℝ) / ((2 ^ m * Q'₀ : ℕ) : ℝ)) ^ (k - 2) ≤ 2 := by
  have hQ'_pos : (0 : ℝ) < (Q'₀ : ℝ) := by exact_mod_cast (by omega : 0 < Q'₀)
  have hbase : Real.sqrt (P : ℝ) / (Q'₀ : ℝ) ≤ 1 := by
    rw [div_le_one hQ'_pos, Real.sqrt_le_iff]; exact ⟨hQ'_pos.le, by exact_mod_cast hreg2⟩
  have hpt : ∀ m ∈ Finset.range M,
      (Real.sqrt (P : ℝ) / ((2 ^ m * Q'₀ : ℕ) : ℝ)) ^ (k - 2) ≤ (1 / 2 : ℝ) ^ m := fun m _ => by
    have hsplit : Real.sqrt (P : ℝ) / ((2 ^ m * Q'₀ : ℕ) : ℝ) =
        (1 / 2 : ℝ) ^ m * (Real.sqrt (P : ℝ) / (Q'₀ : ℝ)) := by
      push_cast; rw [one_div, inv_pow]; ring
    rw [hsplit, mul_pow]
    have h1 : (Real.sqrt (P : ℝ) / (Q'₀ : ℝ)) ^ (k - 2) ≤ 1 := pow_le_one₀ (by positivity) hbase
    have h2 : ((1 / 2 : ℝ) ^ m) ^ (k - 2) ≤ (1 / 2 : ℝ) ^ m := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_mul_of_pos_right m (by omega))
    calc ((1 / 2 : ℝ) ^ m) ^ (k - 2) * (Real.sqrt (P : ℝ) / (Q'₀ : ℝ)) ^ (k - 2)
        ≤ ((1 / 2 : ℝ) ^ m) ^ (k - 2) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (1 / 2 : ℝ) ^ m := by rw [mul_one]; exact h2
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1),
    show ((1 / 2 : ℝ) ^ M - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ M by ring]
  linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ M by positivity]

/-! ## 4. Region III (`q' > P`, ALL `k ≥ 2`): Coprime CRT Kloosterman + Weil + Small-Arg Bessel -/

/-- Congruence-restricted Kloosterman sum `K_1(p; c, m) = ∑_{u ∈ (ZMod (c*m))ˣ, u ≡ 1 (m)} e((u⁻¹ + p u)/(c m))`. -/
noncomputable def congruenceKloosterman (p c m : ℕ) : ℂ :=
  if h : c * m = 0 then 0 else
    letI : NeZero (c * m) := ⟨h⟩
    ∑ u ∈ (Finset.univ : Finset (ZMod (c * m))ˣ).filter (fun u => ((u.val.val : ℕ) : ZMod m) = 1),
      addCharMod (c * m) ((1 : ZMod (c * m)) * ((u⁻¹ : (ZMod (c * m))ˣ) : ZMod (c * m)) +
        (p : ZMod (c * m)) * (u : ZMod (c * m)))

/-- **Region-III Coprime CRT Kloosterman-Weil + Small-Argument Bessel Bound (ALL `k ≥ 2`):**
For `Nat.Coprime c m`, `1 ≤ c`, `1 ≤ m`, `1 ≤ p`, and `hW : WeilKloostermanPrimeInput`:
`‖K_1(p; c, m) / (c m) · J_{k-1}(4π √p / (c m))‖ ≤ (τ(c) / (√c · m)) · (2π √p / (c m))^{k - 1} / (k - 1)!`. -/
theorem bessel_region3_coprime_weil_bound (hW : WeilKloostermanPrimeInput)
    {k p c m : ℕ} (hc : 1 ≤ c) (hm : 1 ≤ m) (hcop : Nat.Coprime c m) :
    ‖(congruenceKloosterman p c m / ((c * m : ℕ) : ℂ)) *
        Complex.besselJ ((k - 1 : ℕ) : ℂ) ((4 * π * Real.sqrt (p : ℝ) / ((c * m : ℕ) : ℝ) : ℝ) : ℂ)‖ ≤
      (((Nat.divisors c).card : ℝ) / (Real.sqrt (c : ℝ) * (m : ℝ))) *
        ((2 * π * Real.sqrt (p : ℝ) / ((c * m : ℕ) : ℝ)) ^ (k - 1) / ((k - 1).factorial : ℝ)) := by
  have hc0 : c ≠ 0 := by omega
  have hm0 : m ≠ 0 := by omega
  have hcm0 : c * m ≠ 0 := mul_ne_zero hc0 hm0
  let _ : NeZero c := ⟨hc0⟩
  let _ : NeZero m := ⟨hm0⟩
  let _ : NeZero (c * m) := ⟨hcm0⟩
  -- Coprime CRT bijection between `{u ∈ (ZMod (c*m))ˣ : u ≡ 1 (m)}` and `(ZMod c)ˣ`.
  have hmu : IsUnit (m : ZMod c) := (ZMod.isUnit_iff_coprime m c).mpr hcop.symm
  have hcu : IsUnit (c : ZMod m) := (ZMod.isUnit_iff_coprime c m).mpr hcop
  let v : ℤ := (hmu.unit⁻¹.val.val : ℤ)
  let w : ℤ := (hcu.unit⁻¹.val.val : ℤ)
  have hv : ((m : ℤ) * v : ZMod c) = 1 := by simp only [v, Int.cast_natCast, ZMod.natCast_zmod_val]; exact hmu.mul_val_inv
  have hw : ((c : ℤ) * w : ZMod m) = 1 := by simp only [w, Int.cast_natCast, ZMod.natCast_zmod_val]; exact hcu.mul_val_inv
  let e := ZMod.chineseRemainder hcop
  have hcrt_norm : ‖congruenceKloosterman p c m‖ = ‖kloostermanSum v (p * v) c‖ := by
    unfold congruenceKloosterman; rw [dite_eq_right hcm0, kloostermanSum_eq_sum]
    have hcast_m : ∀ a : ZMod (c * m), ((a.val : ℕ) : ZMod m) = (e a).2 := fun a => by
      have h1 : e ((a.val : ℕ) : ZMod (c * m)) = ((a.val : ZMod c), (a.val : ZMod m)) := by
        rw [map_natCast]; rfl
      rw [ZMod.natCast_zmod_val] at h1; exact (congrArg Prod.snd h1).symm
    let liftU : (ZMod c)ˣ → (ZMod (c * m))ˣ := fun u =>
      ⟨e.symm ((u : ZMod c), (1 : ZMod m)), e.symm (((u⁻¹ : (ZMod c)ˣ) : ZMod c), (1 : ZMod m)),
        by rw [← map_mul, Prod.mk_mul_mk, Units.mul_inv, mul_one]; exact map_one e.symm,
        by rw [← map_mul, Prod.mk_mul_mk, Units.inv_mul, mul_one]; exact map_one e.symm⟩
    have hphase : ∀ u : (ZMod c)ˣ,
        addCharMod (c * m) ((1 : ZMod (c * m)) * (((liftU u)⁻¹ : (ZMod (c * m))ˣ) : ZMod (c * m)) +
          (p : ZMod (c * m)) * ((liftU u) : ZMod (c * m))) =
        addCharMod m ((w : ZMod m) * (1 + (p : ZMod m))) *
          addCharMod c ((v : ZMod c) * ((u⁻¹ : (ZMod c)ˣ) : ZMod c) + ((p * v : ℤ) : ZMod c) * (u : ZMod c)) := by
      intro u
      let x : ZMod (c * m) := (1 : ZMod (c * m)) * (((liftU u)⁻¹ : (ZMod (c * m))ˣ) : ZMod (c * m)) +
        (p : ZMod (c * m)) * ((liftU u) : ZMod (c * m))
      let xc : ℤ := (((v : ZMod c) * ((u⁻¹ : (ZMod c)ˣ) : ZMod c) + ((p * v : ℤ) : ZMod c) * (u : ZMod c)).val : ℤ)
      let xm : ℤ := (((w : ZMod m) * (1 + (p : ZMod m))).val : ℤ)
      have hlu : e ((liftU u : (ZMod (c * m))ˣ) : ZMod (c * m)) = ((u : ZMod c), (1 : ZMod m)) :=
        e.apply_symm_apply _
      have hlui : e (((liftU u)⁻¹ : (ZMod (c * m))ˣ) : ZMod (c * m)) = (((u⁻¹ : (ZMod c)ˣ) : ZMod c), (1 : ZMod m)) :=
        e.apply_symm_apply _
      have hx_eq : x = ((m : ℤ) * xc + (c : ℤ) * xm : ℤ) := by
        apply e.injective
        have hLHS : e x = (((u⁻¹ : (ZMod c)ˣ) : ZMod c) + (p : ZMod c) * (u : ZMod c), (1 : ZMod m) + (p : ZMod m)) := by
          simp only [x, map_add, map_mul, map_one, map_natCast, hlu, hlui]; ext <;> simp
        have hRHS : e (((m : ℤ) * xc + (c : ℤ) * xm : ℤ) : ZMod (c * m)) =
            ((m : ZMod c) * (xc : ZMod c), (c : ZMod m) * (xm : ZMod m)) := by
          rw [map_intCast]; ext <;> simp
        rw [hLHS, hRHS]; ext
        · change ((u⁻¹ : (ZMod c)ˣ) : ZMod c) + (p : ZMod c) * (u : ZMod c) = (m : ZMod c) * (xc : ZMod c)
          have hxc : (xc : ZMod c) = (v : ZMod c) * ((u⁻¹ : (ZMod c)ˣ) : ZMod c) + ((p * v : ℤ) : ZMod c) * (u : ZMod c) := by
            simp only [xc, Int.cast_natCast, ZMod.natCast_zmod_val]
          have hv' : (m : ZMod c) * (v : ZMod c) = 1 := by simpa using hv
          rw [hxc, Int.cast_mul, Int.cast_natCast]
          calc ((u⁻¹ : (ZMod c)ˣ) : ZMod c) + (p : ZMod c) * (u : ZMod c)
              = ((m : ZMod c) * (v : ZMod c)) * (((u⁻¹ : (ZMod c)ˣ) : ZMod c) + (p : ZMod c) * (u : ZMod c)) := by
                rw [hv', one_mul]
            _ = (m : ZMod c) * ((v : ZMod c) * ((u⁻¹ : (ZMod c)ˣ) : ZMod c) + (p : ZMod c) * (v : ZMod c) * (u : ZMod c)) := by ring
            _ = _ := by simp only [v, Int.cast_natCast]
        · change (1 : ZMod m) + (p : ZMod m) = (c : ZMod m) * (xm : ZMod m)
          have hxm : (xm : ZMod m) = (w : ZMod m) * (1 + (p : ZMod m)) := by
            simp only [xm, Int.cast_natCast, ZMod.natCast_zmod_val]
          have hw' : (c : ZMod m) * (w : ZMod m) = 1 := by simpa using hw
          rw [hxm]; calc (1 : ZMod m) + (p : ZMod m) = ((c : ZMod m) * (w : ZMod m)) * (1 + (p : ZMod m)) := by rw [hw', one_mul]
            _ = (c : ZMod m) * ((w : ZMod m) * (1 + (p : ZMod m))) := by ring
      change addCharMod (c * m) x = _
      rw [hx_eq, Int.cast_add, addCharMod_add]
      have h1 : addCharMod (c * m) (((m : ℤ) * xc : ℤ) : ZMod (c * m)) = addCharMod c (xc : ZMod c) := by
        rw [show c * m = m * c by ring]; exact addCharMod_mul_left_cancel hm0 hc0 xc
      have h2 : addCharMod (c * m) (((c : ℤ) * xm : ℤ) : ZMod (c * m)) = addCharMod m (xm : ZMod m) :=
        addCharMod_mul_left_cancel hc0 hm0 xm
      rw [h1, h2, mul_comm]
      have hxc' : (xc : ZMod c) = (v : ZMod c) * ((u⁻¹ : (ZMod c)ˣ) : ZMod c) + ((p * v : ℤ) : ZMod c) * (u : ZMod c) := by
        simp only [xc, Int.cast_natCast, ZMod.natCast_zmod_val]
      have hxm' : (xm : ZMod m) = (w : ZMod m) * (1 + (p : ZMod m)) := by
        simp only [xm, Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [hxc', hxm']
    have hsum_eq :
        ∑ u ∈ (Finset.univ : Finset (ZMod (c * m))ˣ).filter (fun u => ((u.val.val : ℕ) : ZMod m) = 1),
            addCharMod (c * m) ((1 : ZMod (c * m)) * ((u⁻¹ : (ZMod (c * m))ˣ) : ZMod (c * m)) +
              (p : ZMod (c * m)) * (u : ZMod (c * m))) =
        addCharMod m ((w : ZMod m) * (1 + (p : ZMod m))) *
          ∑ u : (ZMod c)ˣ, addCharMod c ((v : ZMod c) * ((u⁻¹ : (ZMod c)ˣ) : ZMod c) +
            ((p * v : ℤ) : ZMod c) * (u : ZMod c)) := by
      rw [Finset.mul_sum]; symm
      refine Finset.sum_bij (fun (u : (ZMod c)ˣ) _ => liftU u) ?_ ?_ ?_ (fun u _ => (hphase u).symm)
      · intro u _; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hcast_m (liftU u : ZMod (c * m))]; exact congrArg Prod.snd (e.apply_symm_apply _)
      · intro u₁ _ u₂ _ heq
        have h1 := congrArg (fun z : (ZMod (c * m))ˣ => (e (z : ZMod (c * m))).1) heq
        dsimp only [liftU] at h1
        rw [e.apply_symm_apply, e.apply_symm_apply] at h1
        exact Units.ext h1
      · intro z hz
        have hzm : (e (z : ZMod (c * m))).2 = 1 := (hcast_m _).symm.trans (Finset.mem_filter.mp hz).2
        let u : (ZMod c)ˣ := ⟨(e (z : ZMod (c * m))).1, (e ((z⁻¹ : (ZMod (c * m))ˣ) : ZMod (c * m))).1,
          by simpa using congrArg Prod.fst (map_mul e (z : ZMod (c * m)) ((z⁻¹ : (ZMod (c * m))ˣ) : ZMod (c * m))).symm,
          by simpa using congrArg Prod.fst (map_mul e ((z⁻¹ : (ZMod (c * m))ˣ) : ZMod (c * m)) (z : ZMod (c * m))).symm⟩
        refine ⟨u, Finset.mem_univ _, Units.ext (e.injective ?_)⟩
        change e (e.symm ((e (z : ZMod (c * m))).1, (1 : ZMod m))) = e (z : ZMod (c * m))
        rw [e.apply_symm_apply]; exact Prod.ext rfl hzm.symm
    rw [hsum_eq, norm_mul, norm_addCharMod, one_mul]
  have hcop_v : Nat.Coprime v.natAbs c := by
    rw [← ZMod.isUnit_iff_coprime]
    change IsUnit ((hmu.unit⁻¹.val.val : ℕ) : ZMod c)
    rw [ZMod.natCast_zmod_val]; exact hmu.unit⁻¹.isUnit
  have hgcd1 : Nat.gcd v.natAbs (Nat.gcd ((p : ℤ) * v).natAbs c) = 1 := by
    exact Nat.Coprime.gcd_eq_one (hcop_v.coprime_dvd_right (Nat.gcd_dvd_right _ _))
  have hW_bd := weil_kloosterman_bound hW v ((p : ℤ) * v) hc0
  rw [hgcd1, Nat.cast_one, Real.sqrt_one, mul_one] at hW_bd
  have hJ_bd := norm_besselJ_ofReal_le_pow (k - 1) (4 * π * Real.sqrt (p : ℝ) / ((c * m : ℕ) : ℝ))
  have hJ_arg : |4 * π * Real.sqrt (p : ℝ) / ((c * m : ℕ) : ℝ)| / 2 =
      2 * π * Real.sqrt (p : ℝ) / ((c * m : ℕ) : ℝ) := by
    rw [abs_of_nonneg (by positivity)]; ring
  rw [hJ_arg] at hJ_bd
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  rw [norm_mul, norm_div, Complex.norm_natCast, hcrt_norm]
  calc (‖kloostermanSum v ((p : ℤ) * v) c‖ / ((c * m : ℕ) : ℝ)) *
        ‖Complex.besselJ ((k - 1 : ℕ) : ℂ) ((4 * π * Real.sqrt (p : ℝ) / ((c * m : ℕ) : ℝ) : ℝ) : ℂ)‖
      ≤ (((Nat.divisors c).card : ℝ) * Real.sqrt (c : ℝ) / ((c * m : ℕ) : ℝ)) *
          ((2 * π * Real.sqrt (p : ℝ) / ((c * m : ℕ) : ℝ)) ^ (k - 1) / ((k - 1).factorial : ℝ)) :=
        mul_le_mul (div_le_div_of_nonneg_right hW_bd (by positivity)) hJ_bd (norm_nonneg _) (by positivity)
    _ = (((Nat.divisors c).card : ℝ) / (Real.sqrt (c : ℝ) * (m : ℝ))) *
          ((2 * π * Real.sqrt (p : ℝ) / ((c * m : ℕ) : ℝ)) ^ (k - 1) / ((k - 1).factorial : ℝ)) := by
        congr 1
        have hsq : Real.sqrt (c : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
        rw [Nat.cast_mul, div_eq_div_iff (mul_ne_zero hc_pos.ne' hm_pos.ne') (mul_ne_zero hsq hm_pos.ne')]
        calc ((Nat.divisors c).card : ℝ) * Real.sqrt (c : ℝ) * (Real.sqrt (c : ℝ) * (m : ℝ))
            = ((Nat.divisors c).card : ℝ) * (Real.sqrt (c : ℝ) * Real.sqrt (c : ℝ)) * (m : ℝ) := by ring
          _ = ((Nat.divisors c).card : ℝ) * ((c : ℝ) * (m : ℝ)) := by rw [Real.mul_self_sqrt hc_pos.le]; ring

/-- **Convergent Region-III `r`-Tail Bound for ALL `k ≥ 2` (Including `k = 2` via `r^{-3/2}`):**
For every `k ≥ 2` and `R₁ ≥ 1`, `∑_{r ∈ Ioc R₁ N} (r : ℝ)^(-(k - 1/2)) ≤ 4 · (R₁ : ℝ)^(-(k - 3/2))`. -/
theorem region3_r_tail_convergent_all_k {k R₁ : ℕ} (hk : 2 ≤ k) (hR₁ : 1 ≤ R₁) (N : ℕ) :
    ∑ r ∈ Finset.Ioc R₁ N, ((r : ℝ) ^ (-((k : ℝ) - 1 / 2))) ≤
      4 * ((R₁ : ℝ) ^ (-((k : ℝ) - 3 / 2))) := by
  have hR₁_pos : (0 : ℝ) < (R₁ : ℝ) := by exact_mod_cast (by omega : 0 < R₁)
  -- Factor out `R₁^{-(k-2)}` so it reduces to the universal `r^{-3/2} ≤ 2 (1/√(r-1) - 1/√r)` telescope!
  have hpt : ∀ r ∈ Finset.Ioc R₁ N,
      (r : ℝ) ^ (-((k : ℝ) - 1 / 2)) ≤
        (R₁ : ℝ) ^ (-((k : ℝ) - 2)) * (2 * ((Real.sqrt ((r - 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt (r : ℝ))⁻¹)) := by
    intro r hr
    have ⟨hr1, _⟩ := Finset.mem_Ioc.mp hr
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hrm1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
    have hsplit : (r : ℝ) ^ (-((k : ℝ) - 1 / 2)) = (r : ℝ) ^ (-((k : ℝ) - 2)) * ((r : ℝ) * Real.sqrt (r : ℝ))⁻¹ := by
      rw [mul_inv, ← Real.rpow_neg_one, Real.sqrt_eq_rpow, ← Real.rpow_neg hr_pos.le,
        ← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]
      congr 1; ring
    have hfac : (r : ℝ) ^ (-((k : ℝ) - 2)) ≤ (R₁ : ℝ) ^ (-((k : ℝ) - 2)) :=
      Real.rpow_le_rpow_of_nonpos hR₁_pos (by exact_mod_cast hr1.le) (by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith)
    have htele : ((r : ℝ) * Real.sqrt (r : ℝ))⁻¹ ≤
        2 * ((Real.sqrt ((r - 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt (r : ℝ))⁻¹) := by
      have hsq_r : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hr_pos
      have hsq_rm1 : 0 < Real.sqrt ((r - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hrm1_pos
      have hsub_sq : Real.sqrt (r : ℝ) ^ 2 - Real.sqrt ((r - 1 : ℕ) : ℝ) ^ 2 = 1 := by
        rw [Real.sq_sqrt hr_pos.le, Real.sq_sqrt hrm1_pos.le, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]; ring
      have hdiff : (Real.sqrt ((r - 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt (r : ℝ))⁻¹ =
          1 / (Real.sqrt ((r - 1 : ℕ) : ℝ) * Real.sqrt (r : ℝ) * (Real.sqrt (r : ℝ) + Real.sqrt ((r - 1 : ℕ) : ℝ))) := by
        field_simp [hsq_r.ne', hsq_rm1.ne']
        nlinarith [hsub_sq]
      rw [hdiff, mul_one_div, inv_eq_one_div, div_le_div_iff₀ (mul_pos hr_pos hsq_r) (by positivity)]
      have hle_sq : Real.sqrt ((r - 1 : ℕ) : ℝ) ≤ Real.sqrt (r : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le r 1)
      have hsq2 : Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ) = (r : ℝ) := Real.mul_self_sqrt hr_pos.le
      nlinarith
    rw [hsplit]
    exact mul_le_mul hfac htele (by positivity) (by positivity)
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hsum_tele : ∑ r ∈ Finset.Ioc R₁ N, ((Real.sqrt ((r - 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt (r : ℝ))⁻¹) ≤
      (Real.sqrt (R₁ : ℝ))⁻¹ := by
    by_cases hN : R₁ ≤ N
    · have hbij : ∑ r ∈ Finset.Ioc R₁ N, ((Real.sqrt ((r - 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt (r : ℝ))⁻¹) =
          ∑ j ∈ Finset.range (N - R₁), ((Real.sqrt ((R₁ + j : ℕ) : ℝ))⁻¹ - (Real.sqrt ((R₁ + (j + 1) : ℕ) : ℝ))⁻¹) := by
        symm
        refine Finset.sum_bij (fun j _ => R₁ + j + 1)
          (fun j hj => Finset.mem_Ioc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
          (fun _ _ _ _ h => by omega)
          (fun r hr => ⟨r - R₁ - 1, Finset.mem_range.mpr (by have := Finset.mem_Ioc.mp hr; omega),
            by have := Finset.mem_Ioc.mp hr; omega⟩)
          (fun j _ => by rw [show R₁ + j + 1 - 1 = R₁ + j by omega, Nat.add_assoc])
      rw [hbij, Finset.sum_range_sub' (fun j => (Real.sqrt ((R₁ + j : ℕ) : ℝ))⁻¹) (N - R₁), add_zero]
      linarith [show (0 : ℝ) ≤ (Real.sqrt ((R₁ + (N - R₁) : ℕ) : ℝ))⁻¹ by positivity]
    · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; positivity
  have hcomb : (R₁ : ℝ) ^ (-((k : ℝ) - 2)) * (2 * (Real.sqrt (R₁ : ℝ))⁻¹) =
      2 * (R₁ : ℝ) ^ (-((k : ℝ) - 3 / 2)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hR₁_pos.le, mul_comm 2, ← mul_assoc, ← Real.rpow_add hR₁_pos]
    ring_nf
  calc (R₁ : ℝ) ^ (-((k : ℝ) - 2)) * (2 * ∑ r ∈ Finset.Ioc R₁ N, _)
      ≤ (R₁ : ℝ) ^ (-((k : ℝ) - 2)) * (2 * (Real.sqrt (R₁ : ℝ))⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_tele zero_le_two) (by positivity)
    _ = 2 * (R₁ : ℝ) ^ (-((k : ℝ) - 3 / 2)) := hcomb
    _ ≤ 4 * (R₁ : ℝ) ^ (-((k : ℝ) - 3 / 2)) := by linarith [show (0 : ℝ) ≤ (R₁ : ℝ) ^ (-((k : ℝ) - 3 / 2)) by positivity]

/-! ## 5. Concrete Non-Vacuity Witnesses -/

/-- **Witness 1 (Region I & Region II Bessel-ALS Bounds at `k = 2, m = 1, P = 4, Q' = 2`):** -/
example :
    ‖dyadicBilinearSum 2 ({5, 7} : Finset ℕ) (fun _ _ _ => (1 : ℂ)) (fun _ => (1 : ℂ))
        (fun q' p => Complex.besselJ ((1 : ℕ) : ℂ) ((4 * π * Real.sqrt ((1 * p : ℕ) : ℝ) / (q' : ℝ) : ℝ) : ℂ))‖ ≤
      besselMellinL1Const 2 * Real.sqrt (117 * ((1 * 4 : ℕ) : ℝ)) *
        Real.sqrt (dyadicCoeffMass 2 (fun _ _ _ => (1 : ℂ))) * Real.sqrt (∑ _p ∈ ({5, 7} : Finset ℕ), ‖(1 : ℂ)‖ ^ 2) ∧
    ‖dyadicBilinearSum 2 ({5, 7} : Finset ℕ) (fun _ _ _ => (1 : ℂ)) (fun _ => (1 : ℂ))
        (fun q' p => Complex.besselJ ((1 : ℕ) : ℂ) ((4 * π * Real.sqrt ((1 * p : ℕ) : ℝ) / (q' : ℝ) : ℝ) : ℂ))‖ ≤
      besselRegion2Const 2 * Real.sqrt ((1 * 4 : ℕ) : ℝ) * (Real.sqrt ((1 * 4 : ℕ) : ℝ) / (2 : ℝ)) ^ 0 *
        Real.sqrt (dyadicCoeffMass 2 (fun _ _ _ => (1 : ℂ))) * Real.sqrt (∑ _p ∈ ({5, 7} : Finset ℕ), ‖(1 : ℂ)‖ ^ 2) :=
  ⟨bessel_region1_als_bound (k := 2) (m := 1) (P := 4) (Q' := 2) le_rfl le_rfl (by omega) (by omega) (by omega)
      (S := {5, 7}) (by decide) (fun _ _ _ => 1) (fun _ => 1),
   bessel_region2_series_als_bound (k := 2) (m := 1) (P := 4) (Q' := 2) le_rfl le_rfl (by omega) (by omega) (by omega)
      (S := {5, 7}) (by decide) (fun _ _ _ => 1) (fun _ => 1)⟩

/-- **Witness 2 (Geometric Tail `k = 3`, Region-III `k = 2` Convergent `r`-Tail & Coprime CRT Weil at `c = 5, m = 4`):** -/
example (hW : WeilKloostermanPrimeInput) :
    (∑ m ∈ Finset.range 5, (Real.sqrt (4 : ℝ) / ((2 ^ m * 2 : ℕ) : ℝ)) ^ (3 - 2) ≤ 2) ∧
    (∑ r ∈ Finset.Ioc (4 : ℕ) 10, ((r : ℝ) ^ (-((2 : ℝ) - 1 / 2))) ≤ 4 * ((4 : ℝ) ^ (-((2 : ℝ) - 3 / 2)))) ∧
    (‖(congruenceKloosterman 3 5 4 / ((5 * 4 : ℕ) : ℂ)) *
        Complex.besselJ ((1 : ℕ) : ℂ) ((4 * π * Real.sqrt (3 : ℝ) / ((5 * 4 : ℕ) : ℝ) : ℝ) : ℂ)‖ ≤
      (((Nat.divisors 5).card : ℝ) / (Real.sqrt (5 : ℝ) * (4 : ℝ))) *
        ((2 * π * Real.sqrt (3 : ℝ) / ((5 * 4 : ℕ) : ℝ)) ^ 1 / ((1 : ℕ).factorial : ℝ))) :=
  ⟨bessel_tail_geometric_sum_le_two (k := 3) (P := 4) (Q'₀ := 2) le_rfl (by omega) (by omega) 5,
   region3_r_tail_convergent_all_k (k := 2) (R₁ := 4) le_rfl (by omega) 10,
   bessel_region3_coprime_weil_bound hW (k := 2) (p := 3) (c := 5) (m := 4) (by omega) (by omega) (by decide)⟩

end Foundations.LibGL2Gamma1
