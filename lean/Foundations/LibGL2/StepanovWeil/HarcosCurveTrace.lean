/-
Copyright (c) 2026 UyNewNas (subfish-zhou/goldbach-lean) and Goldbach-Proofs contributors.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
SPDX-License-Identifier: Apache-2.0

Ported from `Goldbach-Proofs/binary-goldbach-chowla`@631ef17a1a11c6d78557cf7d6fc6f5f2a9eeae6e
(`Conjectures/Goldbach/FareyHyperbolaRectangles.lean`, L2472–2922 (`HarcosCurve` + `HarcosTrace`); originally adapted from
`subfish-zhou/goldbach-lean`@9d4c3a4010d42aedd9e7231bf94386019cfffccc, Lean `v4.36.0`) to
`Foundations.LibGL2.StepanovWeil`, replacing bare `import Mathlib` with targeted
Mathlib imports, enabling `set_option autoImplicit false`, and adding concrete non-vacuity
witnesses.
-/
import Foundations.LibGL2.StepanovWeil.CompleteKloosterman
import Foundations.LibGL2.StepanovWeil.PointCount
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Trace.Basic

set_option autoImplicit false

section
/- SOURCE MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryHarcosCurve -/

/-!
# Harcos's affine curve

The final paragraph of Harcos, page 12 (`pages/harcos-weil-12.png`), applies
Theorem 7 to `(X^p - X)^2 - 4ab`.  The geometric nonsquareness below follows
the source's factorization argument, rather than assuming a curve estimate.
The count is the actual affine count, not the count of a projective completion.
-/

noncomputable section

namespace Foundations.LibGL2.StepanovWeil

open Polynomial Finset

section Algebra

variable {K : Type*} [Field K]

def harcosCurvePolynomial (p : ℕ) (a b : K) : K[X] :=
  (X ^ p - X) ^ 2 - C (4 * a * b)

theorem harcosCurvePolynomial_eval (p : ℕ) (a b x : K) :
    (harcosCurvePolynomial p a b).eval x = (x ^ p - x) ^ 2 - 4 * a * b := by
  simp [harcosCurvePolynomial]

theorem harcosCurvePolynomial_eval_zero (p : ℕ) (hp : 0 < p) (a b : K) :
    (harcosCurvePolynomial p a b).eval 0 = -(4 * a * b) := by
  simp [harcosCurvePolynomial_eval, hp.ne']

theorem harcosCurvePolynomial_natDegree (p : ℕ) (hp : 1 < p) (a b : K) :
    (harcosCurvePolynomial p a b).natDegree = 2 * p := by
  have hdeg : ((X : K[X]) ^ p - X).natDegree = p := by
    rw [natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · simpa using hp
  simp only [harcosCurvePolynomial, natDegree_sub_C, natDegree_pow, hdeg]

theorem harcosCurvePolynomial_eval_zero_ne (p : ℕ) (hp : 0 < p)
    (htwo : (2 : K) ≠ 0) (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    (harcosCurvePolynomial p a b).eval 0 ≠ 0 := by
  rw [harcosCurvePolynomial_eval_zero p hp]
  have hfour : (4 : K) ≠ 0 := by
    have := mul_ne_zero htwo htwo
    norm_num at this ⊢
    exact this
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hfour ha) hb)

/-- The source's two factors have degree zero, contradicting their `X^p`
coefficients: their sum has coefficient `2`, which is nonzero. -/
theorem harcosCurvePolynomial_not_isSquare (p : ℕ) (hp : 1 < p)
    (htwo : (2 : K) ≠ 0) (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬ IsSquare (harcosCurvePolynomial p a b) := by
  rintro ⟨g, hg⟩
  have hc : (4 * a * b : K) ≠ 0 := by
    have hfour : (4 : K) ≠ 0 := by
      have := mul_ne_zero htwo htwo
      norm_num at this ⊢
      exact this
    exact mul_ne_zero (mul_ne_zero hfour ha) hb
  have hprod : (X ^ p - X - g) * (X ^ p - X + g) = C (4 * a * b) := by
    have he : (X ^ p - X : K[X]) ^ 2 - C (4 * a * b) = g * g := hg
    linear_combination he
  have hnz : (X ^ p - X - g) * (X ^ p - X + g) ≠ 0 := by
    rw [hprod]
    exact C_ne_zero.mpr hc
  have hd := congrArg natDegree hprod
  rw [natDegree_mul (mul_ne_zero_iff.mp hnz).1 (mul_ne_zero_iff.mp hnz).2,
    natDegree_C] at hd
  have hm := coeff_eq_zero_of_natDegree_lt
    (p := X ^ p - X - g) (n := p) (by omega)
  have hp' := coeff_eq_zero_of_natDegree_lt
    (p := X ^ p - X + g) (n := p) (by omega)
  have hp1 : 1 ≠ p := by omega
  simp [coeff_X_pow, coeff_X, hp1] at hm hp'
  apply htwo
  linear_combination hm + hp'

theorem harcosCurvePolynomial_geometrically_not_isSquare
    (p : ℕ) (hp : 1 < p) (htwo : (2 : K) ≠ 0)
    (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬ IsSquare ((harcosCurvePolynomial p a b).map
      (algebraMap K (AlgebraicClosure K))) := by
  have hi := (algebraMap K (AlgebraicClosure K)).injective
  have ht : (2 : AlgebraicClosure K) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero_iff _ hi).mpr htwo
  simpa [harcosCurvePolynomial, map_ofNat] using
    harcosCurvePolynomial_not_isSquare p hp ht
      (algebraMap K (AlgebraicClosure K) a) (algebraMap K (AlgebraicClosure K) b)
      ((map_ne_zero_iff _ hi).mpr ha) ((map_ne_zero_iff _ hi).mpr hb)

end Algebra

section FiniteField

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The actual affine count in the last paragraph of Harcos, page 12. -/
def harcosCurvePointCount (p : ℕ) (a b : F) : ℕ :=
  (univ.filter fun xy : F × F =>
    xy.2 ^ 2 = (xy.1 ^ p - xy.1) ^ 2 - 4 * a * b).card

theorem harcosCurvePointCount_eq_stepanovPointCount (p : ℕ) (a b : F) :
    harcosCurvePointCount p a b = stepanovPointCount (harcosCurvePolynomial p a b) := by
  simp only [harcosCurvePointCount, stepanovPointCount, harcosCurvePolynomial_eval]

/-- Harcos's specialization, with all polynomial hypotheses discharged. -/
theorem harcos_curve_pointCount_bound (p : ℕ) [CharP F p]
    (hp : p.Prime) (hp2 : p ≠ 2) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (hq : 12 * p < Fintype.card F) :
    |(harcosCurvePointCount p a b : ℝ) - Fintype.card F| <
      8 * p * ⌈Real.sqrt (Fintype.card F : ℝ)⌉₊ := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ht : (2 : F) ≠ 0 := by
    exact_mod_cast CharP.cast_ne_zero_of_ne_of_prime F Nat.prime_two hp2
  have hodd : Odd (Fintype.card F) := by
    apply Nat.odd_iff.mpr
    apply FiniteField.odd_card_of_char_ne_two
    simpa only [ringChar.eq F p] using hp2
  have hdeg := harcosCurvePolynomial_natDegree p (by omega) a b
  have h := stepanov_pointCount_bound_of_eval_zero_ne (harcosCurvePolynomial p a b)
    hodd (harcosCurvePolynomial_eval_zero_ne p (by omega) ht a b ha hb)
    (harcosCurvePolynomial_geometrically_not_isSquare p (by omega) ht a b ha hb)
    (by omega) (by omega)
  rw [← harcosCurvePointCount_eq_stepanovPointCount, hdeg] at h
  convert h using 1
  push_cast
  ring

/-- The source's `n ≥ 4` range is inside the range `q > 12p`. -/
theorem harcos_twelve_mul_lt_pow (p n : ℕ) (hp : 3 ≤ p) (hn : 4 ≤ n) :
    12 * p < p ^ n := by
  have h2 : 9 ≤ p ^ 2 := by nlinarith
  have h3 : 27 ≤ p ^ 3 := by nlinarith
  have h4 : 12 * p < p ^ 4 := by nlinarith
  exact h4.trans_le (pow_le_pow_right₀ (by omega) hn)

/-- In characteristic `p`, every finite field of size `p^n`, `n ≥ 4`,
satisfies the specialized estimate, with no assumed curve bound. -/
theorem harcos_curve_pointCount_bound_of_card_eq_pow (p n : ℕ) [CharP F p]
    (hp : p.Prime) (hp2 : p ≠ 2) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (hcard : Fintype.card F = p ^ n) (hn : 4 ≤ n) :
    |(harcosCurvePointCount p a b : ℝ) - (p : ℝ) ^ n| <
      8 * p * ⌈Real.sqrt ((p : ℝ) ^ n)⌉₊ := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq : 12 * p < Fintype.card F := by
    rw [hcard]
    exact harcos_twelve_mul_lt_pow p n hp3 hn
  simpa only [hcard, Nat.cast_pow] using
    harcos_curve_pointCount_bound p hp hp2 a b ha hb hq

end FiniteField

end Foundations.LibGL2.StepanovWeil
end
end

section
/- SOURCE MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryHarcosTrace -/

/-!
# Harcos's trace-zero count

The last six counting lines of Corollary 3 on Harcos, page 8
(`pages/harcos-stepanov-08.png`), use the actual field trace and the
change of variables `y = 2at - (x^p - x)`.
-/

noncomputable section

namespace Foundations.LibGL2.StepanovWeil

open Polynomial Finset

section Trace

variable (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]

/-- The relative Artin--Schreier linear map for finite fields. -/
def harcosArtinSchreier : L →ₗ[K] L :=
  (FiniteField.frobeniusAlgHom K L).toLinearMap - LinearMap.id

omit [Fintype L] in
@[simp] theorem harcosArtinSchreier_apply (x : L) :
    harcosArtinSchreier K L x = x ^ Fintype.card K - x := rfl

/-- Frobenius invariance of the actual algebra trace. -/
theorem harcos_trace_pow_card (x : L) :
    Algebra.trace K L (x ^ Fintype.card K) = Algebra.trace K L x :=
  Algebra.trace_eq_of_algEquiv (FiniteField.frobeniusAlgEquivOfAlgebraic K L) x

theorem harcos_trace_artinSchreier (x : L) :
    Algebra.trace K L (harcosArtinSchreier K L x) = 0 := by
  rw [harcosArtinSchreier_apply, map_sub, harcos_trace_pow_card, sub_self]

omit [Fintype L] in
/-- The fixed points of the relative Frobenius are exactly the embedded base field. -/
theorem harcos_pow_card_eq_self_iff (x : L) :
    x ^ Fintype.card K = x ↔ ∃ c : K, algebraMap K L c = x := by
  classical
  have hr := Polynomial.roots_map_of_injective_of_card_eq_natDegree
    (p := (X ^ Fintype.card K - X : K[X])) (algebraMap K L).injective
    (by rw [FiniteField.roots_X_pow_card_sub_X,
      Polynomial.natDegree_X_pow_sub_X (R := K) Fintype.one_lt_card]; rfl)
  have hn := Polynomial.X_pow_sub_X_ne_zero (R := L) (Fintype.one_lt_card (α := K))
  have hm : (X ^ Fintype.card K - X : L[X]).roots =
      (univ.val : Multiset K).map (algebraMap K L) := by
    simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      FiniteField.roots_X_pow_card_sub_X] using hr.symm
  rw [← sub_eq_zero, ← show
    (X ^ Fintype.card K - X : L[X]).IsRoot x ↔
      x ^ Fintype.card K - x = 0 by simp [Polynomial.IsRoot],
    ← Polynomial.mem_roots hn, hm]
  simp

omit [Fintype L] in
theorem harcos_artinSchreier_ker :
    (harcosArtinSchreier K L).ker = (Algebra.linearMap K L).range := by
  ext x
  simp only [LinearMap.mem_ker, harcosArtinSchreier_apply, sub_eq_zero,
    LinearMap.mem_range, Algebra.linearMap_apply, harcos_pow_card_eq_self_iff]

omit [Fintype L] in
theorem harcos_artinSchreier_ker_finrank :
    Module.finrank K (harcosArtinSchreier K L).ker = 1 := by
  rw [harcos_artinSchreier_ker,
    LinearMap.finrank_range_of_inj (algebraMap K L).injective]
  exact Module.finrank_self K

/-- Rank-nullity and nondegeneracy of the trace give additive Hilbert 90 here,
without assuming any trace-zero solvability statement. -/
theorem harcos_artinSchreier_range :
    (harcosArtinSchreier K L).range = (Algebra.trace K L).ker := by
  have hle : (harcosArtinSchreier K L).range ≤ (Algebra.trace K L).ker := by
    rintro _ ⟨x, rfl⟩
    exact harcos_trace_artinSchreier K L x
  apply Submodule.eq_of_le_of_finrank_eq hle
  have ha := LinearMap.finrank_range_add_finrank_ker (harcosArtinSchreier K L)
  have ht := LinearMap.finrank_range_add_finrank_ker (Algebra.trace K L)
  rw [harcos_artinSchreier_ker_finrank] at ha
  rw [LinearMap.range_eq_top.mpr (Algebra.trace_surjective K L)] at ht
  simp only [finrank_top, Module.finrank_self] at ht
  omega

theorem harcos_artinSchreier_exists_iff (c : L) :
    (∃ x : L, x ^ Fintype.card K - x = c) ↔ Algebra.trace K L c = 0 := by
  change c ∈ (harcosArtinSchreier K L).range ↔ c ∈ (Algebra.trace K L).ker
  rw [harcos_artinSchreier_range]

/-- Every nonempty Artin--Schreier fiber has exactly `#K` elements; the empty
fibers are exactly those with nonzero field trace. -/
theorem harcos_artinSchreier_fiber_card [DecidableEq L] [DecidableEq K] (c : L) :
    (univ.filter fun x : L => x ^ Fintype.card K - x = c).card =
      if Algebra.trace K L c = 0 then Fintype.card K else 0 := by
  classical
  change (univ.filter fun x : L => harcosArtinSchreier K L x = c).card = _
  by_cases hc : Algebra.trace K L c = 0
  · simp only [hc, ↓reduceIte]
    obtain ⟨r, hr⟩ := (harcos_artinSchreier_exists_iff K L c).mpr hc
    change harcosArtinSchreier K L r = c at hr
    have hcard : (univ.filter fun x : L => harcosArtinSchreier K L x = 0).card =
        Fintype.card K := by
      simpa only [harcos_artinSchreier_ker_finrank, pow_one,
        Fintype.card_subtype, LinearMap.mem_ker] using
        (Module.card_eq_pow_finrank (K := K) (V := (harcosArtinSchreier K L).ker))
    calc
      _ = (univ.filter fun x : L => harcosArtinSchreier K L x = 0).card := by
        refine card_nbij' (fun x : L => x - r) (fun x : L => x + r) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [mem_coe, mem_filter, mem_univ, true_and] at hx ⊢
          rw [map_sub, hx, hr, sub_self]
        · intro x hx
          simp only [mem_coe, mem_filter, mem_univ, true_and] at hx ⊢
          rw [map_add, hx, hr, zero_add]
        · intro x _
          exact sub_add_cancel x r
        · intro x _
          exact add_sub_cancel_right x r
      _ = Fintype.card K := hcard
  · simp only [hc, ↓reduceIte]
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    exact hc ((harcos_artinSchreier_exists_iff K L c).mp ⟨x, hx⟩)

end Trace

section ChangeOfVariables

variable {F : Type*} [Field F]

theorem harcos_artinSchreier_eq_iff_quadratic (s a b t : F) (ht : t ≠ 0) :
    s = a * t + b / t ↔ a * t ^ 2 - s * t + b = 0 := by
  constructor
  · intro h
    have h' := (eq_div_iff ht).mp (show s - a * t = b / t by rw [h]; ring)
    linear_combination -h'
  · intro h
    have h' : (s - a * t) * t = b := by linear_combination -h
    have := (eq_div_iff ht).mpr h'
    linear_combination this

theorem harcos_square_iff_quadratic (htwo : (2 : F) ≠ 0)
    (s a b t : F) (ha : a ≠ 0) :
    (2 * a * t - s) ^ 2 = s ^ 2 - 4 * a * b ↔
      a * t ^ 2 - s * t + b = 0 := by
  have hfour : (4 : F) ≠ 0 := by
    have h := mul_ne_zero htwo htwo
    norm_num at h ⊢
    exact h
  constructor
  · intro h
    have h' : (4 * a) * (a * t ^ 2 - s * t + b) = 0 := by
      linear_combination h
    exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero hfour ha)
  · intro h
    linear_combination 4 * a * h

theorem harcos_quadratic_parameter_nonzero (s a b t : F) (hb : b ≠ 0)
    (h : a * t ^ 2 - s * t + b = 0) : t ≠ 0 := by
  intro ht
  apply hb
  simpa only [ht, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, zero_add] using h

/-- The explicit inverse substitution `t = (y+s)/(2a)`. -/
theorem harcos_curve_parameter_inverse (htwo : (2 : F) ≠ 0)
    (s a y : F) (ha : a ≠ 0) :
    2 * a * ((y + s) / (2 * a)) - s = y := by
  field_simp [htwo, ha]
  ring

/-- Harcos's change of variables, with nonzero `t` represented by a unit.
Its forward map is exactly `(x,t) ↦ (x,2at-(x^p-x))`; the surjectivity proof
constructs the inverse parameter `(y+(x^p-x))/(2a)`. -/
def harcosCurveArtinSchreierEquiv (p : ℕ) (htwo : (2 : F) ≠ 0)
    (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    {xt : F × Fˣ // xt.1 ^ p - xt.1 = a * (xt.2 : F) + b / (xt.2 : F)} ≃
      {xy : F × F // xy.2 ^ 2 = (xy.1 ^ p - xy.1) ^ 2 - 4 * a * b} :=
  Equiv.ofBijective
    (fun xt => ⟨(xt.1.1, 2 * a * (xt.1.2 : F) - (xt.1.1 ^ p - xt.1.1)),
      (harcos_square_iff_quadratic htwo _ a b _ ha).mpr
        ((harcos_artinSchreier_eq_iff_quadratic _ a b _ (Units.ne_zero _)).mp xt.2)⟩)
    (by
      constructor
      · intro xt xu h
        apply Subtype.ext
        have hx := congrArg (fun z => z.1.1) h
        have hy := congrArg (fun z => z.1.2) h
        dsimp only at hx hy
        apply Prod.ext hx
        apply Units.val_injective
        rw [hx] at hy
        have hmul : (2 * a) * (xt.1.2 : F) = (2 * a) * (xu.1.2 : F) := by
          linear_combination hy
        exact mul_left_cancel₀ (mul_ne_zero htwo ha) hmul
      · intro xy
        let s := xy.1.1 ^ p - xy.1.1
        let t := (xy.1.2 + s) / (2 * a)
        have hinv : 2 * a * t - s = xy.1.2 :=
          harcos_curve_parameter_inverse htwo s a xy.1.2 ha
        have hquad : a * t ^ 2 - s * t + b = 0 := by
          apply (harcos_square_iff_quadratic htwo s a b t ha).mp
          rw [hinv]
          exact xy.2
        have ht := harcos_quadratic_parameter_nonzero s a b t hb hquad
        refine ⟨⟨(xy.1.1, Units.mk0 t ht), ?_⟩, ?_⟩
        · exact (harcos_artinSchreier_eq_iff_quadratic s a b t ht).mpr hquad
        · apply Subtype.ext
          exact Prod.ext rfl hinv)


end ChangeOfVariables

section Counts

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem harcosCurvePointCount_eq_artinSchreier_pairCount
    (p : ℕ) (htwo : (2 : F) ≠ 0) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    harcosCurvePointCount p a b =
      (univ.filter fun xt : F × Fˣ =>
        xt.1 ^ p - xt.1 = a * (xt.2 : F) + b / (xt.2 : F)).card := by
  classical
  simpa only [Fintype.card_subtype, harcosCurvePointCount] using
    (Fintype.card_congr (harcosCurveArtinSchreierEquiv p htwo a b ha hb)).symm

/-- The relative finite-field version of Harcos's trace-zero counting identity. -/
theorem harcosCurvePointCount_eq_card_mul_traceZero
    (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra K F]
    (htwo : (2 : F) ≠ 0) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    harcosCurvePointCount (Fintype.card K) a b =
      Fintype.card K *
        (univ.filter fun t : Fˣ =>
          Algebra.trace K F (a * (t : F) + b / (t : F)) = 0).card := by
  classical
  rw [harcosCurvePointCount_eq_artinSchreier_pairCount _ htwo a b ha hb]
  calc
    _ = ∑ t : Fˣ, (univ.filter fun x : F =>
        x ^ Fintype.card K - x = a * (t : F) + b / (t : F)).card := by
      simp only [card_filter, Fintype.sum_prod_type]
      exact sum_comm
    _ = ∑ t : Fˣ, if Algebra.trace K F (a * (t : F) + b / (t : F)) = 0
        then Fintype.card K else 0 := by
      apply sum_congr rfl
      intro t _
      exact harcos_artinSchreier_fiber_card K F _
    _ = _ := by
      rw [card_filter, mul_sum]
      apply sum_congr rfl
      intro t _
      split_ifs <;> simp


/-- The last six counting lines of Harcos, Corollary 3, page 8. -/
theorem harcosCurvePointCount_eq_prime_mul_traceZero (p : ℕ) [Fact p.Prime]
    [CharP F p] [Algebra (ZMod p) F] (hp2 : p ≠ 2)
    (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    harcosCurvePointCount p a b =
      p * (univ.filter fun t : Fˣ =>
        Algebra.trace (ZMod p) F (a * (t : F) + b * (t : F)⁻¹) = 0).card := by
  have htwo : (2 : F) ≠ 0 := by
    exact_mod_cast CharP.cast_ne_zero_of_ne_of_prime F Nat.prime_two hp2
  simpa only [ZMod.card, div_eq_mul_inv] using
    harcosCurvePointCount_eq_card_mul_traceZero (ZMod p) htwo a b ha hb

end Counts

/-- Non-vacuity witness: Harcos curve point-count trace identity over `ZMod 3`. -/
example :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    harcosCurvePointCount (F := ZMod 3) 3 (1 : ZMod 3) (1 : ZMod 3) =
      3 * (univ.filter fun t : (ZMod 3)ˣ =>
        Algebra.trace (ZMod 3) (ZMod 3) ((1 : ZMod 3) * (t : ZMod 3) + (1 : ZMod 3) * (t : ZMod 3)⁻¹) = 0).card := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact harcosCurvePointCount_eq_prime_mul_traceZero 3 (by decide) 1 1 one_ne_zero one_ne_zero

end Foundations.LibGL2.StepanovWeil
end
end
