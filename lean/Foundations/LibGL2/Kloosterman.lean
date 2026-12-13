/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-GL2` :
Classical and nebentypus-twisted Kloosterman sums `S(m, n; c)` and `S_χ(m, n; c)`, exact
elementary properties (symmetry, real-valuedness, Ramanujan-sum specialization, trivial totient
bound, and twisted CRT multiplicativity), plus concrete exact evaluations.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Units
import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-!
# Classical & Nebentypus-Twisted Kloosterman Sums (`S(m, n; c)` & `S_χ(m, n; c)`)

* `addCharMod c a`: standard additive character `e(a / c) = exp(2πi a / c)` on `ZMod c`.
* `kloostermanSum m n c`: classical Kloosterman sum `S(m, n; c)` (`0` when `c = 0`).
* `kloostermanSumChi q χ m n c`: nebentypus-twisted Kloosterman sum `S_χ(m, n; c)`.
* `ramanujanSum m c`: Ramanujan sum `c_c(m) = S(m, 0; c)`.
* `kloostermanSum_symm`, `kloostermanSum_conj`, `kloostermanSum_im_eq_zero`,
  `kloostermanSum_zero_right`, `norm_kloostermanSumChi_le_totient`, `kloostermanSum_mul_coprime`.
-/

set_option autoImplicit false

namespace Foundations.LibGL2

open Complex Finset
open scoped Real ComplexConjugate BigOperators

/-! ## 1. Standard Additive Character `e(a / c)` on `ZMod c` -/

/-- The standard additive character `e(a / c) = exp(2πi a / c)` on `ZMod c`. -/
noncomputable def addCharMod (c : ℕ) (a : ZMod c) : ℂ :=
  if c = 0 then 1 else Complex.exp (2 * π * Complex.I * (a.val : ℂ) / (c : ℂ))

lemma addCharMod_eq_exp {c : ℕ} (hc : c ≠ 0) (a : ZMod c) :
    addCharMod c a = Complex.exp (2 * π * Complex.I * (a.val : ℂ) / (c : ℂ)) := by
  simp [addCharMod, hc]

lemma addCharMod_intCast {c : ℕ} (hc : c ≠ 0) (x : ℤ) :
    addCharMod c (x : ZMod c) = Complex.exp (2 * π * Complex.I * (x : ℂ) / (c : ℂ)) := by
  have : NeZero c := ⟨hc⟩
  rw [addCharMod_eq_exp hc]
  have hdvd : (c : ℤ) ∣ (((x : ZMod c).val : ℤ) - x) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  obtain ⟨k, hk⟩ := hdvd
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc
  have hkC : (((x : ZMod c).val : ℂ) - (x : ℂ)) = (c : ℂ) * (k : ℂ) := by exact_mod_cast hk
  have hval : (((x : ZMod c).val : ℂ)) = (x : ℂ) + (c : ℂ) * (k : ℂ) := by linear_combination hkC
  have hexp : 2 * π * Complex.I * (((x : ZMod c).val : ℂ)) / (c : ℂ) =
      2 * π * Complex.I * (x : ℂ) / (c : ℂ) + (k : ℂ) * (2 * π * Complex.I) := by
    rw [hval]; field_simp [hcC]
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma addCharMod_natCast {c : ℕ} (hc : c ≠ 0) (n : ℕ) :
    addCharMod c (n : ZMod c) = Complex.exp (2 * π * Complex.I * (n : ℂ) / (c : ℂ)) := by
  simpa using addCharMod_intCast hc (n : ℤ)

@[simp]
lemma addCharMod_zero (c : ℕ) : addCharMod c 0 = 1 := by
  by_cases hc : c = 0 <;> simp [addCharMod, hc]

lemma addCharMod_add {c : ℕ} (a b : ZMod c) :
    addCharMod c (a + b) = addCharMod c a * addCharMod c b := by
  by_cases hc : c = 0
  · simp [addCharMod, hc]
  · have : NeZero c := ⟨hc⟩
    have hab : ((((a.val : ℤ) + (b.val : ℤ)) : ℤ) : ZMod c) = a + b := by simp
    rw [← hab, addCharMod_intCast hc, addCharMod_eq_exp hc a, addCharMod_eq_exp hc b,
      ← Complex.exp_add]
    congr 1; push_cast; ring

lemma addCharMod_neg {c : ℕ} (a : ZMod c) :
    addCharMod c (-a) = (addCharMod c a)⁻¹ := by
  have h := addCharMod_add a (-a)
  rw [add_neg_cancel, addCharMod_zero] at h
  exact eq_inv_of_mul_eq_one_right h.symm

lemma norm_addCharMod (c : ℕ) (a : ZMod c) : ‖addCharMod c a‖ = 1 := by
  by_cases hc : c = 0
  · simp [addCharMod, hc]
  · rw [addCharMod_eq_exp hc]
    have hre : (2 * π * Complex.I * (a.val : ℂ) / (c : ℂ)) =
        (((2 * π * (a.val : ℝ) / (c : ℝ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [hre, Complex.norm_exp_ofReal_mul_I]

lemma conj_addCharMod (c : ℕ) (a : ZMod c) :
    conj (addCharMod c a) = addCharMod c (-a) := by
  by_cases hc : c = 0
  · simp [addCharMod, hc]
  · have hmul : conj (addCharMod c a) * addCharMod c a = 1 := by
      rw [Complex.conj_mul', norm_addCharMod]; norm_num
    rw [addCharMod_neg]
    exact eq_inv_of_mul_eq_one_left hmul

lemma addCharMod_eq_one_iff {c : ℕ} (hc : c ≠ 0) (a : ZMod c) :
    addCharMod c a = 1 ↔ a = 0 := by
  have : NeZero c := ⟨hc⟩
  constructor
  · intro h
    rw [addCharMod_eq_exp hc, Complex.exp_eq_one_iff] at h
    obtain ⟨k, hk⟩ := h
    have hpi : (2 * π * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc
    have hvalC : (a.val : ℂ) = (c : ℂ) * (k : ℂ) := by
      have h1 : (2 * π * Complex.I) * ((a.val : ℂ) / (c : ℂ)) = (2 * π * Complex.I) * (k : ℂ) := by
        calc (2 * π * Complex.I) * ((a.val : ℂ) / (c : ℂ))
            = 2 * π * Complex.I * (a.val : ℂ) / (c : ℂ) := by ring
          _ = (k : ℂ) * (2 * π * Complex.I) := hk
          _ = (2 * π * Complex.I) * (k : ℂ) := by ring
      rw [mul_comm]
      exact (div_eq_iff hcC).mp (mul_left_cancel₀ hpi h1)
    have hvalZ : (a.val : ℤ) = (c : ℤ) * k := by exact_mod_cast hvalC
    have h0 : ((a.val : ℤ) : ZMod c) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨k, hvalZ⟩
    simpa using h0
  · rintro rfl; exact addCharMod_zero c

/-- Orthogonality of `addCharMod` on `ZMod c`: `∑ x : ZMod c, e(a x / c) = c` if `a = 0` else `0`. -/
lemma sum_addCharMod_mul {c : ℕ} [NeZero c] (a : ZMod c) :
    (∑ x : ZMod c, addCharMod c (a * x)) = if a = 0 then (c : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha; simp [ZMod.card]
  · simp only [ha, ↓reduceIte]
    have hne : addCharMod c a ≠ 1 := fun h1 => ha ((addCharMod_eq_one_iff (NeZero.ne c) a).mp h1)
    have hshift : addCharMod c a * (∑ x : ZMod c, addCharMod c (a * x)) =
        ∑ x : ZMod c, addCharMod c (a * x) := by
      rw [Finset.mul_sum]
      calc ∑ x : ZMod c, addCharMod c a * addCharMod c (a * x)
          = ∑ x : ZMod c, addCharMod c (a * (x + 1)) :=
              Finset.sum_congr rfl fun x _ => by rw [← addCharMod_add]; congr 1; ring
        _ = ∑ x : ZMod c, addCharMod c (a * x) :=
              Equiv.sum_comp (Equiv.addRight (1 : ZMod c)) (fun x => addCharMod c (a * x))
    have hzero : (addCharMod c a - 1) * (∑ x : ZMod c, addCharMod c (a * x)) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)

/-- Scaling invariance of `addCharMod`: for `k > 0`, `e((k * x) / (k * c)) = e(x / c)`. -/
lemma addCharMod_mul_left_cancel {k c : ℕ} (hk : k ≠ 0) (hc : c ≠ 0) (x : ℤ) :
    addCharMod (k * c) ((k * x : ℤ) : ZMod (k * c)) = addCharMod c (x : ZMod c) := by
  rw [addCharMod_intCast (mul_ne_zero hk hc), addCharMod_intCast hc]
  congr 1
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  push_cast; field_simp [hkC]

/-! ## 2. Classical & Nebentypus-Twisted Kloosterman Sums -/

/-- The classical Kloosterman sum `S(m, n; c) = ∑_{d ∈ (ℤ/cℤ)ˣ} e((m d⁻¹ + n d) / c)` (`0` if `c = 0`). -/
noncomputable def kloostermanSum (m n : ℤ) (c : ℕ) : ℂ :=
  if hc : c = 0 then 0 else
    letI : NeZero c := ⟨hc⟩
    ∑ d : (ZMod c)ˣ, addCharMod c ((m : ZMod c) * ((d⁻¹ : (ZMod c)ˣ) : ZMod c) +
      (n : ZMod c) * (d : ZMod c))

/-- The nebentypus-twisted Kloosterman sum
`S_χ(m, n; c) = ∑_{d ∈ (ℤ/cℤ)ˣ} conj(χ(d)) e((m d⁻¹ + n d) / c)` (`0` if `c = 0`). -/
noncomputable def kloostermanSumChi (q : ℕ) (χ : DirichletCharacter ℂ q) (m n : ℤ) (c : ℕ) : ℂ :=
  if hc : c = 0 then 0 else
    letI : NeZero c := ⟨hc⟩
    ∑ d : (ZMod c)ˣ, conj (χ ((d.val.val : ℕ) : ZMod q)) *
      addCharMod c ((m : ZMod c) * ((d⁻¹ : (ZMod c)ˣ) : ZMod c) + (n : ZMod c) * (d : ZMod c))

/-- The Ramanujan sum `c_c(m) = ∑_{d ∈ (ℤ/cℤ)ˣ} e(m d / c)` (`0` if `c = 0`). -/
noncomputable def ramanujanSum (m : ℤ) (c : ℕ) : ℂ :=
  if hc : c = 0 then 0 else
    letI : NeZero c := ⟨hc⟩
    ∑ d : (ZMod c)ˣ, addCharMod c ((m : ZMod c) * (d : ZMod c))

lemma kloostermanSum_eq_sum {c : ℕ} [NeZero c] (m n : ℤ) :
    kloostermanSum m n c =
      ∑ d : (ZMod c)ˣ, addCharMod c ((m : ZMod c) * ((d⁻¹ : (ZMod c)ˣ) : ZMod c) +
        (n : ZMod c) * (d : ZMod c)) := by
  simp [kloostermanSum, NeZero.ne c]

lemma kloostermanSumChi_eq_sum (q : ℕ) (χ : DirichletCharacter ℂ q) {c : ℕ} [NeZero c] (m n : ℤ) :
    kloostermanSumChi q χ m n c =
      ∑ d : (ZMod c)ˣ, conj (χ ((d.val.val : ℕ) : ZMod q)) *
        addCharMod c ((m : ZMod c) * ((d⁻¹ : (ZMod c)ˣ) : ZMod c) + (n : ZMod c) * (d : ZMod c)) := by
  simp [kloostermanSumChi, NeZero.ne c]

lemma ramanujanSum_eq_sum {c : ℕ} [NeZero c] (m : ℤ) :
    ramanujanSum m c = ∑ d : (ZMod c)ˣ, addCharMod c ((m : ZMod c) * (d : ZMod c)) := by
  simp [ramanujanSum, NeZero.ne c]

lemma kloostermanSum_one (m n : ℤ) : kloostermanSum m n 1 = 1 := by
  rw [kloostermanSum_eq_sum, Fintype.sum_unique]
  rw [Subsingleton.elim ((m : ZMod 1) * _ + (n : ZMod 1) * _) (0 : ZMod 1), addCharMod_zero]

/-- For trivial nebentypus `χ = 1` and `q ∣ c`, `S_1(m, n; c) = S(m, n; c)`. -/
theorem kloostermanSumChi_one {q c : ℕ} (hdvd : q ∣ c) (m n : ℤ) :
    kloostermanSumChi q 1 m n c = kloostermanSum m n c := by
  by_cases hc : c = 0
  · subst hc; simp [kloostermanSumChi, kloostermanSum]
  · have : NeZero c := ⟨hc⟩
    rw [kloostermanSumChi_eq_sum, kloostermanSum_eq_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hcast : ((d.val.val : ℕ) : ZMod q) = ZMod.castHom hdvd (ZMod q) (d : ZMod c) := by
      rw [← map_natCast (ZMod.castHom hdvd (ZMod q)), ZMod.natCast_zmod_val]
    have hunit : IsUnit ((d.val.val : ℕ) : ZMod q) := by
      rw [hcast]; exact d.isUnit.map (ZMod.castHom hdvd (ZMod q))
    rw [MulChar.one_apply hunit, map_one, one_mul]

/-- Symmetry: `S(m, n; c) = S(n, m; c)`. -/
theorem kloostermanSum_symm (m n : ℤ) (c : ℕ) :
    kloostermanSum m n c = kloostermanSum n m c := by
  by_cases hc : c = 0
  · subst hc; simp [kloostermanSum]
  · have : NeZero c := ⟨hc⟩
    rw [kloostermanSum_eq_sum, kloostermanSum_eq_sum]
    refine Fintype.sum_equiv (Equiv.inv (ZMod c)ˣ) _ _ fun d => ?_
    simp only [Equiv.inv_apply, inv_inv, add_comm]

/-- Real-valuedness: `conj (S(m, n; c)) = S(m, n; c)`. -/
theorem kloostermanSum_conj (m n : ℤ) (c : ℕ) :
    conj (kloostermanSum m n c) = kloostermanSum m n c := by
  by_cases hc : c = 0
  · subst hc; simp [kloostermanSum]
  · have : NeZero c := ⟨hc⟩
    rw [kloostermanSum_eq_sum, map_sum]
    refine (Finset.sum_congr rfl fun d _ => conj_addCharMod c _).trans ?_
    refine Fintype.sum_equiv (Equiv.mulLeft (-1 : (ZMod c)ˣ)) _ _ fun d => ?_
    congr 1
    have h1 : (((Equiv.mulLeft (-1 : (ZMod c)ˣ) d : (ZMod c)ˣ)) : ZMod c) = -(d : ZMod c) := by
      change ((-1 * d : (ZMod c)ˣ) : ZMod c) = _; simp
    have h2 : ((((Equiv.mulLeft (-1 : (ZMod c)ˣ) d)⁻¹ : (ZMod c)ˣ)) : ZMod c) =
        -((d⁻¹ : (ZMod c)ˣ) : ZMod c) := by
      change (((-1 * d)⁻¹ : (ZMod c)ˣ) : ZMod c) = _; simp
    rw [h1, h2]; ring

theorem kloostermanSum_im_eq_zero (m n : ℤ) (c : ℕ) :
    (kloostermanSum m n c).im = 0 :=
  Complex.conj_eq_iff_im.mp (kloostermanSum_conj m n c)

/-- Unit scaling invariance: for any unit `u ∈ (ℤ/cℤ)ˣ`, `S(m u, n u⁻¹; c) = S(m, n; c)`. -/
lemma kloostermanSum_mul_unit_inv {c : ℕ} [NeZero c] (u : (ZMod c)ˣ) (m n : ℤ) :
    kloostermanSum (m * (u.val.val : ℤ)) (n * ((u⁻¹ : (ZMod c)ˣ).val.val : ℤ)) c =
      kloostermanSum m n c := by
  rw [kloostermanSum_eq_sum, kloostermanSum_eq_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft u⁻¹) _ _ fun d => ?_
  congr 1
  have h1 : ((Equiv.mulLeft u⁻¹ d : (ZMod c)ˣ) : ZMod c) =
      ((u⁻¹ : (ZMod c)ˣ) : ZMod c) * (d : ZMod c) := by
    change ((u⁻¹ * d : (ZMod c)ˣ) : ZMod c) = _; simp
  have h2 : (((Equiv.mulLeft u⁻¹ d)⁻¹ : (ZMod c)ˣ) : ZMod c) =
      ((d⁻¹ : (ZMod c)ˣ) : ZMod c) * (u : ZMod c) := by
    change (((u⁻¹ * d)⁻¹ : (ZMod c)ˣ) : ZMod c) = _; simp [mul_inv_rev]
  rw [h1, h2]
  simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  ring

/-- Ramanujan-sum specialization `S(m, 0; c) = c_c(m)` and `S(0, n; c) = c_c(n)`. -/
theorem kloostermanSum_zero_right (m : ℤ) (c : ℕ) :
    kloostermanSum m 0 c = ramanujanSum m c := by
  by_cases hc : c = 0
  · subst hc; simp [kloostermanSum, ramanujanSum]
  · have : NeZero c := ⟨hc⟩
    rw [kloostermanSum_eq_sum, ramanujanSum_eq_sum]
    refine Fintype.sum_equiv (Equiv.inv (ZMod c)ˣ) _ _ fun d => ?_
    simp

theorem kloostermanSum_zero_left (n : ℤ) (c : ℕ) :
    kloostermanSum 0 n c = ramanujanSum n c := by
  rw [kloostermanSum_symm, kloostermanSum_zero_right]

/-- Trivial totient bound: `‖S_χ(m, n; c)‖ ≤ φ(c)` for every `c : ℕ`. -/
theorem norm_kloostermanSumChi_le_totient (q : ℕ) (χ : DirichletCharacter ℂ q)
    (m n : ℤ) (c : ℕ) :
    ‖kloostermanSumChi q χ m n c‖ ≤ (Nat.totient c : ℝ) := by
  by_cases hc : c = 0
  · subst hc; simp [kloostermanSumChi]
  · have : NeZero c := ⟨hc⟩
    rw [kloostermanSumChi_eq_sum]
    calc ‖∑ d : (ZMod c)ˣ, conj (χ ((d.val.val : ℕ) : ZMod q)) *
            addCharMod c ((m : ZMod c) * ((d⁻¹ : (ZMod c)ˣ) : ZMod c) +
              (n : ZMod c) * (d : ZMod c))‖
        ≤ ∑ d : (ZMod c)ˣ, ‖conj (χ ((d.val.val : ℕ) : ZMod q)) *
            addCharMod c ((m : ZMod c) * ((d⁻¹ : (ZMod c)ˣ) : ZMod c) +
              (n : ZMod c) * (d : ZMod c))‖ := norm_sum_le _ _
      _ ≤ ∑ _d : (ZMod c)ˣ, (1 : ℝ) := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [norm_mul, RCLike.norm_conj, norm_addCharMod, mul_one]
          exact χ.norm_le_one _
      _ = (Nat.totient c : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ZMod.card_units_eq_totient]

/-- Trivial totient bound for untwisted Kloosterman sums: `‖S(m, n; c)‖ ≤ φ(c)`. -/
theorem norm_kloostermanSum_le_totient (m n : ℤ) (c : ℕ) :
    ‖kloostermanSum m n c‖ ≤ (Nat.totient c : ℝ) := by
  simpa [kloostermanSumChi_one (one_dvd c)] using
    norm_kloostermanSumChi_le_totient 1 1 m n c

/-- Trivial modulus bound: `‖S_χ(m, n; c)‖ ≤ c` for every `c : ℕ`. -/
theorem norm_kloostermanSumChi_le_self (q : ℕ) (χ : DirichletCharacter ℂ q)
    (m n : ℤ) (c : ℕ) :
    ‖kloostermanSumChi q χ m n c‖ ≤ (c : ℝ) :=
  (norm_kloostermanSumChi_le_totient q χ m n c).trans (by exact_mod_cast Nat.totient_le c)

/-! ## 3. Twisted CRT Multiplicativity -/

private lemma addCharMod_crt_split {c₁ c₂ : ℕ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hcop : Nat.Coprime c₁ c₂) (u₁ u₂ : ℤ)
    (hu₁ : ((c₂ : ℤ) * u₁ : ZMod c₁) = 1) (hu₂ : ((c₁ : ℤ) * u₂ : ZMod c₂) = 1)
    (x : ZMod (c₁ * c₂)) :
    addCharMod (c₁ * c₂) x =
      addCharMod c₁ ((u₁ : ZMod c₁) * (ZMod.chineseRemainder hcop x).1) *
        addCharMod c₂ ((u₂ : ZMod c₂) * (ZMod.chineseRemainder hcop x).2) := by
  have : NeZero c₁ := ⟨hc₁⟩
  have : NeZero c₂ := ⟨hc₂⟩
  have : NeZero (c₁ * c₂) := ⟨mul_ne_zero hc₁ hc₂⟩
  have hBez : ((c₁ * c₂ : ℕ) : ℤ) ∣ ((c₂ : ℤ) * u₁ + (c₁ : ℤ) * u₂ - 1) := by
    have h1 : (c₁ : ℤ) ∣ ((c₂ : ℤ) * u₁ + (c₁ : ℤ) * u₂ - 1) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one,
        ZMod.natCast_self, zero_mul, add_zero]
      have h1' : ((c₂ : ℤ) : ZMod c₁) * (u₁ : ZMod c₁) = 1 := by simpa using hu₁
      rw [Int.cast_natCast] at h1'; rw [h1', sub_self]
    have h2 : (c₂ : ℤ) ∣ ((c₂ : ℤ) * u₁ + (c₁ : ℤ) * u₂ - 1) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one,
        ZMod.natCast_self, zero_mul, zero_add]
      have h2' : ((c₁ : ℤ) : ZMod c₂) * (u₂ : ZMod c₂) = 1 := by simpa using hu₂
      rw [Int.cast_natCast] at h2'; rw [h2', sub_self]
    rw [Int.ofNat_dvd_left] at h1 h2 ⊢
    exact hcop.mul_dvd_of_dvd_of_dvd h1 h2
  have hx1 : (ZMod.chineseRemainder hcop x).1 = (x.val : ZMod c₁) := by
    have h := congrArg Prod.fst (map_natCast (ZMod.chineseRemainder hcop) x.val)
    simpa [ZMod.natCast_zmod_val] using h
  have hx2 : (ZMod.chineseRemainder hcop x).2 = (x.val : ZMod c₂) := by
    have h := congrArg Prod.snd (map_natCast (ZMod.chineseRemainder hcop) x.val)
    simpa [ZMod.natCast_zmod_val] using h
  rw [hx1, hx2]
  have hL : addCharMod c₁ ((u₁ : ZMod c₁) * (x.val : ZMod c₁)) =
      Complex.exp (2 * π * Complex.I * ((u₁ : ℂ) * (x.val : ℂ)) / (c₁ : ℂ)) := by
    have hcast : ((u₁ : ZMod c₁) * (x.val : ZMod c₁)) = ((u₁ * (x.val : ℤ) : ℤ) : ZMod c₁) := by
      push_cast; rfl
    rw [hcast, addCharMod_intCast hc₁]; push_cast; rfl
  have hR : addCharMod c₂ ((u₂ : ZMod c₂) * (x.val : ZMod c₂)) =
      Complex.exp (2 * π * Complex.I * ((u₂ : ℂ) * (x.val : ℂ)) / (c₂ : ℂ)) := by
    have hcast : ((u₂ : ZMod c₂) * (x.val : ZMod c₂)) = ((u₂ * (x.val : ℤ) : ℤ) : ZMod c₂) := by
      push_cast; rfl
    rw [hcast, addCharMod_intCast hc₂]; push_cast; rfl
  rw [hL, hR, ← Complex.exp_add, addCharMod_eq_exp (mul_ne_zero hc₁ hc₂)]
  obtain ⟨k, hk⟩ := hBez
  have hkC : (c₂ : ℂ) * (u₁ : ℂ) + (c₁ : ℂ) * (u₂ : ℂ) = 1 + (c₁ : ℂ) * (c₂ : ℂ) * (k : ℂ) := by
    have h : (c₂ : ℂ) * (u₁ : ℂ) + (c₁ : ℂ) * (u₂ : ℂ) - 1 = (c₁ : ℂ) * (c₂ : ℂ) * (k : ℂ) := by
      exact_mod_cast hk
    linear_combination h
  have hc1C : (c₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc₁
  have hc2C : (c₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc₂
  have hexp : 2 * π * Complex.I * ((u₁ : ℂ) * (x.val : ℂ)) / (c₁ : ℂ) +
      2 * π * Complex.I * ((u₂ : ℂ) * (x.val : ℂ)) / (c₂ : ℂ) =
      2 * π * Complex.I * (x.val : ℂ) / ((c₁ * c₂ : ℕ) : ℂ) +
        ((k * (x.val : ℤ) : ℤ) : ℂ) * (2 * π * Complex.I) := by
    calc 2 * π * Complex.I * ((u₁ : ℂ) * (x.val : ℂ)) / (c₁ : ℂ) +
          2 * π * Complex.I * ((u₂ : ℂ) * (x.val : ℂ)) / (c₂ : ℂ)
        = 2 * π * Complex.I * (x.val : ℂ) * ((c₂ : ℂ) * (u₁ : ℂ) + (c₁ : ℂ) * (u₂ : ℂ)) /
            ((c₁ : ℂ) * (c₂ : ℂ)) := by field_simp [hc1C, hc2C]
      _ = 2 * π * Complex.I * (x.val : ℂ) * (1 + (c₁ : ℂ) * (c₂ : ℂ) * (k : ℂ)) /
            ((c₁ : ℂ) * (c₂ : ℂ)) := by rw [hkC]
      _ = 2 * π * Complex.I * (x.val : ℂ) / ((c₁ * c₂ : ℕ) : ℂ) +
            ((k * (x.val : ℤ) : ℤ) : ℂ) * (2 * π * Complex.I) := by
          push_cast; field_simp [hc1C, hc2C]
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma prodUnits_mapEquiv_fst {R S₁ S₂ : Type*} [Monoid R] [Monoid S₁] [Monoid S₂]
    (e : R ≃* S₁ × S₂) (d : Rˣ) :
    (e (d : R)).1 = ((((Units.mapEquiv e).trans MulEquiv.prodUnits) d).1 : S₁) := rfl

private lemma prodUnits_mapEquiv_snd {R S₁ S₂ : Type*} [Monoid R] [Monoid S₁] [Monoid S₂]
    (e : R ≃* S₁ × S₂) (d : Rˣ) :
    (e (d : R)).2 = ((((Units.mapEquiv e).trans MulEquiv.prodUnits) d).2 : S₂) := rfl

private lemma prodUnits_mapEquiv_inv_fst {R S₁ S₂ : Type*} [Monoid R] [Monoid S₁] [Monoid S₂]
    (e : R ≃* S₁ × S₂) (d : Rˣ) :
    (e ((d⁻¹ : Rˣ) : R)).1 = (((((Units.mapEquiv e).trans MulEquiv.prodUnits) d).1⁻¹ : S₁ˣ) : S₁) := rfl

private lemma prodUnits_mapEquiv_inv_snd {R S₁ S₂ : Type*} [Monoid R] [Monoid S₁] [Monoid S₂]
    (e : R ≃* S₁ × S₂) (d : Rˣ) :
    (e ((d⁻¹ : Rˣ) : R)).2 = (((((Units.mapEquiv e).trans MulEquiv.prodUnits) d).2⁻¹ : S₂ˣ) : S₂) := rfl

/-- **Twisted CRT Multiplicativity:** For coprime positive integers `c₁, c₂` with
`c₂ u₁ ≡ 1 (mod c₁)` and `c₁ u₂ ≡ 1 (mod c₂)`,
`S(m, n; c₁ c₂) = S(m u₁, n u₁; c₁) · S(m u₂, n u₂; c₂)`. -/
theorem kloostermanSum_mul_coprime {c₁ c₂ : ℕ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hcop : Nat.Coprime c₁ c₂) (m n u₁ u₂ : ℤ)
    (hu₁ : ((c₂ : ℤ) * u₁ : ZMod c₁) = 1) (hu₂ : ((c₁ : ℤ) * u₂ : ZMod c₂) = 1) :
    kloostermanSum m n (c₁ * c₂) =
      kloostermanSum (m * u₁) (n * u₁) c₁ * kloostermanSum (m * u₂) (n * u₂) c₂ := by
  have : NeZero c₁ := ⟨hc₁⟩
  have : NeZero c₂ := ⟨hc₂⟩
  have : NeZero (c₁ * c₂) := ⟨mul_ne_zero hc₁ hc₂⟩
  set eR : ZMod (c₁ * c₂) ≃+* ZMod c₁ × ZMod c₂ := ZMod.chineseRemainder hcop
  set eU : (ZMod (c₁ * c₂))ˣ ≃* (ZMod c₁)ˣ × (ZMod c₂)ˣ :=
    (Units.mapEquiv eR.toMulEquiv).trans MulEquiv.prodUnits
  rw [kloostermanSum_eq_sum, kloostermanSum_eq_sum, kloostermanSum_eq_sum,
    Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Finset.sum_nbij' (fun d => eU d) (fun p => eU.symm p)
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
    (fun d _ => eU.symm_apply_apply d) (fun p _ => eU.apply_symm_apply p) fun d _ => ?_
  rw [addCharMod_crt_split hc₁ hc₂ hcop u₁ u₂ hu₁ hu₂]
  have hd1 := prodUnits_mapEquiv_fst eR.toMulEquiv d
  have hd2 := prodUnits_mapEquiv_snd eR.toMulEquiv d
  have hd1_inv := prodUnits_mapEquiv_inv_fst eR.toMulEquiv d
  have hd2_inv := prodUnits_mapEquiv_inv_snd eR.toMulEquiv d
  have h1 : (eR ((m : ZMod (c₁ * c₂)) * ((d⁻¹ : (ZMod (c₁ * c₂))ˣ) : ZMod (c₁ * c₂)) +
      (n : ZMod (c₁ * c₂)) * (d : ZMod (c₁ * c₂)))).1 =
      (m : ZMod c₁) * (((eU d).1⁻¹ : (ZMod c₁)ˣ) : ZMod c₁) + (n : ZMod c₁) * ((eU d).1 : ZMod c₁) := by
    simp only [map_add, map_mul, map_intCast, Prod.fst_add, Prod.fst_mul, Prod.fst_intCast]
    exact congrArg₂ (· + ·) (congrArg _ hd1_inv) (congrArg _ hd1)
  have h2 : (eR ((m : ZMod (c₁ * c₂)) * ((d⁻¹ : (ZMod (c₁ * c₂))ˣ) : ZMod (c₁ * c₂)) +
      (n : ZMod (c₁ * c₂)) * (d : ZMod (c₁ * c₂)))).2 =
      (m : ZMod c₂) * (((eU d).2⁻¹ : (ZMod c₂)ˣ) : ZMod c₂) + (n : ZMod c₂) * ((eU d).2 : ZMod c₂) := by
    simp only [map_add, map_mul, map_intCast, Prod.snd_add, Prod.snd_mul, Prod.snd_intCast]
    exact congrArg₂ (· + ·) (congrArg _ hd2_inv) (congrArg _ hd2)
  have h1' : (u₁ : ZMod c₁) * ((m : ZMod c₁) * (((eU d).1⁻¹ : (ZMod c₁)ˣ) : ZMod c₁) +
      (n : ZMod c₁) * ((eU d).1 : ZMod c₁)) =
      ((m * u₁ : ℤ) : ZMod c₁) * (((eU d).1⁻¹ : (ZMod c₁)ˣ) : ZMod c₁) +
        ((n * u₁ : ℤ) : ZMod c₁) * ((eU d).1 : ZMod c₁) := by
    simp only [Int.cast_mul]; ring
  have h2' : (u₂ : ZMod c₂) * ((m : ZMod c₂) * (((eU d).2⁻¹ : (ZMod c₂)ˣ) : ZMod c₂) +
      (n : ZMod c₂) * ((eU d).2 : ZMod c₂)) =
      ((m * u₂ : ℤ) : ZMod c₂) * (((eU d).2⁻¹ : (ZMod c₂)ˣ) : ZMod c₂) +
        ((n * u₂ : ℤ) : ZMod c₂) * ((eU d).2 : ZMod c₂) := by
    simp only [Int.cast_mul]; ring
  change addCharMod c₁ ((u₁ : ZMod c₁) * (eR _).1) * addCharMod c₂ ((u₂ : ZMod c₂) * (eR _).2) = _
  rw [h1, h2, h1', h2']

/-! ## 4. Concrete Exact Evaluations & Non-Vacuity Witnesses -/

/-- Exact evaluation `S(1, 1; 2) = 1` (since `1·1 + 1·1 ≡ 0 (mod 2)`). -/
theorem kloostermanSum_one_one_two : kloostermanSum 1 1 2 = 1 := by
  rw [kloostermanSum_eq_sum]
  have huniv : (Finset.univ : Finset (ZMod 2)ˣ) = {1} := by
    ext u
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    apply Units.ext
    have hu : (u : ZMod 2) ≠ 0 := u.ne_zero
    generalize hx : (u : ZMod 2) = x at hu
    fin_cases x
    · exact absurd rfl hu
    · rfl
  rw [huniv, Finset.sum_singleton]
  have h0 : ((1 : ZMod 2) * (((1 : (ZMod 2)ˣ)⁻¹ : (ZMod 2)ˣ) : ZMod 2) +
      (1 : ZMod 2) * ((1 : (ZMod 2)ˣ) : ZMod 2)) = 0 := by decide
  rw [Int.cast_one, h0, addCharMod_zero]

/-- Exact Ramanujan evaluation `S(1, 0; 2) = c_2(1) = -1`. -/
theorem kloostermanSum_one_zero_two : kloostermanSum 1 0 2 = -1 := by
  rw [kloostermanSum_eq_sum]
  have huniv : (Finset.univ : Finset (ZMod 2)ˣ) = {1} := by
    ext u
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    apply Units.ext
    have hu : (u : ZMod 2) ≠ 0 := u.ne_zero
    generalize hx : (u : ZMod 2) = x at hu
    fin_cases x
    · exact absurd rfl hu
    · rfl
  rw [huniv, Finset.sum_singleton]
  have h1 : ((1 : ZMod 2) * (((1 : (ZMod 2)ˣ)⁻¹ : (ZMod 2)ˣ) : ZMod 2) +
      (0 : ZMod 2) * ((1 : (ZMod 2)ˣ) : ZMod 2)) = 1 := by decide
  rw [Int.cast_one, Int.cast_zero, h1, addCharMod_eq_exp two_ne_zero]
  have hv : ((1 : ZMod 2).val : ℂ) = 1 := by simp [ZMod.val_one]
  rw [hv, Nat.cast_ofNat]
  have hexp : 2 * π * Complex.I * 1 / (2 : ℂ) = π * Complex.I := by ring
  rw [hexp, Complex.exp_pi_mul_I]

/-- Exact evaluation `S(1, 1; 3) = -1` (since `e(2/3) + e(4/3) = -1`). -/
theorem kloostermanSum_one_one_three : kloostermanSum 1 1 3 = -1 := by
  rw [kloostermanSum_eq_sum]
  have huniv : (Finset.univ : Finset (ZMod 3)ˣ) = {1, -1} := by
    ext u
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hu : (u : ZMod 3) ≠ 0 := u.ne_zero
    generalize hx : (u : ZMod 3) = x at hu
    fin_cases x
    · exact absurd rfl hu
    · left; exact Units.ext hx
    · right; exact Units.ext (hx.trans (by decide : (2 : ZMod 3) = ((-1 : (ZMod 3)ˣ) : ZMod 3)))
  have hne : (1 : (ZMod 3)ˣ) ≠ -1 := by decide
  rw [huniv, Finset.sum_pair hne]
  have h1 : ((1 : ZMod 3) * (((1 : (ZMod 3)ˣ)⁻¹ : (ZMod 3)ˣ) : ZMod 3) +
      (1 : ZMod 3) * ((1 : (ZMod 3)ˣ) : ZMod 3)) = (2 : ZMod 3) := by decide
  have h2 : ((1 : ZMod 3) * (((-1 : (ZMod 3)ˣ)⁻¹ : (ZMod 3)ˣ) : ZMod 3) +
      (1 : ZMod 3) * ((-1 : (ZMod 3)ˣ) : ZMod 3)) = (1 : ZMod 3) := by decide
  rw [Int.cast_one, h1, h2]
  have hsum := sum_addCharMod_mul (c := 3) (1 : ZMod 3)
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  simp only [one_mul, h10, ↓reduceIte] at hsum
  have h3 : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [h3, Finset.sum_insert (by decide), Finset.sum_pair (by decide), addCharMod_zero] at hsum
  linear_combination hsum

/-- Witness: concrete Kloosterman evaluations, Ramanujan specialization, and real-valuedness. -/
example :
    kloostermanSum 1 1 2 = 1 ∧
      kloostermanSum 1 0 2 = -1 ∧
      kloostermanSum 1 1 3 = -1 ∧
      kloostermanSum 7 0 12 = ramanujanSum 7 12 ∧
      (kloostermanSum 3 5 7).im = 0 :=
  ⟨kloostermanSum_one_one_two,
    kloostermanSum_one_zero_two,
    kloostermanSum_one_one_three,
    kloostermanSum_zero_right 7 12,
    kloostermanSum_im_eq_zero 3 5 7⟩

end Foundations.LibGL2
