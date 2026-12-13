/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-GL2` :
Full Hecke algebra `{T_n}_{n ≥ 0}` on `nebentypusSubmodule q k χ ≤ CuspForm (Gamma1 q) k`
and `CuspForm (Gamma0 q) k`, prime-power recursion `T_{p^{r+2}} = T_p T_{p^{r+1}} - χ(p) p^(k-1) T_{p^r}`,
coprime multiplicativity `T_{mn} = T_m T_n`, full commutativity `T_m T_n = T_n T_m`, and Fourier
coefficient formulas `a_1(T_m f) = a_m(f)` and `a_n(T_m f) = a_{mn}(f)` for `(m, n) = 1`.
(Petersson adjointness and symmetry live in `HeckeAdjoint.lean`.)
-/
import Foundations.LibGL2.HeckeOperators
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Full Hecke Algebra `{T_n}`, Multiplicativity, Recursion, and Fourier Formulas

* `heckePrimeOpChi_comm`: commutativity of prime Hecke operators on `nebentypusSubmodule q k χ`.
* `heckePrimePowOpChi`, `heckeOpChi`, `heckeOpGamma0`: general Hecke operators `T_n` for all `n`.
* `heckeOpChi_mul_coprime`, `heckeOpChi_prime_pow_succ`, `heckeOpChi_comm` (and `Gamma0` versions).
* `coeff_heckePrimePowOpChi`, `coeff_heckeOpChi_of_coprime`, `coeff_one_heckeOpChi`:
  Fourier coefficient action of `T_{p^r}` and `T_m`.
-/

set_option autoImplicit false

namespace Foundations.LibGL2

open Complex UpperHalfPlane ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open FormalMath.ModularForms
open scoped MatrixGroups ModularForm Real ComplexConjugate

/-! ## 1. Commutativity of Prime Hecke Operators -/

/-- Prime Hecke operators `T_{p₁}` and `T_{p₂}` commute on `nebentypusSubmodule q k χ`. -/
theorem heckePrimeOpChi_comm {q : ℕ} [NeZero q] {k : ℤ} {χ : DirichletCharacter ℂ q}
    {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) :
    Commute (heckePrimeOpChi q k χ p₁ hp₁) (heckePrimeOpChi q k χ p₂ hp₂) := by
  by_cases heq : p₁ = p₂
  · subst heq; rfl
  have hcop : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr heq
  apply LinearMap.ext; intro f
  apply Subtype.ext
  refine cuspForm_gamma1_ext_coeff fun n => ?_
  change RamanujanPeterssonNebentypus.coeff
      (heckePrimeOpChi q k χ p₁ hp₁ (heckePrimeOpChi q k χ p₂ hp₂ f)).1 n =
    RamanujanPeterssonNebentypus.coeff
      (heckePrimeOpChi q k χ p₂ hp₂ (heckePrimeOpChi q k χ p₁ hp₁ f)).1 n
  simp only [coeff_heckePrimeOpChi hp₁, coeff_heckePrimeOpChi hp₂]
  by_cases h1 : p₁ ∣ n <;> by_cases h2 : p₂ ∣ n
  · obtain ⟨m, hm⟩ := hcop.mul_dvd_of_dvd_of_dvd h1 h2
    have h2_p1n : p₂ ∣ p₁ * n := dvd_mul_of_dvd_right h2 p₁
    have h1_p2n : p₁ ∣ p₂ * n := dvd_mul_of_dvd_right h1 p₂
    have h2_n1 : p₂ ∣ n / p₁ := ⟨m, by
      rw [hm, mul_assoc, Nat.mul_div_cancel_left _ hp₁.pos]⟩
    have h1_n2 : p₁ ∣ n / p₂ := ⟨m, by
      rw [hm, mul_assoc, mul_comm p₂ m, ← mul_assoc, Nat.mul_div_cancel _ hp₂.pos]⟩
    have heq1 : p₂ * (p₁ * n) = p₁ * (p₂ * n) := by ring
    have heq2 : (p₁ * n) / p₂ = p₁ * (n / p₂) := Nat.mul_div_assoc p₁ h2
    have heq3 : (p₂ * n) / p₁ = p₂ * (n / p₁) := Nat.mul_div_assoc p₂ h1
    have heq4 : (n / p₁) / p₂ = (n / p₂) / p₁ := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
    simp only [h1, h2, h2_p1n, h1_p2n, h2_n1, h1_n2, ↓reduceIte, heq1, heq2, heq3, heq4]
    ring
  · have h2_p1n : ¬ p₂ ∣ p₁ * n := fun h => h2 (hcop.symm.dvd_of_dvd_mul_left h)
    have h1_p2n : p₁ ∣ p₂ * n := dvd_mul_of_dvd_right h1 p₂
    have h2_n1 : ¬ p₂ ∣ n / p₁ := fun h => h2 (dvd_trans h (Nat.div_dvd_of_dvd h1))
    have heq1 : p₂ * (p₁ * n) = p₁ * (p₂ * n) := by ring
    have heq3 : (p₂ * n) / p₁ = p₂ * (n / p₁) := Nat.mul_div_assoc p₂ h1
    simp only [h1, h2, h2_p1n, h1_p2n, h2_n1, ↓reduceIte, heq1, heq3]
    ring
  · have h2_p1n : p₂ ∣ p₁ * n := dvd_mul_of_dvd_right h2 p₁
    have h1_p2n : ¬ p₁ ∣ p₂ * n := fun h => h1 (hcop.dvd_of_dvd_mul_left h)
    have h1_n2 : ¬ p₁ ∣ n / p₂ := fun h => h1 (dvd_trans h (Nat.div_dvd_of_dvd h2))
    have heq1 : p₂ * (p₁ * n) = p₁ * (p₂ * n) := by ring
    have heq2 : (p₁ * n) / p₂ = p₁ * (n / p₂) := Nat.mul_div_assoc p₁ h2
    simp only [h1, h2, h2_p1n, h1_p2n, h1_n2, ↓reduceIte, heq1, heq2]
    ring
  · have h2_p1n : ¬ p₂ ∣ p₁ * n := fun h => h2 (hcop.symm.dvd_of_dvd_mul_left h)
    have h1_p2n : ¬ p₁ ∣ p₂ * n := fun h => h1 (hcop.dvd_of_dvd_mul_left h)
    have heq1 : p₂ * (p₁ * n) = p₁ * (p₂ * n) := by ring
    simp only [h1, h2, h2_p1n, h1_p2n, ↓reduceIte, heq1]

/-! ## 2. Prime-Power Recursion and General Hecke Operators `T_n` -/

/-- Prime-power Hecke operator `T_{p^r}` defined via the classical recursion
`T_1 = 1`, `T_p = heckePrimeOpChi`, `T_{p^{r+2}} = T_p ∘ T_{p^{r+1}} - χ(p) p^(k-1) T_{p^r}`. -/
noncomputable def heckePrimePowOpChi (q : ℕ) [NeZero q] (k : ℤ) (χ : DirichletCharacter ℂ q)
    (p : ℕ) (hp : p.Prime) : ℕ → Module.End ℂ (nebentypusSubmodule q k χ)
  | 0 => 1
  | 1 => heckePrimeOpChi q k χ p hp
  | r + 2 =>
      (heckePrimeOpChi q k χ p hp) * (heckePrimePowOpChi q k χ p hp (r + 1)) -
        (χ (p : ZMod q) * (p : ℂ) ^ (k - 1)) • heckePrimePowOpChi q k χ p hp r

/-- Commutativity of prime-power Hecke operators for any primes `p₁, p₂` and exponents `r₁, r₂`. -/
theorem heckePrimePowOpChi_comm {q : ℕ} [NeZero q] {k : ℤ} {χ : DirichletCharacter ℂ q}
    {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (r₁ r₂ : ℕ) :
    Commute (heckePrimePowOpChi q k χ p₁ hp₁ r₁) (heckePrimePowOpChi q k χ p₂ hp₂ r₂) := by
  have h1 : ∀ r : ℕ, Commute (heckePrimeOpChi q k χ p₁ hp₁)
      (heckePrimePowOpChi q k χ p₂ hp₂ r) := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      match r with
      | 0 => exact Commute.one_right _
      | 1 => exact heckePrimeOpChi_comm hp₁ hp₂
      | m + 2 =>
        change Commute (heckePrimeOpChi q k χ p₁ hp₁)
          ((heckePrimeOpChi q k χ p₂ hp₂) * (heckePrimePowOpChi q k χ p₂ hp₂ (m + 1)) -
            (χ (p₂ : ZMod q) * (p₂ : ℂ) ^ (k - 1)) • heckePrimePowOpChi q k χ p₂ hp₂ m)
        refine Commute.sub_right ?_ ?_
        · exact (heckePrimeOpChi_comm hp₁ hp₂).mul_right (ih (m + 1) (by omega))
        · exact (ih m (by omega)).smul_right _
  induction r₁ using Nat.strong_induction_on with
  | ind r₁ ih =>
    match r₁ with
    | 0 => exact Commute.one_left _
    | 1 => exact h1 r₂
    | m + 2 =>
      change Commute
        ((heckePrimeOpChi q k χ p₁ hp₁) * (heckePrimePowOpChi q k χ p₁ hp₁ (m + 1)) -
          (χ (p₁ : ZMod q) * (p₁ : ℂ) ^ (k - 1)) • heckePrimePowOpChi q k χ p₁ hp₁ m)
        (heckePrimePowOpChi q k χ p₂ hp₂ r₂)
      refine Commute.sub_left ?_ ?_
      · exact (h1 r₂).mul_left (ih (m + 1) (by omega))
      · exact (ih m (by omega)).smul_left _

/-- The `n`-th Hecke operator `T_n` on `nebentypusSubmodule q k χ` (`T_0 = 0`, `T_1 = 1`,
`T_n = ∏_{p ∣ n} T_{p^{v_p(n)}}`). -/
noncomputable def heckeOpChi (q : ℕ) [NeZero q] (k : ℤ) (χ : DirichletCharacter ℂ q) (n : ℕ) :
    Module.End ℂ (nebentypusSubmodule q k χ) :=
  if n = 0 then 0
  else
    n.primeFactors.noncommProd
      (fun p => if hp : p.Prime then heckePrimePowOpChi q k χ p hp (n.factorization p) else 1)
      (fun p₁ _ p₂ _ _ => by
        dsimp only [Function.onFun]
        by_cases hp₁ : p₁.Prime <;> by_cases hp₂ : p₂.Prime <;>
          simp only [hp₁, hp₂, ↓reduceDIte]
        · exact heckePrimePowOpChi_comm hp₁ hp₂ _ _
        · exact Commute.one_right _
        · exact Commute.one_left _
        · exact Commute.one_right _)

@[simp] lemma heckeOpChi_zero (q : ℕ) [NeZero q] (k : ℤ) (χ : DirichletCharacter ℂ q) :
    heckeOpChi q k χ 0 = 0 := by simp [heckeOpChi]

@[simp] lemma heckeOpChi_one (q : ℕ) [NeZero q] (k : ℤ) (χ : DirichletCharacter ℂ q) :
    heckeOpChi q k χ 1 = 1 := by simp [heckeOpChi]

lemma heckeOpChi_prime_pow {q : ℕ} [NeZero q] {k : ℤ} {χ : DirichletCharacter ℂ q}
    {p : ℕ} (hp : p.Prime) (r : ℕ) :
    heckeOpChi q k χ (p ^ r) = heckePrimePowOpChi q k χ p hp r := by
  rcases r with _ | r
  · simp [heckeOpChi, heckePrimePowOpChi]
  · have hne : p ^ (r + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
    have hpf : (p ^ (r + 1)).primeFactors = {p} := Nat.primeFactors_pow p (Nat.succ_ne_zero r) ▸
      hp.primeFactors
    unfold heckeOpChi
    simp only [hne, ↓reduceIte]
    refine (Finset.noncommProd_congr hpf (fun x _ => rfl) _).trans ?_
    rw [Finset.noncommProd_singleton]
    simp [hp]

lemma heckeOpChi_prime {q : ℕ} [NeZero q] {k : ℤ} {χ : DirichletCharacter ℂ q}
    {p : ℕ} (hp : p.Prime) :
    heckeOpChi q k χ p = heckePrimeOpChi q k χ p hp := by
  have h := heckeOpChi_prime_pow (q := q) (k := k) (χ := χ) hp 1
  simpa [heckePrimePowOpChi] using h

/-- **Prime-Power Hecke Recursion:**
`T_{p^{r+2}} = T_p ∘ T_{p^{r+1}} - χ(p) p^(k-1) T_{p^r}` on `S_k(Γ₁(q), χ)`. -/
theorem heckeOpChi_prime_pow_succ {q : ℕ} [NeZero q] {k : ℤ} {χ : DirichletCharacter ℂ q}
    {p : ℕ} (hp : p.Prime) (r : ℕ) :
    heckeOpChi q k χ (p ^ (r + 2)) =
      heckeOpChi q k χ p * heckeOpChi q k χ (p ^ (r + 1)) -
        (χ (p : ZMod q) * (p : ℂ) ^ (k - 1)) • heckeOpChi q k χ (p ^ r) := by
  rw [heckeOpChi_prime_pow hp (r + 2), heckeOpChi_prime hp, heckeOpChi_prime_pow hp (r + 1),
    heckeOpChi_prime_pow hp r]
  rfl

/-- **Coprime Multiplicativity of Hecke Operators:**
`T_{m * n} = T_m ∘ T_n` whenever `Nat.Coprime m n`. -/
theorem heckeOpChi_mul_coprime {q : ℕ} [NeZero q] {k : ℤ} {χ : DirichletCharacter ℂ q}
    {m n : ℕ} (hcop : Nat.Coprime m n) :
    heckeOpChi q k χ (m * n) = heckeOpChi q k χ m * heckeOpChi q k χ n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  have hdisj : Disjoint m.primeFactors n.primeFactors := hcop.disjoint_primeFactors
  have hunion : (m * n).primeFactors = m.primeFactors ∪ n.primeFactors :=
    Nat.primeFactors_mul hm hn
  unfold heckeOpChi
  simp only [hmn, hm, hn, ↓reduceIte]
  have hcomm : ∀ x ∈ m.primeFactors ∪ n.primeFactors, ∀ y ∈ m.primeFactors ∪ n.primeFactors,
      x ≠ y → Commute
        (if hp : x.Prime then heckePrimePowOpChi q k χ x hp ((m * n).factorization x) else 1)
        (if hp : y.Prime then heckePrimePowOpChi q k χ y hp ((m * n).factorization y) else 1) := by
    intro x _ y _ _
    by_cases hx : x.Prime <;> by_cases hy : y.Prime <;>
      simp only [hx, hy, ↓reduceDIte]
    · exact heckePrimePowOpChi_comm hx hy _ _
    · exact Commute.one_right _
    · exact Commute.one_left _
    · exact Commute.one_right _
  calc (m * n).primeFactors.noncommProd _ _
      = (m.primeFactors ∪ n.primeFactors).noncommProd
          (fun p => if hp : p.Prime then heckePrimePowOpChi q k χ p hp ((m * n).factorization p) else 1)
          hcomm := Finset.noncommProd_congr hunion (fun _ _ => rfl) _
    _ = m.primeFactors.noncommProd
          (fun p => if hp : p.Prime then heckePrimePowOpChi q k χ p hp ((m * n).factorization p) else 1)
          (fun x hx y hy hxy => hcomm x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy) hxy) *
        n.primeFactors.noncommProd
          (fun p => if hp : p.Prime then heckePrimePowOpChi q k χ p hp ((m * n).factorization p) else 1)
          (fun x hx y hy hxy => hcomm x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy) hxy) :=
          Finset.noncommProd_union_of_disjoint hdisj _ hcomm
    _ = m.primeFactors.noncommProd
          (fun p => if hp : p.Prime then heckePrimePowOpChi q k χ p hp (m.factorization p) else 1) _ *
        n.primeFactors.noncommProd
          (fun p => if hp : p.Prime then heckePrimePowOpChi q k χ p hp (n.factorization p) else 1) _ := by
        congr 1
        · refine Finset.noncommProd_congr rfl (fun p hp => ?_) _
          have hpn : n.factorization p = 0 :=
            Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj hp)
          rw [Nat.factorization_mul hm hn, Finsupp.add_apply, hpn, add_zero]
        · refine Finset.noncommProd_congr rfl (fun p hp => ?_) _
          have hpm : m.factorization p = 0 :=
            Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj hp)
          rw [Nat.factorization_mul hm hn, Finsupp.add_apply, hpm, zero_add]

/-- **Full Commutativity of the Hecke Algebra:** `T_m ∘ T_n = T_n ∘ T_m` for ALL `m, n : ℕ`. -/
theorem heckeOpChi_comm {q : ℕ} [NeZero q] {k : ℤ} {χ : DirichletCharacter ℂ q} (m n : ℕ) :
    Commute (heckeOpChi q k χ m) (heckeOpChi q k χ n) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [Commute, SemiconjBy]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Commute, SemiconjBy]
  have h1 : ∀ {p : ℕ} (hp : p.Prime) (r : ℕ),
      Commute (heckePrimePowOpChi q k χ p hp r) (heckeOpChi q k χ n) := by
    intro p hp r
    unfold heckeOpChi
    simp only [hn, ↓reduceIte]
    refine Finset.noncommProd_induction (p := fun T => Commute (heckePrimePowOpChi q k χ p hp r) T)
      _ _ _ (fun _ _ ha hb => ha.mul_right hb) (Commute.one_right _) fun q' _ => ?_
    by_cases hq' : q'.Prime <;> simp only [hq', ↓reduceDIte]
    · exact heckePrimePowOpChi_comm hp hq' _ _
    · exact Commute.one_right _
  unfold heckeOpChi
  simp only [hm, ↓reduceIte]
  refine Finset.noncommProd_induction (p := fun T => Commute T (heckeOpChi q k χ n))
    _ _ _ (fun _ _ ha hb => ha.mul_left hb) (Commute.one_left _) fun p _ => ?_
  by_cases hp : p.Prime <;> simp only [hp, ↓reduceDIte]
  · exact h1 hp _
  · exact Commute.one_left _

/-- General Hecke operator `T_n` on `CuspForm (Gamma0 q) k`. -/
noncomputable def heckeOpGamma0 (q : ℕ) [NeZero q] (k : ℤ) (n : ℕ) :
    Module.End ℂ (CuspForm (Gamma0 q) k) :=
  (gamma0EquivNebentypusOne q k).symm.toLinearMap.comp
    ((heckeOpChi q k 1 n).comp (gamma0EquivNebentypusOne q k).toLinearMap)

lemma heckeOpGamma0_prime {q : ℕ} [NeZero q] {k : ℤ} {p : ℕ} (hp : p.Prime) :
    heckeOpGamma0 q k p = heckePrimeOpGamma0 q k p hp := by
  unfold heckeOpGamma0 heckePrimeOpGamma0
  rw [heckeOpChi_prime hp]

theorem heckeOpGamma0_mul_coprime {q : ℕ} [NeZero q] {k : ℤ} {m n : ℕ} (hcop : Nat.Coprime m n) :
    heckeOpGamma0 q k (m * n) = heckeOpGamma0 q k m * heckeOpGamma0 q k n := by
  apply LinearMap.ext; intro f
  simp [heckeOpGamma0, heckeOpChi_mul_coprime hcop]

theorem heckeOpGamma0_prime_pow_succ {q : ℕ} [NeZero q] {k : ℤ} {p : ℕ} (hp : p.Prime) (r : ℕ) :
    heckeOpGamma0 q k (p ^ (r + 2)) =
      heckeOpGamma0 q k p * heckeOpGamma0 q k (p ^ (r + 1)) -
        ((1 : DirichletCharacter ℂ q) (p : ZMod q) * (p : ℂ) ^ (k - 1)) •
          heckeOpGamma0 q k (p ^ r) := by
  apply LinearMap.ext; intro f
  simp [heckeOpGamma0, heckeOpChi_prime_pow_succ hp r]

theorem heckeOpGamma0_comm {q : ℕ} [NeZero q] {k : ℤ} (m n : ℕ) :
    Commute (heckeOpGamma0 q k m) (heckeOpGamma0 q k n) := by
  apply LinearMap.ext; intro f
  have hc := congrArg (fun T => T (gamma0EquivNebentypusOne q k f))
    (heckeOpChi_comm (q := q) (k := k) (χ := 1) m n)
  simpa [heckeOpGamma0] using congrArg (gamma0EquivNebentypusOne q k).symm hc

/-! ## 3. First Fourier Coefficient `a_1(T_n f) = a_n(f)` and Coprime Coefficient Formula -/

/-- **Closed `q`-Expansion Formula for `T_{p^r}` (all `n : ℕ`):**
`a_n(T_{p^r} f) = ∑_{j ≤ r, p^j ∣ n} (χ(p) p^(k-1))^j a_{p^(r-j) * (n / p^j)}(f)`. -/
theorem coeff_heckePrimePowOpChi {q : ℕ} [NeZero q] {k : ℤ} {χ : DirichletCharacter ℂ q}
    {p : ℕ} (hp : p.Prime) (r : ℕ) (f : nebentypusSubmodule q k χ) (n : ℕ) :
    RamanujanPeterssonNebentypus.coeff (heckePrimePowOpChi q k χ p hp r f).1 n =
      ∑ j ∈ Finset.range (r + 1),
        if p ^ j ∣ n then
          (χ (p : ZMod q) * (p : ℂ) ^ (k - 1)) ^ j *
            RamanujanPeterssonNebentypus.coeff f.1 (p ^ (r - j) * (n / p ^ j))
        else 0 := by
  induction r using Nat.strong_induction_on generalizing n with
  | ind r ih =>
    match r with
    | 0 => simp [heckePrimePowOpChi]
    | 1 =>
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [heckePrimePowOpChi, coeff_heckePrimeOpChi hp]
    | s + 2 =>
      set c : ℂ := χ (p : ZMod q) * (p : ℂ) ^ (k - 1)
      have hsub : RamanujanPeterssonNebentypus.coeff (heckePrimePowOpChi q k χ p hp (s + 2) f).1 n =
          RamanujanPeterssonNebentypus.coeff
            (heckePrimeOpChi q k χ p hp (heckePrimePowOpChi q k χ p hp (s + 1) f)).1 n -
          c * RamanujanPeterssonNebentypus.coeff (heckePrimePowOpChi q k χ p hp s f).1 n := by
        let g₁ : CuspForm (Gamma1 q) k :=
          (heckePrimeOpChi q k χ p hp (heckePrimePowOpChi q k χ p hp (s + 1) f)).1
        let g₂ : CuspForm (Gamma1 q) k := (heckePrimePowOpChi q k χ p hp s f).1
        have hdef : (heckePrimePowOpChi q k χ p hp (s + 2) f).1 = g₁ - c • g₂ := rfl
        rw [hdef]
        unfold RamanujanPeterssonNebentypus.coeff
        rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos (one_mem_strictPeriods_gamma1 q),
          FunLike.coe_smul, ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_gamma1 q),
          map_sub, PowerSeries.coeff_smul, smul_eq_mul]
      rw [hsub, coeff_heckePrimeOpChi hp, ih (s + 1) (by omega) (p * n), ih s (by omega) n]
      -- First sum splits into `j = 0` plus `j = i + 1` (`i ∈ range (s + 1)`), which cancels `c * T_{p^s}`!
      have hfirst : (∑ j ∈ Finset.range (s + 2),
          if p ^ j ∣ p * n then c ^ j * RamanujanPeterssonNebentypus.coeff f.1 (p ^ (s + 1 - j) * ((p * n) / p ^ j))
          else 0) =
          RamanujanPeterssonNebentypus.coeff f.1 (p ^ (s + 2) * n) +
          c * ∑ i ∈ Finset.range (s + 1),
            if p ^ i ∣ n then c ^ i * RamanujanPeterssonNebentypus.coeff f.1 (p ^ (s - i) * (n / p ^ i))
            else 0 := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, one_dvd, ↓reduceIte, one_mul, Nat.sub_zero, Nat.div_one]
        rw [add_comm]
        congr 1
        · congr 1; ring
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hdvd_iff : p ^ (i + 1) ∣ p * n ↔ p ^ i ∣ n := by
            rw [pow_succ', mul_dvd_mul_iff_left hp.ne_zero]
          by_cases hi : p ^ i ∣ n
          · simp only [hdvd_iff.mpr hi, hi, ↓reduceIte]
            have hdiv : (p * n) / p ^ (i + 1) = n / p ^ i := by
              rw [pow_succ', Nat.mul_div_mul_left _ _ hp.pos]
            rw [hdiv, pow_succ', mul_assoc]
            have hexp : s + 1 - (i + 1) = s - i := by omega
            rw [hexp]
          · simp only [mt hdvd_iff.mp hi, hi, ↓reduceIte, mul_zero]
      rw [hfirst]
      -- Now the `c * ∑_{i ≤ s}` cancels identically! What remains is `a_{p^{s+2} n} + 1_{p∣n} c a_{n/p}(T_{p^{s+1}} f)`.
      have hcancel : RamanujanPeterssonNebentypus.coeff f.1 (p ^ (s + 2) * n) +
          c * (∑ i ∈ Finset.range (s + 1),
            if p ^ i ∣ n then c ^ i * RamanujanPeterssonNebentypus.coeff f.1 (p ^ (s - i) * (n / p ^ i))
            else 0) +
          (if p ∣ n then c * RamanujanPeterssonNebentypus.coeff (heckePrimePowOpChi q k χ p hp (s + 1) f).1 (n / p)
            else 0) -
          c * (∑ i ∈ Finset.range (s + 1),
            if p ^ i ∣ n then c ^ i * RamanujanPeterssonNebentypus.coeff f.1 (p ^ (s - i) * (n / p ^ i))
            else 0) =
          RamanujanPeterssonNebentypus.coeff f.1 (p ^ (s + 2) * n) +
          (if p ∣ n then c * RamanujanPeterssonNebentypus.coeff (heckePrimePowOpChi q k χ p hp (s + 1) f).1 (n / p)
            else 0) := by ring
      rw [hcancel]
      -- Match with RHS `∑_{j ∈ range (s + 3)}` split as `j = 0` + `j = i + 1`!
      rw [Finset.sum_range_succ', add_comm]
      simp only [pow_zero, one_dvd, ↓reduceIte, one_mul, Nat.sub_zero, Nat.div_one]
      congr 1
      by_cases hpn : p ∣ n
      · simp only [hpn, ↓reduceIte]
        rw [ih (s + 1) (by omega) (n / p), Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hdvd_iff : p ^ (i + 1) ∣ n ↔ p ^ i ∣ n / p := by
          obtain ⟨m, rfl⟩ := hpn
          rw [Nat.mul_div_cancel_left _ hp.pos, pow_succ', mul_dvd_mul_iff_left hp.ne_zero]
        by_cases hi : p ^ i ∣ n / p
        · simp only [hi, hdvd_iff.mpr hi, ↓reduceIte]
          have hdiv : (n / p) / p ^ i = n / p ^ (i + 1) := by
            rw [Nat.div_div_eq_div_mul, pow_succ']
          have hexp : s + 2 - (i + 1) = s + 1 - i := by omega
          rw [hdiv, hexp, pow_succ', mul_assoc]
          dsimp only [c]; ring
        · simp only [hi, mt hdvd_iff.mp hi, ↓reduceIte, mul_zero]
      · simp only [hpn, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun i _ => ?_
        have hndvd : ¬ p ^ (i + 1) ∣ n := fun h => hpn (dvd_trans (dvd_pow_self p (Nat.succ_ne_zero i)) h)
        simp [hndvd]

/-- **Coprime Coefficient Shift:** For `Nat.Coprime m n` (`m ≥ 1`), `a_n(T_m f) = a_{m * n}(f)`. -/
theorem coeff_heckeOpChi_of_coprime {q : ℕ} [NeZero q] {k : ℤ} {χ : DirichletCharacter ℂ q}
    {m n : ℕ} (hm : m ≠ 0) (hcop : Nat.Coprime m n) (f : nebentypusSubmodule q k χ) :
    RamanujanPeterssonNebentypus.coeff (heckeOpChi q k χ m f).1 n =
      RamanujanPeterssonNebentypus.coeff f.1 (m * n) := by
  induction m using Nat.recOnPosPrimePosCoprime generalizing n f with
  | zero => exact absurd rfl hm
  | one => simp
  | prime_pow p r hp hr =>
    rw [heckeOpChi_prime_pow hp r, coeff_heckePrimePowOpChi hp r f n]
    rw [Finset.sum_range_succ']
    have hzero : ∑ i ∈ Finset.range r,
        (if p ^ (i + 1) ∣ n then
          (χ (p : ZMod q) * (p : ℂ) ^ (k - 1)) ^ (i + 1) *
            RamanujanPeterssonNebentypus.coeff f.1 (p ^ (r - (i + 1)) * (n / p ^ (i + 1)))
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hpn : ¬ p ∣ n := by
        have hcp : Nat.Coprime p n := hcop.coprime_dvd_left (dvd_pow_self p hr.ne')
        exact hp.coprime_iff_not_dvd.mp hcp
      have hndvd : ¬ p ^ (i + 1) ∣ n := fun h => hpn (dvd_trans (dvd_pow_self p (Nat.succ_ne_zero i)) h)
      simp [hndvd]
    rw [hzero]
    simp
  | coprime a b ha hb hcab iha ihb =>
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    rw [heckeOpChi_mul_coprime hcab, mul_apply_eq_comp,
      iha ha0 (hcop.coprime_dvd_left (dvd_mul_right a b)),
      ihb hb0 (Nat.Coprime.mul_right hcab.symm (hcop.coprime_dvd_left (dvd_mul_left b a))),
      mul_left_comm, mul_assoc]

/-- `a_1(T_m f) = a_m(f)` for every `m ≥ 1`. -/
theorem coeff_one_heckeOpChi {q : ℕ} [NeZero q] {k : ℤ} {χ : DirichletCharacter ℂ q}
    {m : ℕ} (hm : m ≠ 0) (f : nebentypusSubmodule q k χ) :
    RamanujanPeterssonNebentypus.coeff (heckeOpChi q k χ m f).1 1 =
      RamanujanPeterssonNebentypus.coeff f.1 m := by
  simpa using coeff_heckeOpChi_of_coprime hm (Nat.coprime_one_right m) f

/-- Concrete non-vacuity witness: `T₆ = T₂ ∘ T₃` and `a₁(T₂ Δ) = a₂(Δ)` on `S₁₂(Γ₀(1))`. -/
example :
    heckeOpGamma0 1 12 6 = heckeOpGamma0 1 12 2 * heckeOpGamma0 1 12 3 ∧
      RamanujanPeterssonNebentypus.coeff
          (heckeOpChi 1 12 1 2 (gamma0EquivNebentypusOne 1 12
            FormalMath.ModularForms.discriminantGamma0)).1 1 =
        RamanujanPeterssonNebentypus.coeff
          (gamma0EquivNebentypusOne 1 12
            FormalMath.ModularForms.discriminantGamma0).1 2 :=
  ⟨heckeOpGamma0_mul_coprime (by decide : Nat.Coprime 2 3),
    coeff_one_heckeOpChi (by decide : 2 ≠ 0) _⟩

end Foundations.LibGL2
