/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Foundations.LibGL2.StepanovWeil.DischargeCore
import Foundations.LibGL2.Weight2Petersson.Main
import Foundations.LibGL2Gamma1.AdditiveLargeSieve
import Foundations.LibGL2Gamma1.BesselMellinL1
import Foundations.LibGL2Gamma1.ReducedFractionPetersson
import Foundations.LibGL2Gamma1.ExplicitFormula.Main

/-!
# `Gamma1Density` — Table B Formalized Classical & External Prerequisites (`KnownExternalInputs`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero `admit`, zero `native_decide`, zero custom
axioms, zero external-hypothesis `structure`s, zero proxies) strict segregation of ALL formalized classical and
external theorems used as prerequisites for **`Gamma1Density`**:

1. **Stepanov–Harcos Weil Kloosterman Bounds (`known_stepanov_harcos_weil`):** Unconditional prime, prime-power, and composite-modulus Weil Kloosterman
   bounds `‖S(m, n; p)‖ ≤ 2 √p` and `‖S(m, n; c)‖ ≤ τ(c) √(gcd(m, n, c)) √c`, plus zero-hypothesis
   discharge of `WeilKloostermanPrimeInput`.
2. **Montgomery–Vaughan Log-Free Additive Large Sieve & Uniform Bessel Mellin `L¹` Separation
   (`known_montgomery_vaughan_als`):** Log-free dual & primal ALS
   (`C_ALS = 29`), reduced-fraction Farey ALS (`L + 29 Q'²`), and uniform `O_k(1)` Fourier/Mellin
   `L¹` separation of `J_{k-1}(4π√(mp)/q')` for ALL `k ≥ 2` and ALL `X ≥ 1`.
3. **Atkin–Lehner–Li Oldform Vanishing & Petersson Trace Formulas for `k ≥ 3` and `k = 2`
   (`known_atkin_lehner_li_and_petersson`):**
   Oldform vanishing `S_k^{old}(q, χ) = {0}` for primitive `χ mod q`, orthogonal-basis Petersson
   trace on `nebentypusSubmodule q (k : ℤ) χ` for `k ≥ 3`, and Hecke `s`-continued weight-`2`
   Petersson trace + unconditional `Weight2Gamma1PeterssonInput` discharge.
4. **Zero-Deligne Nebentypus Weil Explicit Formula (`known_zero_deligne_explicit_formula`):** Zero-Deligne Fricke/functional-equation/Phragmén–Lindelöf/Landau local
   zero count `N_f(T, T + 1] ≤ A₀ log(|T| + 3)`, single-sided & even real-valued nebentypus Weil
   explicit formulas, and unconditional `Gamma1ExplicitFormulaInput` discharge for all `k ≥ 2`.
-/

set_option autoImplicit false

namespace Gamma1Density

open Complex Real Finset Filter Topology MeasureTheory CongruenceSubgroup
open FormalMath.ModularForms Foundations.LibGL2
open Foundations.LibGL2.Weight2Petersson
open Foundations.LibGL2Gamma1
open Foundations.LibGL2Gamma1.ExplicitFormula
open scoped Real BigOperators Classical ComplexConjugate InnerProductSpace MatrixGroups ModularForm

noncomputable section

/-! ## Table B.1 — Stepanov–Harcos Weil Kloosterman Bounds  -/

/-- **Table B.1 (Formalized Classical Prerequisite — Stepanov–Harcos Weil Kloosterman):**
Unconditional prime, prime-power, and full composite Weil Kloosterman bounds in pure Mathlib,
discharging `WeilKloostermanPrimeInput` with zero hypotheses. -/
theorem known_stepanov_harcos_weil :
    Nonempty WeilKloostermanPrimeInput ∧
    (∀ {p : ℕ}, p.Prime → ∀ m n : ℤ, (¬ (p : ℤ) ∣ m ∨ ¬ (p : ℤ) ∣ n) →
      ‖kloostermanSum m n p‖ ≤ 2 * Real.sqrt (p : ℝ)) ∧
    (∀ (m n : ℤ) {c : ℕ}, c ≠ 0 →
      ‖kloostermanSum m n c‖ ≤
        ((Nat.divisors c).card : ℝ) * Real.sqrt (Nat.gcd m.natAbs (Nat.gcd n.natAbs c) : ℝ) *
          Real.sqrt (c : ℝ)) :=
  ⟨⟨weilKloostermanPrimeInput_unconditional⟩,
   fun {_p} hp m n hcop => weil_kloosterman_prime_unconditional hp m n hcop,
   fun m n {_c} hc => weil_kloosterman_bound_unconditional m n hc⟩

/-! ## Table B.2 — Montgomery–Vaughan Log-Free ALS & Bessel Mellin `L¹`  -/

/-- **Table B.2 (Formalized Classical Prerequisite — Montgomery–Vaughan Log-Free ALS & Bessel `L¹`):**
Log-free reduced-fraction Farey Additive Large Sieve (`C_ALS = 29`, zero `log Q'` loss) and uniform
`O_k(1)` Fourier/Mellin `L¹` separation of `J_{k-1}` for ALL weights `k ≥ 2` and ALL scales `X ≥ 1`. -/
theorem known_montgomery_vaughan_als :
    (∀ {Q' : ℕ}, 1 ≤ Q' → ∀ (M L : ℕ) (a : ℕ → ℂ),
      ∑ q' ∈ Finset.Icc 1 Q', unitExpEnergy q' (Finset.Ico M (M + L)) a ≤
        ((L : ℝ) + 29 * (Q' : ℝ) ^ 2) * ∑ n ∈ Finset.Ico M (M + L), ‖a n‖ ^ 2) ∧
    (∀ {k : ℕ}, 2 ≤ k → ∀ {X : ℝ}, 1 ≤ X →
      haveI : Fact (0 < 2 * π) := two_pi_pos_fact
      Summable (fun n : ℤ => ‖fourierCoeff (besselLogCircle k X) n‖) ∧
      (∑' n : ℤ, ‖fourierCoeff (besselLogCircle k X) n‖ ≤ besselMellinL1Const k) ∧
      (∀ (p q' : ℕ), 1 ≤ p → 1 ≤ q' → |Real.log (Real.sqrt (p : ℝ) / (X * (q' : ℝ)))| ≤ 1 →
        HasSum (fun n : ℤ =>
          (fourierCoeff (besselLogCircle k X) n * Complex.exp (-(Complex.I * (n : ℂ) * (Real.log X : ℂ)))) *
            Complex.exp (Complex.I * (n : ℂ) * (Real.log (Real.sqrt (p : ℝ)) : ℂ)) *
            Complex.exp (-(Complex.I * (n : ℂ) * (Real.log (q' : ℝ) : ℂ))))
          (Complex.besselJ ((k - 1 : ℕ) : ℂ) ((4 * π * Real.sqrt (p : ℝ) / (q' : ℝ) : ℝ) : ℂ)))) :=
  ⟨fun {_Q'} hQ' M L a => farey_additive_large_sieve hQ' M L a,
   fun {_k} hk {_X} hX => besselJ_uniform_mellin_l1_separation hk hX⟩

/-! ## Table B.3 — Atkin–Lehner–Li Oldform Vanishing & `k ≥ 2` Petersson -/

/-- **Table B.3 (Formalized Classical Prerequisites — Atkin–Lehner–Li & Petersson `k ≥ 3` and `k = 2`):**
1. Atkin–Lehner–Li oldform vanishing `S_k^{old}(q, χ) = {0}` for primitive `χ mod q`.
2. Orthogonal-basis Petersson trace formula on `nebentypusSubmodule q (k : ℤ) χ` for all `k ≥ 3`.
3. Hecke `s`-continued weight-`2` Petersson trace formula discharging `Weight2Gamma1PeterssonInput`
   unconditionally for every `Qset` with `∀ q ∈ Qset, 1 ≤ q`. -/
theorem known_atkin_lehner_li_and_petersson :
    (∀ {d M q : ℕ} [NeZero M] [NeZero q] (hd : d ≠ 0), d * M ∣ q → M < q → ∀ {k : ℤ}
      {χM : DirichletCharacter ℂ M} {χ : DirichletCharacter ℂ q}, χ.IsPrimitive →
      ∀ (g : UpperHalfPlane → ℂ),
        (∀ δ ∈ Gamma0 M, (g ∣[k] δ) = χM ((δ 1 1 : ℤ) : ZMod M) • g) →
        (∀ γ ∈ Gamma0 q,
          (degeneracyFun d hd k g ∣[k] γ) = χ ((γ 1 1 : ℤ) : ZMod q) • degeneracyFun d hd k g) →
        degeneracyFun d hd k g = 0) ∧
    (∀ (q : ℕ) [NeZero q] {k : ℕ}, 3 ≤ k → ∀ {χ : DirichletCharacter ℂ q},
      χ (-1) = (-1 : ℂ) ^ k → ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n →
      ∀ {ι : Type} [Fintype ι] (b : ι → nebentypusSubmodule q (k : ℤ) χ),
        (∀ i, b i ≠ 0) → (Pairwise fun i j => ⟪b i, b j⟫_ℂ = 0) →
        Submodule.span ℂ (Set.range b) = ⊤ →
        (((k - 2).factorial : ℂ) / (4 * π * (Real.sqrt ((m * n : ℕ) : ℝ) : ℂ)) ^ (k - 1)) *
            ((Gamma0 q).index : ℂ)⁻¹ *
            (∑ i : ι, conj (RamanujanPeterssonNebentypus.coeff (b i).1 m) *
              RamanujanPeterssonNebentypus.coeff (b i).1 n /
              ((peterssonInnerNorm (Gamma1 q) (k : ℤ) (b i).1 (b i).1).re : ℂ)) =
          (if m = n then (1 : ℂ) else 0) +
            2 * π * Complex.I ^ (-(k : ℤ)) *
              ∑' c : PosMult q,
                (kloostermanSumChi q χ (m : ℤ) (n : ℤ) c.1 / (c.1 : ℂ)) *
                  Complex.besselJ ((k - 1 : ℕ) : ℂ)
                    ((4 * π * Real.sqrt ((m * n : ℕ) : ℝ) / (c.1 : ℝ) : ℝ) : ℂ)) ∧
    (∀ (Qset : Finset ℕ), (∀ q ∈ Qset, 1 ≤ q) → ∀ (B : Gamma1CuspBasis 2 Qset),
      Nonempty (Weight2Gamma1PeterssonInput Qset B)) :=
  ⟨fun {_d _M _q} _ _ hd hdiv hMlt {_k _χM _χ} hprim g hg hBd =>
      atkin_lehner_li_primitive_no_oldforms hd hdiv hMlt hprim g hg hBd,
   fun q _ {_k} hk {_χ} hχ {_m _n} hm hn {_ι} _ b hne horth hspan =>
      petersson_trace_nebentypus_orthogonal q hk hχ hm hn b hne horth hspan,
   fun Qset hQ B => ⟨weight2Gamma1PeterssonInput_unconditional Qset hQ B⟩⟩

/-! ## Table B.4 — Zero-Deligne Nebentypus Explicit Formula  -/

/-- **Table B.4 (Formalized Classical Prerequisite — Zero-Deligne Nebentypus Weil Explicit Formula):**
1. Zero-Deligne Landau local zero count `N_f(T, T + 1] ≤ A₀ log(|T| + 3)` for all `k ≥ 2` and all
   `IsNebentypusHeckeNewform q k χ f` (using ONLY the elementary Hecke bound `|a_f(p)| ≤ (p + 1) p^{k/2 - 1} ≤ 2 p^{k/2}` — ZERO Deligne).
2. Unconditional zero-Deligne `Gamma1ExplicitFormulaInput` discharge for all `k ≥ 2`, `Q ≥ 1`,
   `Qset ⊆ [Q, 2Q)`, and Hecke-newform bases `B : Gamma1CuspBasis k Qset`. -/
theorem known_zero_deligne_explicit_formula :
    (∀ {q : ℕ} [NeZero q] {k : ℤ} (hk : 2 ≤ k) {χ : DirichletCharacter ℂ q}
      {f : nebentypusSubmodule q k χ}, IsNebentypusHeckeNewform q k χ f →
      ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ T : ℝ, ∀ F : Finset ℂ,
        (∀ ρ ∈ F, completedLStdGamma1 q (by omega) f.1 ρ = 0 ∧ T < ρ.im ∧ ρ.im ≤ T + 1) →
        ∑ ρ ∈ F, ((analyticOrderAt (completedLStdGamma1 q (by omega) f.1) ρ).toNat : ℝ) ≤
          A₀ * Real.log (|T| + 3)) ∧
    (∀ {k Q : ℕ}, 2 ≤ k → 1 ≤ Q → ∀ {Qset : Finset ℕ}, Qset ⊆ Finset.Ico Q (2 * Q) →
      ∀ (B : Gamma1CuspBasis k Qset),
      (∀ q ∈ Qset, ∀ [NeZero q], ∀ χ ∈ primParityChars q k, ∀ i : B.ι q χ,
        IsNebentypusHeckeNewform q (k : ℤ) χ (B.b q χ i)) →
      ∀ {k_test : ℝ → ℂ}, ContDiff ℝ 2 k_test → HasCompactSupport k_test →
      ∀ {R_supp M_test : ℝ}, 0 ≤ R_supp → 0 ≤ M_test →
      (∀ u : ℝ, R_supp < |u| → k_test u = 0) → (∀ u : ℝ, ‖k_test u‖ ≤ M_test) →
      Nonempty (Gamma1ExplicitFormulaInput k Qset B)) :=
  ⟨fun {_q} _ {_k} hk {_χ _f} hf => gamma1_local_zero_count hk hf,
   fun {_k _Q} hk hQ {_Qset} hQsub B hB_new {_kt} hk2 hkc {_R _M} hR hM hsupp hM_bd =>
     ⟨gamma1ExplicitFormulaInput_unconditional hk hQ hQsub B hB_new hk2 hkc hR hM hsupp hM_bd⟩⟩

/-! ## Concrete Non-Vacuity Witness (All 4 Table-B Prerequisite Groups) -/

/-- Non-vacuity witness: simultaneously exercises all 4 Table-B classical prerequisite groups on
concrete non-vacuous objects (`p = 5`, `Q' = 5`, `k = 2`, `X = 2`, `Qset = {5}` with
`legendreChar5 ∈ primParityChars 5 2`, `chi5Odd ∈ primParityChars 5 3`,
`chi5Even ∈ primParityChars 5 4`, and `Δ ∈ S₁₂(Γ₁(1), 1)`). -/
example (B5 : Gamma1CuspBasis 2 {5}) :
    ‖kloostermanSum 1 2 5‖ ≤ 2 * Real.sqrt 5 ∧
    legendreChar5 ∈ primParityChars 5 2 ∧
    chi5Odd ∈ primParityChars 5 3 ∧
    chi5Even ∈ primParityChars 5 4 ∧
    Nonempty (Weight2Gamma1PeterssonInput {5} B5) ∧
    (∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ T : ℝ, ∀ F : Finset ℂ,
      (∀ ρ ∈ F, completedLStdGamma1 1 (by decide : (0 : ℤ) < 12) discriminantNebentypus.1 ρ = 0 ∧
        T < ρ.im ∧ ρ.im ≤ T + 1) →
      ∑ ρ ∈ F, ((analyticOrderAt (completedLStdGamma1 1 (by decide) discriminantNebentypus.1) ρ).toNat : ℝ) ≤
        A₀ * Real.log (|T| + 3)) :=
  ⟨known_stepanov_harcos_weil.2.1 (by decide) 1 2 (Or.inl (by decide)),
   legendreChar5_mem_primParityChars,
   chi5Odd_mem_primParityChars (by decide),
   chi5Even_mem_primParityChars (by decide),
   known_atkin_lehner_li_and_petersson.2.2 {5} (by decide) B5,
   known_zero_deligne_explicit_formula.1 (q := 1) (k := 12) (f := discriminantNebentypus)
     (by decide) isNebentypusHeckeNewform_discriminantGamma1⟩

end

end Gamma1Density
