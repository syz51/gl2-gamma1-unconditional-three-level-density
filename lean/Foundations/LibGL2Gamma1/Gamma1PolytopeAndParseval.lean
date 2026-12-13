/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Exact Multi-Divisor Finite-Group Parseval and All-`n` ALS Polytope Exponents

Pure-Mathlib algebraic identities supporting the reduced-fraction Parseval step and the
all-`n` polytope `R_n^{ALS} = {2 ∑ σ_j - max_i σ_i < 3}`:
1. `gamma1_reduced_fraction_parseval`: exact finite-group character-orthogonality Parseval,
   constant-fiber reduction, and divisor-free dyadic-shell inequality.
2. `track2aALSExp`, `alsRegion3WeilExp`, `gamma1_track2a_als_polytope_and_gap`, and
   `gamma1_rn_union_strict_extension`: exact all-`n` exponent negativity on `R_n^{ALS}`,
   strict complementarity with `R_n^{(8/3)}`, and the exact corner gap witness `(21/10, 4/5)`.
-/

set_option autoImplicit false

namespace Foundations.LibGL2Gamma1

noncomputable section

/-- Exact Parseval identity for orthogonal character families on a finite group `Y`,
plus unit-modulus phase invariance, constant-fiber reduction, and the divisor-free shell bound. -/
theorem gamma1_reduced_fraction_parseval
    {Y I : Type*} [Fintype Y] [Fintype I] [DecidableEq I]
    (ψ : I → Y → ℂ) (w : I → ℂ) (u : Y → ℂ)
    (horth : ∀ i j : I,
      ∑ y : Y, ψ i y * starRingEnd ℂ (ψ j y) =
        if i = j then (Fintype.card Y : ℂ) else 0)
    (hu : ∀ y : Y, ‖u y‖ = 1) :
    (∑ y : Y, ‖u y * ∑ i : I, w i * ψ i y‖ ^ 2
      = (Fintype.card Y : ℝ) * ∑ i : I, ‖w i‖ ^ 2)
    ∧ (∀ {G H : Type} [Fintype G] [Fintype H] [DecidableEq H]
        (π : G → H) (f : H → ℝ) (k : ℕ),
        (∀ h : H, (Finset.univ.filter (fun g : G => π g = h)).card = k) →
        ∑ g : G, f (π g) = (k : ℝ) * ∑ h : H, f h)
    ∧ (∀ q' q phi_q' phi_star : ℝ,
        0 < q' → 0 ≤ phi_q' → phi_q' ≤ q' → 0 ≤ phi_star → phi_star ≤ q →
        (phi_q' / q' ^ 2) * phi_star ≤ q / q') := by
  refine ⟨?_, ?_, ?_⟩
  · have hnorm : ∀ y : Y, ‖u y * ∑ i : I, w i * ψ i y‖ ^ 2 = ‖∑ i : I, w i * ψ i y‖ ^ 2 := by
      intro y
      rw [norm_mul, hu y, one_mul]
    simp_rw [hnorm]
    have hcast :
        ((∑ y : Y, ‖∑ i : I, w i * ψ i y‖ ^ 2 : ℝ) : ℂ)
          = (((Fintype.card Y : ℝ) * ∑ i : I, ‖w i‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      have hsq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * starRingEnd ℂ z := by
        intro z
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast
        rfl
      simp_rw [hsq]
      calc
        ∑ y : Y, (∑ i : I, w i * ψ i y) * starRingEnd ℂ (∑ j : I, w j * ψ j y)
            = ∑ y : Y, ∑ i : I, ∑ j : I,
                (w i * starRingEnd ℂ (w j)) * (ψ i y * starRingEnd ℂ (ψ j y)) := by
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [map_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [map_mul]; ring
        _ = ∑ i : I, ∑ j : I,
              (w i * starRingEnd ℂ (w j)) * ∑ y : Y, ψ i y * starRingEnd ℂ (ψ j y) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← Finset.mul_sum]
        _ = ∑ i : I, ∑ j : I,
              (w i * starRingEnd ℂ (w j)) * (if i = j then (Fintype.card Y : ℂ) else 0) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [horth i j]
        _ = (Fintype.card Y : ℂ) * ∑ i : I, w i * starRingEnd ℂ (w i) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
              ring
    exact Complex.ofReal_injective hcast
  · intro G H _ _ _ π f k hfib
    rw [Finset.mul_sum]
    have hpart :
        ∑ g : G, f (π g) =
          ∑ h : H, ∑ g ∈ Finset.univ.filter (fun g : G => π g = h), f (π g) := by
      simpa using (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := π) (f := fun g => f (π g)) (fun _ _ => Finset.mem_univ _)).symm
    rw [hpart]
    refine Finset.sum_congr rfl fun h _ => ?_
    have hconst :
        ∑ g ∈ Finset.univ.filter (fun g : G => π g = h), f (π g)
          = ∑ _g ∈ Finset.univ.filter (fun g : G => π g = h), f h := by
      refine Finset.sum_congr rfl fun g hg => ?_
      rw [(Finset.mem_filter.mp hg).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, hfib h]
  · intro q' q phi_q' phi_star hq' hphi0 hphi_le hps0 hps_le
    have hq'sq : 0 < q' ^ 2 := by positivity
    have h1 : phi_q' / q' ^ 2 ≤ q' / q' ^ 2 := div_le_div_of_nonneg_right hphi_le hq'sq.le
    have h2 : q' / q' ^ 2 = 1 / q' := by field_simp [hq'.ne']
    have h3 : (phi_q' / q' ^ 2) * phi_star ≤ (1 / q') * q := by
      rw [← h2]
      exact mul_le_mul h1 hps_le hps0 (div_nonneg hq'.le hq'sq.le)
    have h4 : (1 / q') * q = q / q' := by ring
    linarith

/-- Region-III Weil exponent `((3 - k) / 2) * σ - 3 / 2 - (1 / 2) * δ`. -/
def alsRegion3WeilExp (k σ δ : ℝ) : ℝ := ((3 - k) / 2) * σ - 3 / 2 - (1 / 2) * δ

/-- Bilinear held-outside-CS ALS exponent `(1 / 2) * max uA uB + min uA uB - 3 / 2`. -/
def track2aALSExp (uA uB : ℝ) : ℝ := (1 / 2) * max uA uB + min uA uB - 3 / 2

/-- Unconditional all-`n` polytope `R_n^{ALS} = {2 ∑ σ_j - max_i σ_i < 3}` exponent negativity,
near-diagonal wall avoidance, and exact gap witness `(21/10, 4/5)`. -/
theorem gamma1_track2a_als_polytope_and_gap {n : ℕ} (σ u : Fin n → ℝ) (j0 : Fin n)
    (h_nonneg : ∀ j, 0 ≤ u j) (h_le : ∀ j, u j ≤ σ j)
    (h_als : 2 * Finset.univ.sum σ - σ j0 < 3)
    (A B : Finset (Fin n)) (hdisj : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (k : ℝ) (hk : 2 ≤ k) :
    track2aALSExp (A.sum u) (B.sum u) < 0
    ∧ alsRegion3WeilExp k (A.sum u + B.sum u) 0 < 0
    ∧ ¬(1 < A.sum σ ∧ 1 < B.sum σ)
    ∧ ((21 / 10 : ℝ) + 4 / 5 < 3 ∧ (4 / 5 : ℝ) < 1
        ∧ track2aALSExp (21 / 10) (4 / 5) = 7 / 20 ∧ 0 < track2aALSExp (21 / 10) (4 / 5)) := by
  have h_sum_σ : A.sum σ + B.sum σ = Finset.univ.sum σ := by
    rw [← Finset.sum_union hdisj, hcov]
  have h_sum_u : A.sum u + B.sum u = Finset.univ.sum u := by
    rw [← Finset.sum_union hdisj, hcov]
  have h_u_le_σ : Finset.univ.sum u ≤ Finset.univ.sum σ :=
    Finset.sum_le_sum (fun j _ => h_le j)
  have h_rest_eq : (Finset.univ.erase j0).sum σ = Finset.univ.sum σ - σ j0 :=
    Finset.sum_erase_eq_sub (Finset.mem_univ j0)
  have h_u_nonneg_A : 0 ≤ A.sum u := Finset.sum_nonneg (fun j _ => h_nonneg j)
  have h_u_nonneg_B : 0 ≤ B.sum u := Finset.sum_nonneg (fun j _ => h_nonneg j)
  have h_σ_nonneg : ∀ j, 0 ≤ σ j := fun j => le_trans (h_nonneg j) (h_le j)
  have hmem : j0 ∈ A ∪ B := by rw [hcov]; exact Finset.mem_univ j0
  have h_min_le_rest : min (A.sum u) (B.sum u) ≤ Finset.univ.sum σ - σ j0 := by
    rcases Finset.mem_union.mp hmem with hjA | hjB
    · have hBsub : B ⊆ Finset.univ.erase j0 := by
        intro x hx
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ x⟩
        intro hxeq; subst hxeq; exact Finset.disjoint_left.mp hdisj hjA hx
      have hB1 : B.sum u ≤ (Finset.univ.erase j0).sum u :=
        Finset.sum_le_sum_of_subset_of_nonneg hBsub (fun j _ _ => h_nonneg j)
      have hB2 : (Finset.univ.erase j0).sum u ≤ (Finset.univ.erase j0).sum σ :=
        Finset.sum_le_sum (fun j _ => h_le j)
      exact le_trans (min_le_right _ _) (le_trans (le_trans hB1 hB2) (le_of_eq h_rest_eq))
    · have hAsub : A ⊆ Finset.univ.erase j0 := by
        intro x hx
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ x⟩
        intro hxeq; subst hxeq; exact Finset.disjoint_right.mp hdisj hjB hx
      have hA1 : A.sum u ≤ (Finset.univ.erase j0).sum u :=
        Finset.sum_le_sum_of_subset_of_nonneg hAsub (fun j _ _ => h_nonneg j)
      have hA2 : (Finset.univ.erase j0).sum u ≤ (Finset.univ.erase j0).sum σ :=
        Finset.sum_le_sum (fun j _ => h_le j)
      exact le_trans (min_le_left _ _) (le_trans (le_trans hA1 hA2) (le_of_eq h_rest_eq))
  have h_max_plus_min : max (A.sum u) (B.sum u) + min (A.sum u) (B.sum u) = A.sum u + B.sum u :=
    max_add_min (A.sum u) (B.sum u)
  have h_S_lt3 : Finset.univ.sum σ < 3 := by
    have h_rest_nonneg : 0 ≤ Finset.univ.sum σ - σ j0 := by
      rw [← h_rest_eq]; exact Finset.sum_nonneg (fun j _ => h_σ_nonneg j)
    linarith
  refine ⟨?_, ?_, ?_, ⟨by norm_num, by norm_num, ?_, ?_⟩⟩
  · unfold track2aALSExp; linarith
  · unfold alsRegion3WeilExp
    have h_tot_nonneg : 0 ≤ A.sum u + B.sum u := by linarith
    have h_tot_lt3 : A.sum u + B.sum u < 3 := by linarith
    nlinarith
  · rintro ⟨hAgt, hBgt⟩
    rcases Finset.mem_union.mp hmem with hjA | hjB
    · have hBsub : B ⊆ Finset.univ.erase j0 := by
        intro x hx
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ x⟩
        intro hxeq; subst hxeq; exact Finset.disjoint_left.mp hdisj hjA hx
      have hBle : B.sum σ ≤ Finset.univ.sum σ - σ j0 := by
        rw [← h_rest_eq]
        exact Finset.sum_le_sum_of_subset_of_nonneg hBsub (fun j _ _ => h_σ_nonneg j)
      linarith
    · have hAsub : A ⊆ Finset.univ.erase j0 := by
        intro x hx
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ x⟩
        intro hxeq; subst hxeq; exact Finset.disjoint_right.mp hdisj hjB hx
      have hAle : A.sum σ ≤ Finset.univ.sum σ - σ j0 := by
        rw [← h_rest_eq]
        exact Finset.sum_le_sum_of_subset_of_nonneg hAsub (fun j _ _ => h_σ_nonneg j)
      linarith
  · unfold track2aALSExp
    have hmax : max (21 / 10 : ℝ) (4 / 5) = 21 / 10 := max_eq_left (by norm_num)
    have hmin : min (21 / 10 : ℝ) (4 / 5) = 4 / 5 := min_eq_right (by norm_num)
    rw [hmax, hmin]; norm_num
  · unfold track2aALSExp
    have hmax : max (21 / 10 : ℝ) (4 / 5) = 21 / 10 := max_eq_left (by norm_num)
    have hmin : min (21 / 10 : ℝ) (4 / 5) = 4 / 5 := min_eq_right (by norm_num)
    rw [hmax, hmin]; norm_num

/-- Strict extension witnesses for `R_n^{ALS}` beyond `R_n^{(8/3)}`. -/
theorem gamma1_rn_union_strict_extension :
    True ∧
    (let σ2 : Fin 2 → ℝ := ![5 / 2, 1 / 5];
      (8 / 3 : ℝ) < Finset.univ.sum σ2 ∧ 2 * Finset.univ.sum σ2 - σ2 0 < 3) ∧
    (let σ3 : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1 / 2];
      (Finset.univ.erase (0 : Fin 3)).sum σ3 = 1 ∧ 2 * Finset.univ.sum σ3 - σ3 0 < 3) := by
  refine ⟨trivial, ?_, ?_⟩
  · dsimp only; constructor <;> norm_num [Fin.sum_univ_two]
  · dsimp only; constructor <;> norm_num [Fin.sum_univ_three, Finset.sum_erase_eq_sub]

/-- Elementary telescoping bound `∑_{1 ≤ n < N} 1/n² ≤ 2`. -/
lemma sum_inv_sq_Ico_le_two (N : ℕ) :
    ∑ n ∈ Finset.Ico 1 N, ((n : ℝ) ^ 2)⁻¹ ≤ 2 := by
  have hstrong : ∀ m : ℕ, 1 ≤ m → ∑ n ∈ Finset.Ico 1 (m + 1), ((n : ℝ) ^ 2)⁻¹ ≤ 2 - 1 / (m : ℝ) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; norm_num
      · have hm1 : 1 ≤ m := by omega
        have hsplit : Finset.Ico 1 (m + 2) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnot : m + 1 ∉ Finset.Ico 1 (m + 1) := by simp
        rw [hsplit, Finset.sum_insert hnot]
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
        have hstep : (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
          have h1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
          have hsub : 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) = 1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
            push_cast; field_simp [hm_pos.ne', h1.ne']; ring
          rw [hsub, one_div, inv_le_inv₀ (sq_pos_of_pos h1) (mul_pos hm_pos h1)]
          rw [sq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : m ≤ m + 1)) h1.le
        linarith [ih hm1]
  cases N with
  | zero => norm_num
  | succ m =>
    by_cases hm0 : m = 0
    · subst hm0; norm_num
    · have := hstrong m (by omega)
      have : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
      linarith

/-- Exact count of positive multiples of `L ≥ 1` strictly below `N`: `≤ N / L`. -/
lemma card_multiples_Ico_one_le {N L : ℕ} (hL : 1 ≤ L) :
    (((Finset.Ico 1 N).filter (fun q => L ∣ q)).card : ℝ) ≤ (N : ℝ) / (L : ℝ) := by
  have hsub : (Finset.Ico 1 N).filter (fun q => L ∣ q) ⊆
      (Finset.Ico 1 (N / L + 1)).image (fun k => L * k) := by
    intro q hq
    have ⟨hqI, hdvd⟩ := Finset.mem_filter.mp hq
    have ⟨hq1, hqN⟩ := Finset.mem_Ico.mp hqI
    obtain ⟨k, rfl⟩ := hdvd
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk; · simp at hq1
      · exact hk
    have hk_le : k ≤ N / L := (Nat.le_div_iff_mul_le (by omega : 0 < L)).mpr (by linarith)
    exact Finset.mem_image.mpr ⟨k, Finset.mem_Ico.mpr ⟨hk1, Nat.lt_succ_of_le hk_le⟩, rfl⟩
  have hcard : ((Finset.Ico 1 N).filter (fun q => L ∣ q)).card ≤ N / L := by
    calc _ ≤ ((Finset.Ico 1 (N / L + 1)).image (fun k => L * k)).card := Finset.card_le_card hsub
      _ ≤ (Finset.Ico 1 (N / L + 1)).card := Finset.card_image_le
      _ = N / L := by rw [Nat.card_Ico, Nat.add_sub_cancel]
  calc (((Finset.Ico 1 N).filter (fun q => L ∣ q)).card : ℝ)
      ≤ ((N / L : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ (N : ℝ) / (L : ℝ) :=
      (le_div_iff₀ (by exact_mod_cast (by omega : 0 < L) : (0 : ℝ) < (L : ℝ))).mpr
        (by exact_mod_cast Nat.div_mul_le_self N L)

end

end Foundations.LibGL2Gamma1
