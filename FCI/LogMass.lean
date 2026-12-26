module

public import FCI.Tiles

/-!
# Finite Jensen mass with its sharp leading constant

Summing the counts at mD with weights 1/(m+1) avoids an interchange of
integrals. The elementary loss 7N is independent of the displacement.
-/

@[expose] public section
noncomputable section
open Finset Real Metric
namespace FCI.Frame

def increment (d D : ℝ) (m : ℕ) := if d ≤ D*m then ((m:ℝ)+1)⁻¹ else 0

theorem log_grid {d D : ℝ} (hd : 0 < d) (hD : 0 < D) (N : ℕ) (h : d ≤ D*N) :
    ∑ m ∈ range N, increment d D m ≤ log (D*N/d) := by
  induction N with
  | zero => simp at h; linarith
  | succ n ih =>
    by_cases hn : d ≤ D*n
    · have hn' := pos_of_mul_pos_right (hd.trans_le hn) hD.le
      rw [sum_range_succ, increment, ite_eq_left hn]
      apply (add_le_add_left (ih hn) _).trans
      have hh := Real.log_le_sub_one_of_pos (div_pos hn' (by positivity : 0 < (n:ℝ)+1))
      rw [log_div hn'.ne' (by positivity)] at hh
      have ht : (n:ℝ)/((n:ℝ)+1)-1 = -((n:ℝ)+1)⁻¹ := by field_simp; ring
      rw [ht] at hh
      push_cast
      rw [log_div (by positivity) hd.ne', log_div (by positivity) hd.ne',
        log_mul hD.ne' hn'.ne', log_mul hD.ne' (by positivity)]
      linarith
    · have hz : ∑ m ∈ range (n+1), increment d D m = 0 := by
        apply sum_eq_zero
        intro m hm
        apply ite_eq_right
        exact fun he => hn (he.trans (mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hm))) hD.le))
      rw [hz]
      exact log_nonneg ((one_le_div hd).mpr h)

theorem grid_count {L H : ℕ} [NeZero L] [NeZero H] {S : Finset ℂ}
    {t c : ℂ} {N m : ℕ} (hm : m ∈ range N)
    (hS : ∀ j, dist c (t+Z (turn L H j)) ≤ span L H*N → t+Z (turn L H j) ∈ S) :
    ((m:ℝ)-3) * span L H ^ 2 ≤
      (∑ z ∈ S, increment (dist c z) (span L H) m) * ((L:ℝ)*H) := by
  classical
  let D := span L H
  have hd := span_pos L H
  have hd' : 0 < D := hd
  let T := S.filter fun z => dist c z ≤ D*m
  have he : ∑ z ∈ S, increment (dist c z) (span L H) m =
      (T.card:ℝ)*((m:ℝ)+1)⁻¹ := by
    unfold increment
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [he]
  rcases m with _|k
  · push_cast
    exact (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)).trans (by positivity)
  · have hl : (1:ℝ) ≤ (↑(k+1:ℕ):ℝ) := by simp
    have hr : D ≤ D * (↑(k+1:ℕ):ℝ) := le_mul_of_one_le_right hd'.le hl
    have hT : ∀ j, dist c (t+Z (turn L H j)) ≤ D*(↑(k+1:ℕ):ℝ) → t+Z (turn L H j) ∈ T :=
      fun j hj => mem_filter.mpr ⟨hS j (hj.trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_range.mp hm).le) hd.le)),hj⟩
    have hct := tile_count L H hT hr
    rw [mul_right_comm _ (_ : ℝ)⁻¹, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    apply le_trans _ hct
    unfold D
    linarith [sq_nonneg (span L H)]

theorem grid_sum (N : ℕ) : ∑ m ∈ range N, ((m:ℝ)-3) = ((N:ℝ)^2-7*N)/2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

theorem log_mass {L H : ℕ} [NeZero L] [NeZero H] {S : Finset ℂ}
    {t c : ℂ} {N : ℕ}
    (hS : ∀ j, dist c (t+Z (turn L H j)) ≤ span L H*N → t+Z (turn L H j) ∈ S)
    (hs : ∀ z ∈ S, c ≠ z ∧ dist c z ≤ span L H*N) :
    ((N:ℝ)^2-7*N)/2 * span L H ^ 2 ≤
      (∑ z ∈ S, FCI.logWeight c (span L H*N) z) * ((L:ℝ)*H) := by
  rw [← grid_sum N, sum_mul]
  apply (sum_le_sum fun m hm => grid_count hm hS).trans
  rw [← sum_mul, sum_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun z hz => ?_
  have h := log_grid (dist_pos.mpr (hs z hz).1) (span_pos L H) N (hs z hz).2
  rwa [FCI.logWeight, ← div_eq_mul_inv, ← dist_eq_norm]

end FCI.Frame
