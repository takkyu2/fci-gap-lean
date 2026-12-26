module

public import FCI.Firing

/-!
# Volume-independent sums of overlapping rows

The second centre may be any permutation of the first. In particular the
constants are uniform in the offset of the measured occupation.
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Box.Envelope
open Fock Grid

variable (P : Envelope)
variable {L H n : ℕ} [NeZero L] [NeZero H] {U : Finset ℂ} {c : ℂ}

def reachCost := 2 * volumeSum P.r
def outerCost := 100 * (49 * P.reachCost)

theorem reach_nn : 0 ≤ P.reachCost := mul_nonneg (by norm_num) (volumeSum_pos _)
theorem outer_nn : 0 ≤ P.outerCost :=
  mul_nonneg (by norm_num) (mul_nonneg (by norm_num) P.reach_nn)

variable (σ : Equiv.Perm (Cell L H))

theorem reach_out (x : Cell L H) :
    ∑ u, P.reach x (σ x) u ≤ P.reachCost := by
  rw [reachCost,two_mul]
  simp only [reach,sum_add_distrib]
  exact add_le_add (decay_sum P.pos _) (decay_sum P.pos _)

theorem reach_in (u : Cell L H) :
    ∑ x, P.reach x (σ x) u ≤ P.reachCost := by
  rw [reachCost,two_mul]
  simp only [reach,sum_add_distrib]
  rw [Equiv.sum_comp σ (fun x => decay P.r x u)]
  exact add_le_add (decay_back P.pos _) (decay_back P.pos _)

theorem tail_sum (S : Finset (Cell L H)) :
    ∑ x, P.tail x (σ x) S ≤ S.card * P.reachCost := by
  unfold tail
  rw [sum_comm]
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul S _ _ (fun u _ => P.reach_in σ u)

theorem averaged_tail (hn : Large U n) (hc : c ∈ U) (u : Cell L H) :
    ∑ j ∈ shells n, Grid.factor j * ∑ x, P.tail x (σ x) (patch c (land u) j) ≤
      P.outerCost * (radius n)^2 := by
  have he (j) (hj : j ∈ shells n) :
      ∑ x, P.tail x (σ x) (patch c (land u) j) ≤ (49*(radius n)^2)*P.reachCost :=
    (P.tail_sum σ _).trans (mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (card_le_card (patch_sub u c hj))).trans (hn.full hc u)) P.reach_nn)
  have ht := sum_le_sum (s := shells n) fun j hj =>
    mul_le_mul_of_nonneg_left (he j hj) (factor_pos j).le
  rw [← sum_mul] at ht
  apply ht.trans
  apply (mul_le_mul_of_nonneg_right (factors (show 0 < n by have := hn.floor; omega))
    (mul_nonneg (by positivity) P.reach_nn)).trans
  exact le_of_eq (by unfold outerCost; ring)

theorem overlap_sum (f d : Cell L H → Word L H) (v : Space L H) :
    ∑ u, ∑ x, P.reach x (σ x) u * (qword (f x) v + qword (d u) v) ≤
      P.reachCost * (qfield f v + qfield d v) := by
  simp only [mul_add,sum_add_distrib,qfield]
  apply add_le_add
  · rw [sum_comm,mul_sum]
    exact sum_le_sum fun x _ => by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (P.reach_out σ x) (sq_nonneg _)
  · rw [mul_sum]
    exact sum_le_sum fun u _ => by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (P.reach_in σ u) (sq_nonneg _)

def missTotal := 100 * P.missCost * P.reachCost

theorem missTotal_nn : 0 ≤ P.missTotal :=
  mul_nonneg (mul_nonneg (by norm_num) P.miss_nn) P.reach_nn

theorem total_miss (hn : 0 < n) (f d : Cell L H → Word L H) (v : Space L H) :
    ∑ u, ∑ j ∈ shells n, Grid.factor j *
        ∑ x, P.missCost * P.reach x (σ x) u * (qword (f x) v + qword (d u) v) ≤
      P.missTotal * (qfield f v + qfield d v) := by
  rw [sum_comm]
  simp only [mul_assoc P.missCost,← mul_sum,← sum_mul]
  rw [missTotal,mul_assoc,mul_assoc]
  exact mul_le_mul (factors hn)
    (mul_le_mul_of_nonneg_left (P.overlap_sum σ f d v) P.miss_nn)
    (mul_nonneg P.miss_nn (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (P.reach_range ..).1 (add_nonneg (sq_nonneg _) (sq_nonneg _)))) (by norm_num)

end FCI.Box.Envelope
