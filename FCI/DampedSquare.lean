module

public import FCI.NormalOrder

/-!
# Uniform control under the physical change of one-particle metric

The lower bound on the single line is applied to a sum of squares. This
leaves a scalar two-line correction and avoids paying for an independently
estimated three-body error.
-/

@[expose] public section
noncomputable section
open Finset
open scoped InnerProductSpace
namespace FCI.Box
open Fock

variable {L H : ℕ} (t : Deformation)

def oneWeighted (v : Space L H) := ∑ i, ∑ j, atten t j ^ 2 * ‖contracted t i j v‖^2

theorem weighted_swap (v : Space L H) :
    ∑ i, ∑ j, atten t i ^ 2 * ‖contracted t i j v‖^2 = oneWeighted t v := by
  rw [sum_comm,oneWeighted]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [contracted_flip t i j,norm_neg]

theorem scalar_slack (i j : Index L H) :
    824/1000 + dd t i j ^ 2 ≤ 912/1000 * (atten t i ^ 2 + atten t j ^ 2) := by
  obtain ⟨hi,hu⟩ := atten_sq t i
  obtain ⟨hj,hv⟩ := atten_sq t j
  rw [dd,mul_pow]
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hj)]

theorem weighted_slack (v : Space L H) :
    824/1000 * pairCost t v + freePair t v / 2 ≤ 912/1000 * oneWeighted t v := by
  have he := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ =>
    mul_le_mul_of_nonneg_right (scalar_slack t i j) (sq_nonneg ‖contracted t i j v‖)
  simp only [mul_assoc,add_mul,sum_add_distrib,← mul_sum (a := (824/1000:ℝ)),
    ← mul_sum (a := (912/1000:ℝ))] at he
  rw [weighted_swap] at he
  unfold pairCost freePair
  unfold oneWeighted at he ⊢
  linarith only [he]

variable [NeZero L] [NeZero H]

theorem positive_leg (v : Space L H) :
    ∑ i, ‖leg t i v‖^2 = oneWeighted t v + singleCost t v := by
  simp only [leg_square,sum_add_distrib,oneWeighted,singleCost]

theorem damped_square (v : Space L H) :
    doublePair t v + 824/1000 * pairCost t v + 912/1000 * singleCost t v ≤
      ‖mOperator L H t v‖^2 := by
  have h := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_right (atten_sq t i).1 (sq_nonneg ‖leg t i v‖)
  rw [← mul_sum,positive_leg] at h
  rw [normal_positive]
  linarith only [weighted_slack t v,h]

end FCI.Box
