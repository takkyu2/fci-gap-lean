module

public import FCI.Smeared

/-!
# First and second contraction identities

Moving an annihilator through the contact leaves an odd operator.
Moving a second annihilator through that operator gives a double
contraction, with its orientation fixed by the antisymmetric Wronskian.
-/

@[expose] public section
noncomputable section
open Finset
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock

variable {L H : ℕ} (t : Deformation)

def leg (i : Index L H) (v : Space L H) :=
  ∑ j, (atten t j:ℂ) • up t j (contracted t i j v)

variable [NeZero L] [NeZero H]

theorem leg_down (i k : Index L H) (v : Space L H) :
    down t k (leg t i v) + leg t i (down t k v) =
      (atten t k:ℂ) • contracted t i k v := by
  simp only [leg,map_sum,map_smul,contracted_down,← sum_add_distrib,← smul_add,up_down]
  simp

theorem down_two_up (k i j : Index L H) (w : Space L H) :
    down t k (up t j (up t i w)) = up t j (up t i (down t k w)) +
      (if k = j then up t i w else 0) - (if k = i then up t j w else 0) := by
  have h := congrArg (up t j) (up_down t k i w)
  simp only [map_add,apply_ite (up t j),map_zero] at h
  rw [← h,← up_down t k j (up t i w)]
  abel

theorem down_pair (k : Index L H) (v : Space L H) :
    down t k (mOperator L H t v) =
      mOperator L H t (down t k v) - (atten t k:ℂ) • leg t k v := by
  have h : ∑ i, (dd t i k:ℂ) • up t i (contracted t i k v) =
      -(atten t k:ℂ) • leg t k v := by
    rw [neg_smul,leg,smul_sum,← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [dd_symm t i k,contracted_flip t k i,map_neg,smul_neg,dd,Complex.ofReal_mul,mul_smul]
  have he : ∑ j, (dd t k j:ℂ) • up t j (contracted t k j v) =
      (atten t k:ℂ) • leg t k v := by simp only [leg,smul_sum,dd,Complex.ofReal_mul,mul_smul]
  apply smul_right_injective (Space L H) (show (2:ℂ) ≠ 0 by norm_num)
  dsimp only
  rw [← map_smul,smul_sub,pair_vector,pair_vector]
  simp only [map_sum,map_smul,down_two_up,contracted_down,smul_sub,smul_add,
    sum_sub_distrib,sum_add_distrib,smul_ite,smul_zero,sum_ite_eq,mem_univ,ite_true,sum_ite_irrel,sum_const_zero]
  rw [h,he,neg_smul,two_smul]
  abel

end FCI.Box
