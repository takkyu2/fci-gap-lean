module

public import FCI.RepeatPair
public import FCI.Cert.Retained

/-!
# Lower bound for the first 73 local pair modes
-/

@[expose] public section
noncomputable section
open Finset Real
namespace FCI.Box
open Hol

variable {L H : ℕ} [NeZero L] [NeZero H] (t : Deformation) (v : Space L H)

theorem repeat_mass (p : ℕ) :
    pairWeight * mass 2 (repeatVec t v) p =
      ∑ d ∈ range (p+1), (p.choose d:ℝ) / 2^(p+1) * fourMass t v (d+1) 0 := by
  rw [mass,repeat_split,mul_sum,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [anchor_mass,Nat.cast_choose ℝ (Nat.le_of_lt_succ (mem_range.mp hd)),pow_succ]
  field_simp
  ring

theorem repeat_prefix (p : ℕ) :
    ∑ d ∈ range 26, Cert.weight p * (p.choose d:ℝ) / 2^(p+1) * fourMass t v (d+1) 0 ≤
      pairWeight * mass 2 (repeatVec t v) p := by
  rw [repeat_mass]
  have hw : Cert.weight p ≤ 1 := sub_le_self _ (by positivity)
  trans ∑ d ∈ range (p+1+26), (p.choose d:ℝ) / 2^(p+1) * fourMass t v (d+1) 0
  · trans ∑ d ∈ range 26, (p.choose d:ℝ) / 2^(p+1) * fourMass t v (d+1) 0
    · refine sum_le_sum fun d _ => mul_le_mul_of_nonneg_right ?_ (fourMass_nn ..)
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_left (by positivity) hw) (by positivity)
    · exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
        (fun d _ _ => mul_nonneg (by positivity) (fourMass_nn ..))
  · refine le_of_eq (sum_subset (range_mono (show p+1 ≤ p+1+26 by omega)) ?_).symm
    intro d _ h
    simp only [mem_range] at h
    simp [Nat.choose_eq_zero_of_lt (show p < d by omega)]

theorem repeat_price :
    99/100 * anchor t v 26 ≤ pairWeight * ∑ p ∈ range 73, mass 2 (repeatVec t v) p := by
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum fun p _ => repeat_prefix t v p)
  rw [sum_comm,anchor,mul_sum]
  refine sum_le_sum fun d hd => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right
    (le_trans (by norm_num : (99:ℝ)/100 ≤ 990307/1000000)
      (Cert.paid_bounds (Nat.le_of_lt_succ (mem_range.mp hd))).le)
    (fourMass_nn ..)

end FCI.Box
