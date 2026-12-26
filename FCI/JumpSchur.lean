module

public import FCI.WeightedSchur

/-!
# Uniform summation over all the weighted jump labels
-/

@[expose] public section
noncomputable section
open Finset Real
namespace FCI.Box
open Cooling

variable {L H : ℕ} [NeZero L] [NeZero H]
  {r W M l ν : ℝ} {p : Pulse (Space L H)}

namespace JumpTerms
variable (b : JumpTerms p r M W)

theorem fiber (y : Cell L H) :
    (∑ i ∈ univ.filter (fun i => b.center i = y), p.a i) ≤ W := by
  refine le_trans ?_ (b.price y)
  rw [sum_filter]
  refine sum_le_sum fun i _ => ?_
  split
  next he => simp [he,decay,sep_self]
  next => exact mul_nonneg (p.pos _) (decay_pos ..).le

theorem transfer (f : Cell L H → ℝ) (hf : ∀ y, 0 ≤ f y) :
    ∑ i, p.a i * f (b.center i) ≤ W * ∑ y, f y := by
  rw [← sum_fiberwise univ b.center,mul_sum]
  refine sum_le_sum fun y _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (b.fiber y) (hf y))
  rw [sum_mul]
  exact le_of_eq (sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2])

theorem schur (hv : 0 < ν) (hl : 1 ≤ l) (q : ℕ) {u : Cell L H → ℝ}
    (hu : ∀ x, 0 ≤ u x) (v : Space L H) :
    (∑ x, ∑ i, p.a i * (commWeight ν l q (rootDist x (b.center i)) * u x * ‖p.op i v‖)) ≤
      √W * (commTotal ν q * l^(q+4)) * √(∑ x, u x^2) * √(Cooling.val p.rate v) := by
  let f (x) (i) := commWeight ν l q (rootDist x (b.center i))
  have hr (x : Cell L H) : ∑ i, p.a i * f x i ≤ W * (commTotal ν q * l^(q+4)) :=
    (b.transfer (fun y => commWeight ν l q (rootDist x y))
      (fun _ => commWeight_nn ν hl q (rootDist_nn ..))).trans
        (mul_le_mul_of_nonneg_left (commWeight_sum hv hl q x) b.nn)
  have hc (i) : ∑ x, f x i ≤ commTotal ν q * l^(q+4) := by
    simp only [f,rootDist_symm _ (b.center i)]
    exact commWeight_sum hv hl q _
  refine (weightedSchur p.pos (fun _ _ => commWeight_nn ν hl q (rootDist_nn ..))
    hr hc hu (fun _ => norm_nonneg _)).trans_eq ?_
  have hk := mul_nonneg (commTotal_nn ν q)
    (pow_nonneg (zero_le_one.trans hl) (q+4))
  rw [sqrt_mul (mul_nonneg b.nn hk),sqrt_mul hk,sqrt_mul b.nn,p.rate_val]
  conv_rhs => rw [← sq_sqrt hk]
  ring

end JumpTerms
end FCI.Box
