module

public import FCI.SqrtTail

/-!
# A common stretched exponential bound for every full jump
-/

@[expose] public section
noncomputable section
open Finset Real
namespace FCI.Box
open Screen Cooling Fock

variable {L H : ℕ} [NeZero L] [NeZero H] {x : Cell L H} {d : ℤ}
    {r ν M W : ℝ} {A : EndC L H} {p : Pulse (Space L H)}

namespace RadialTerms

theorem norm (a : RadialTerms x r d M A) (hr : 0 ≤ r) : ‖A‖ ≤ M := by
  have he := (norm_sum_le (univ : Finset a.I) a.op).trans (le_trans
    (sum_le_sum fun i _ => le_mul_of_one_le_right (norm_nonneg _)
      (one_le_exp_iff.mpr (mul_nonneg hr (a.nn i)))) a.cost)
  rwa [a.total] at he

theorem tail (a : RadialTerms x r d M A) (hp : 0 < ν) (hv : ν ≤ r) :
    SqrtTail x d ν 1 M A := by
  refine ⟨hp,le_rfl,a.norm (hp.le.trans hv),fun z hz => ?_⟩
  let P := fun i => a.ρ i ≤ z^2
  refine ⟨∑ i ∈ univ.filter P, a.op i,Supported.sum (fun i hi =>
    (a.supported i).mono (sites_mono (inside_mono (mem_filter.mp hi).2 x))),?_⟩
  have he : A - ∑ i ∈ univ.filter P, a.op i = ∑ i ∈ univ.filter (fun i => ¬P i), a.op i :=
    sub_eq_iff_eq_add'.mpr ((sum_filter_add_sum_filter_not univ P a.op).trans a.total).symm
  rw [he]
  have h := sum_le_sum_of_subset_of_nonneg (f := fun i => ‖a.op i‖ * exp (r*a.ρ i))
    (subset_univ (univ.filter (fun i => ¬P i))) (fun _ _ _ => by positivity)
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (h.trans a.cost) (attenuation_pos ..).le))
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [mul_assoc,attenuation,← exp_add]
  have hi' : z^2 < a.ρ i := not_le.mp (mem_filter.mp hi).2
  apply le_mul_of_one_le_right (norm_nonneg _) (one_le_exp_iff.mpr ?_)
  linarith only [mul_le_mul hv (show z-1 ≤ a.ρ i by nlinarith) (sub_nonneg.mpr hz)
    (hp.le.trans hv)]

end RadialTerms

theorem JumpTerms.tail (b : JumpTerms p r M W) (hp : 0 < ν) (hv : ν ≤ r) (i : p.I) :
    SqrtTail (b.center i) (b.grade i) ν 1 M (p.op i) :=
  (b.terms i).tail hp hv

end FCI.Box
