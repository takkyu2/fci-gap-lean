module

public import FCI.MotionActs
public import FCI.MotionHops

/-!
# Unitary displacement of all physical annihilators including the upper orbitals
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

namespace Motion

open Matrix
variable [NeZero L] [NeZero H] (θ : Twist) (u v z : ℂ)

open Flow Screen

def current (L H : ℕ) (θ : Twist) (v : ℂ) (s : ℝ) :=
  dOp (force L H (angle L H θ (s*v)) v)

def convoy (L H : ℕ) (θ : Twist) (v : ℂ) := ordered (current L H θ v)

omit [NeZero L] [NeZero H] in
theorem dOp_sum (A : Hopping (Cell L H)) : dOp A = ∑ i, ∑ j, A i j • bilinear i j := by
  apply ContinuousLinearMap.ext
  intro w
  simp only [dOp,boundedOp,LinearMap.coe_toContinuousLinearMap',dΓ,sum_apply,
    LinearMap.sum_apply,smul_apply,LinearMap.smul_apply]
  rfl

omit [NeZero L] [NeZero H] in
theorem current_cont : Continuous (current L H θ v) := by
  unfold current
  simp only [dOp_sum,force,Matrix.add_apply]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_const.add ((hop_cont v i j).comp (angle_cont θ v))).smul continuous_const

theorem current_driven :
    ∃ C, Driven (current L H θ v) C := by
  obtain ⟨r,hr,C,hC,h⟩ := hop_decay v
  let a := fun i j : Index L H => ‖Matrix.diagonal (position v) i j‖ + C
  refine ⟨∑ i, ∑ j, a i j,current_cont θ v,fun s => ?_,fun s => ?_⟩
  · rw [current,dOp_adj,force_skew,dOp_neg]
  rw [current,dOp_sum]
  apply (norm_sum_le ..).trans
  refine sum_le_sum fun i _ => (norm_sum_le ..).trans (sum_le_sum fun j _ => ?_)
  rw [norm_smul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (bilinear_bound i j)).trans ?_
  rw [force,Matrix.add_apply]
  refine (norm_add_le ..).trans (add_le_add le_rfl ?_)
  obtain ⟨x,i⟩ := i
  obtain ⟨y,j⟩ := j
  rw [hop_entry]
  exact (entry_decay hr.le (h i j) _ _ _).trans (mul_le_of_le_one_left hC
    (decay_le (half_pos hr).le _ _))

theorem act (s : ℝ) :
    Acts (convoy L H θ v s) (travel L H θ (s*v)) := by
  obtain ⟨_,hh⟩ := current_driven (L := L) (H := H) θ v
  exact evolution_acts (X := fun t : ℝ => force L H (angle L H θ (t*v)) v)
    (R := fun t : ℝ => travel L H θ (t*v)) hh (fun _ => force_skew ..)
    (fun _ => travel_coisometry ..) (by simp [travel_start]) (travel_slope θ v) _

end Motion
end FCI.Box
