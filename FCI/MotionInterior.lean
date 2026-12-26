module

public import FCI.MotionParameters
public import FCI.MotionEdgeSum

/-!
# A filtered uniform current agrees with the physical current far from the twist seam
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

open Radius (Series Distributed)
open Flow Screen

namespace Params
variable {P : Params} {v} {c : Cell L H} {A : EndC L H} {C M l d : ℝ}

def reference (P : Params) (L H : ℕ) (θ : Twist) (v : ℂ) :=
  filtered P.b (iso L H θ) (dOp (force L H θ v))

variable (hv : P.Velocity v C) (ha : SqrtTail c 0 P.ν l M A)
    (hc : Mesh.Clear c (32*d^2)) (hd : l ≤ d)
include hv ha hc hd

theorem Velocity.origin :
    ‖adjointAction A (dOp (force L H θ v) - P.reference L H θ v)‖ ≤
      6*M*(C*P.gain)*edgeLoss L H P.ν d := by
  apply filter_tangent P.b MetricPath.positive (self θ) (seam_comm θ v)
  intro s
  let F := fun x : Cell L H => cellEnergy (angle L H θ (s*v)) x - cellEnergy θ x
  have he : ∑ x, F x = iso L H (angle L H θ (s*v)) - iso L H (angle L H θ (0*v)) := by
    simp only [F,sum_sub_distrib,total_energy,zero_mul,angle_zero]
  rw [Complex.ofReal_zero,← he,Radius.transport_sum P.b (self θ)]
  refine edge_sum ha hc hd P.weak' (mul_nonneg hv.nn P.gain_nn) _ (fun x m hx => ?_)
  rw [← mul_assoc]
  exact (P.tails θ (hv.source θ s hx)).2

theorem Velocity.drift {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ‖adjointAction A (current L H θ v s - dOp (force L H θ v))‖ ≤
      6*M*C*edgeLoss L H P.ν d := by
  let F := fun x : Cell L H =>
    strand (hop L H (angle L H θ (s*v)) v) x - strand (hop L H θ v) x
  have he : current L H θ v s - dOp (force L H θ v) = ∑ x, F x := by
    simp only [current,force,dOp_add,F,sum_sub_distrib,strands,add_sub_add_left_eq_sub]
  rw [he]
  have hm := ha.nn
  refine (edge_sum (s := s) ha hc hd P.weak' hv.nn F fun x m hx =>
    Radius.slow (Radius.Series.tail P.p.positive (hv.diff θ s hx)) P.pos P.weak).trans ?_
  rw [abs_of_nonneg hs.1]
  exact mul_le_of_le_one_left (mul_nonneg (mul_nonneg (by positivity) hv.nn) edgeLoss_nn) hs.2

theorem Velocity.interior {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ‖adjointAction A (current L H θ v s - P.reference L H θ v)‖ ≤
      M*(6*C*(1+P.gain))*edgeLoss L H P.ν d := by
  rw [← sub_add_sub_cancel (current L H θ v s) (dOp (force L H θ v)),map_add]
  exact (norm_add_le ..).trans ((add_le_add (hv.drift θ ha hc hd hs)
    (hv.origin θ ha hc hd)).trans_eq (by ring))

end Params

end Motion
end FCI.Box
