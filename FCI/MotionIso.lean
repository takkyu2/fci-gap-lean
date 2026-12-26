module

public import FCI.MotionPair
public import FCI.MotionProjector

/-!
# Exact motion of the Hamiltonian with upper-band penalty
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

variable {θ u} {T : EndC L H} (h : Acts T (travel L H θ u))

def iso (L H : ℕ) (θ : Twist) :=
  boundedOp (mOperator L H (isometryData θ)) + boundedOp (high L H θ)

include h in
theorem iso_move : Flow.pull T (iso L H (angle L H θ u)) = iso L H θ := by
  rw [iso,iso,map_add,contact_move h]
  exact congrArg (_ + ·) (h.projection (travel_isometry θ u)
    (lower_proj _).compl (lower_proj _).compl (travel_upper θ u))

variable (θ)

theorem iso_conjugate (s : ℝ) :
    Flow.pull (star (convoy L H θ v s)) (iso L H θ) = iso L H (angle L H θ (s*v)) := by
  have hh := act (L := L) (H := H) θ v s
  rw [← iso_move hh,pull_conjugate hh.unit]

theorem iso_deriv (s : ℝ) :
    HasDerivAt (fun t : ℝ => iso L H (angle L H θ (t*v)))
      (adjointAction (current L H θ v s) (iso L H (angle L H θ (s*v)))) s := by
  obtain ⟨_,hh⟩ := current_driven (L := L) (H := H) θ v
  have he (t : ℝ) : Radius.push (current L H θ v) (iso L H θ) t =
      iso L H (angle L H θ (t*v)) := by
    simpa only [Flow.pull_apply,star_star] using! iso_conjugate (L := L) (H := H) θ v t
  have hd := Radius.push_deriv hh (iso L H θ) s
  rw [funext he] at hd
  exact hd

theorem seam_comm :
    HasDerivAt (fun t : ℝ => iso L H (angle L H θ (t*v)))
      (adjointAction (dOp (force L H θ v)) (iso L H θ)) 0 := by
  simpa only [current,Complex.ofReal_zero,zero_mul,angle_zero] using!
    iso_deriv (L := L) (H := H) θ v 0

end Motion
end FCI.Box
