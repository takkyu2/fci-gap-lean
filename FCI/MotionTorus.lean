module

public import FCI.MotionAngle

/-!
# A unitary displacement on the physical finite torus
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

def between (θ η : Twist) (A : Cell L H → Two) :=
  U L H θ * blocks A * (U L H η)ᴴ

theorem between_mul (η ξ : Twist) (A B : Cell L H → Two) :
    between θ η A * between η ξ B = between θ ξ (fun p => A p * B p) := by
  simp only [between,Matrix.mul_assoc,← Matrix.mul_assoc (U L H η)ᴴ (U L H η),
    Box.unitary',Matrix.one_mul,← Matrix.mul_assoc (blocks A) (blocks B),blocks_mul]

omit [NeZero L] [NeZero H] in
theorem between_adj (η : Twist) (A : Cell L H → Two) :
    (between θ η A)ᴴ = between η θ (fun p => (A p)ᴴ) := by
  rw [between,between,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    blocks_adj,Matrix.mul_assoc]

theorem between_id : between θ θ (fun _ : Cell L H => 1) = 1 := by
  rw [between,blocks_one,Matrix.mul_one,Box.unitary]

def travel (L H : ℕ) (θ : Twist) (u : ℂ) :=
  between (angle L H θ u) θ (fun p : Cell L H => lift (momentum θ p) u)

theorem travel_start : travel L H θ 0 = 1 := by
  simp only [travel,angle_zero,lift_zero,between_id]

theorem travel_isometry : (travel L H θ u)ᴴ * travel L H θ u = 1 := by
  simp only [travel,between_adj,between_mul,lift_isometry,between_id]

theorem travel_coisometry : travel L H θ u * (travel L H θ u)ᴴ = 1 :=
  mul_eq_one_comm.mp (travel_isometry θ u)

theorem travel_line (s t : ℝ) :
    travel L H (angle L H θ (s*v)) (t*v) * travel L H θ (s*v) =
      travel L H θ ((s+t:ℝ)*v) := by
  simp only [travel,between_mul,moved_momentum,lift_comp _ _ _ (collinear v t s),
    angle_add,Complex.ofReal_add,add_mul]

omit [NeZero L] [NeZero H] in
theorem lower_eq : lower L H θ = between θ θ (fun p => proj (momentum θ p)) := rfl

theorem travel_lower :
    lower L H (angle L H θ u) * travel L H θ u = travel L H θ u * lower L H θ := by
  simp only [lower_eq,travel,between_mul,moved_momentum,lift_left,lift_right]

theorem travel_upper :
    (1-lower L H (angle L H θ u)) * travel L H θ u =
      travel L H θ u * (1-lower L H θ) := by
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,travel_lower]

end Motion
end FCI.Box
