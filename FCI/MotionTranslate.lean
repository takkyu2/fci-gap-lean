module

public import FCI.MotionShift

/-!
# A fixed representative of each twisted torus translation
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

open MetricPath Flow Cooling
variable (a b : Cell L H)

def representative : Endom L H := (monomial (shiftCell a) (border_norm θ a)).choose

theorem represents :
    Implements (representative θ a) (shiftCell a) (border θ a) :=
  (monomial (shiftCell a) (border_norm θ a)).choose_spec

abbrev shiftOp := boundedOp (representative θ a)

theorem shift_isometry : shiftOp θ a ∈ _root_.unitary (EndC L H) :=
  shift_unit (represents θ a)

def translate := Flow.pull (shiftOp θ a)

theorem translate_mul (X Y : EndC L H) :
    translate θ a (X*Y) = translate θ a X * translate θ a Y :=
  pull_mul (shift_isometry θ a) _ _

theorem translate_adj (X : EndC L H) : translate θ a (star X) = star (translate θ a X) :=
  (pull_star _ _).symm

theorem translate_one : translate θ a 1 = 1 := by
  rw [translate,Flow.pull_apply,mul_one]; exact (shift_isometry θ a).1

theorem translate_ann (i : Index L H) :
    translate θ a (boundedOp (ann i)) = border θ a i • boundedOp (ann (shiftCell a i)) := by
  apply pull_intertwine (represents θ a)
  intro w
  rw [smul_apply,map_smul]
  exact (represents θ a).step i w

theorem translate_create (i : Index L H) :
    translate θ a (boundedOp (create i)) =
      conj (border θ a i) • boundedOp (create (shiftCell a i)) := by
  apply pull_intertwine (represents θ a)
  intro w
  rw [smul_apply,map_smul]
  exact (represents θ a).raise i w

theorem cocycle (i : Index L H) :
    border θ a i * border θ b (shiftCell a i) =
      border θ b (a,0) * border θ (a+b) i := by
  rw [border,border,border,border,← chi_add,← chi_add,shiftCell_at]
  congr 1
  simp only [jumpCell,add_assoc]
  abel

theorem conjugate_border (i : Index L H) : conj (border θ a i) = (border θ a i)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [Complex.conj_mul',border_norm]
  simp

end Motion
end FCI.Box
