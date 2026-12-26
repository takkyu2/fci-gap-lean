module

public import FCI.MotionShift

/-!
# Site-dependent quadratic fields and their exact covariance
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

open Flow Cooling Screen MetricPath

structure Schedule (L H : ℕ) where
  vel : Cell L H → ℂ
  q : Cell L H → ℂ

namespace Schedule
variable (f : Schedule L H) (P : Params) (C B : ℝ)

def raw (x : Cell L H) :=
  f.q x • countAt x + strand (hop L H θ (f.vel x)) x

def field := Radius.anti (∑ x, f.raw θ x)
def drive := filtered P.b (iso L H θ) (f.field θ)
def move := evolve (f.drive θ P) 1

def shift (a : Cell L H) : Schedule L H :=
  ⟨fun y => f.vel (y-a),fun y => f.q (y-a)⟩

structure Bounded : Prop where
  velocity : ∀ x, P.Velocity (f.vel x) C
  magnitude : ∀ x, ‖f.q x‖ ≤ B

def Matches (x : Cell L H) (v : ℂ) (b : ℝ) : Prop :=
  ∀ y : Cell L H, sep x y ≤ b^2 → f.vel y = v ∧
    f.q y - f.q x = skew (Z (short (y-x))) v

variable {θ f P C B v} {a x : Cell L H} {T : Endom L H} {b : ℝ}

omit [NeZero L] [NeZero H] in
theorem Bounded.shift (h : f.Bounded P C B) (a : Cell L H) :
    (f.shift a).Bounded P C B :=
  ⟨fun _ => h.velocity _,fun _ => h.magnitude _⟩

theorem Matches.shift (h : f.Matches x v b) (a : Cell L H) :
    (f.shift a).Matches (x+a) v b := by
  intro y hy
  obtain ⟨w,rfl⟩ := (Equiv.addRight a).surjective y
  change sep (x+a) (w+a) ≤ b^2 at hy
  rw [sep_add] at hy
  simpa only [Schedule.shift,Equiv.coe_addRight,add_sub_cancel_right,
    add_sub_add_right_eq_sub] using! h w hy

omit [NeZero L] [NeZero H] in
theorem skew_field : star (f.field θ) = -f.field θ := Radius.anti_skew _
theorem skew_drive : star (f.drive θ P) = -f.drive θ P :=
  filtered_skew P.b (self θ) skew_field
theorem unit : f.move θ P ∈ _root_.unitary (EndC L H) := evolve_unit skew_drive _

theorem covariance (ht : Implements T (shiftCell a) (border θ a)) :
    Flow.pull (boundedOp T) (f.drive θ P) = (f.shift a).drive θ P := by
  have hu : Flow.pull (boundedOp T) (∑ x, f.raw θ x) = ∑ x, (f.shift a).raw θ x := by
    rw [map_sum]
    apply Fintype.sum_equiv (Equiv.addRight a)
    intro x
    simp only [raw,map_add,map_smul,move_count ht,move_strand ht (hop_invariant _),
      Equiv.coe_addRight,shift,add_sub_cancel_right]
  rw [drive,pull_filtered _ (shift_unit ht) (self θ),move_iso ht,drive,field,field,
    Radius.anti,Radius.anti,map_smul,map_sub,← pull_star,hu]

end Schedule

end Motion
end FCI.Box
