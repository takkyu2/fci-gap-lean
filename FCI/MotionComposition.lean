module

public import FCI.MotionTranslate

/-!
# The winding phase depends only on charge and drops out of all neutral tests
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
variable {S : Finset (Index L H)} {A : Endom L H} {d : ℤ}

theorem translate_body (h : Body S d A) :
    translate θ b (translate θ a (boundedOp A)) =
      border θ b (a,0)^d • translate θ (a+b) (boundedOp A) := by
  have ne : border θ b (a,0) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [border_norm]; exact one_ne_zero)
  induction h with
  | zero =>
    change translate θ b (translate θ a 0) = _ • translate θ (a+b) 0
    rw [map_zero,map_zero,map_zero,smul_zero]
  | one =>
    change translate θ b (translate θ a 1) = _ • translate θ (a+b) 1
    rw [translate_one,translate_one,translate_one,zpow_zero,one_smul]
  | @lower i _ =>
    rw [translate_ann,map_smul,translate_ann,translate_ann,← mul_smul,← mul_smul,
      zpow_one,cocycle]
    simp only [shiftCell_at,add_assoc]
  | @raise i _ =>
    rw [translate_create,map_smul,translate_create,translate_create,← mul_smul,← mul_smul,
      ← map_mul,cocycle,map_mul,_root_.zpow_neg_one,← conjugate_border]
    simp only [shiftCell_at,add_assoc]
  | @smul d A c _ ih =>
    change translate θ b (translate θ a (c • boundedOp A)) =
      _ • translate θ (a+b) (c • boundedOp A)
    rw [map_smul,map_smul,map_smul,ih,smul_comm c]
  | @add d A B _ _ ih ig =>
    change translate θ b (translate θ a (boundedOp A + boundedOp B)) =
      _ • translate θ (a+b) (boundedOp A + boundedOp B)
    rw [map_add,map_add,map_add,ih,ig,smul_add]
  | @comp d e A B _ _ ih ig =>
    change translate θ b (translate θ a (boundedOp A * boundedOp B)) =
      _ • translate θ (a+b) (boundedOp A * boundedOp B)
    rw [translate_mul,translate_mul,translate_mul,ih,ig,zpow_add₀ ne,smul_mul_assoc,
      mul_smul_comm,← mul_smul]

variable {X : EndC L H}

theorem translate_add (h : Supported S 0 X) :
    translate θ b (translate θ a X) = translate θ (a+b) X := by
  have hh := translate_body θ a b h
  rw [zpow_zero,one_smul] at hh
  exact hh

theorem translate_comm (h : Supported S 0 X) :
    translate θ b (translate θ a X) = translate θ a (translate θ b X) := by
  rw [translate_add θ a b h,translate_add θ b a h,add_comm]

theorem translate_zero (h : Supported S 0 X) : translate θ 0 X = X := by
  have he := translate_add θ 0 0 h
  simp only [zero_add,translate] at he
  have hp := congrArg (Flow.pull (star (shiftOp θ 0))) he
  rw [pull_conjugate (shift_isometry ..),pull_conjugate (shift_isometry ..)] at hp
  exact hp

end Motion
end FCI.Box
