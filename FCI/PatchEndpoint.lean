module

public import FCI.MotionComposition
public import FCI.MotionPreserve

/-!
# Removing the many-body phase on each zero sector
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
open Radius (Series)

namespace Schedule
variable (f : Schedule L H) (P : Params) {c x : Cell L H} {A : EndC L H}
variable {l d b m C B M K : ℝ}

variable {θ} {n : ℕ} {w : Space L H}

theorem shift_inverse (a : Cell L H) (hw : IsoZero θ n w) :
    IsoZero θ n (star (shiftOp θ a) w) := by
  have hh : Commute (number L H) (shiftOp θ a) :=
    (commute_charge _).mpr (represents θ a).conserves
  have hg : Commute (number L H) (star (shiftOp θ a)) :=
    Commute.star_right (by rw [number,self_charge]; exact hh)
  apply (kernel_iff θ (star (shiftOp θ a) w) (mem_sector.mp (((commute_charge _).mp hg).sector _ _
    (mem_sector.mpr hw.sector)))).mp
  rw [← move_iso (represents θ a),Flow.pull_apply,mul_apply_eq_comp]
  change (star (shiftOp θ a) * iso L H θ) (shiftOp θ a (star (shiftOp θ a) w)) = 0
  rw [unit_inverse (shift_isometry θ a),mul_apply_eq_comp,(kernel_iff θ w hw.sector).mpr hw,map_zero]

theorem shift_value (a : Cell L H) (w : Space L H) (A : EndC L H) (θ : Twist) :
    Cooling.val (translate θ a A) (star (shiftOp θ a) w) = Cooling.val A w := by
  rw [translate,pull_val,unit_inverse (shift_isometry θ a)]

theorem reference_value (a : Site) (hw : IsoZero θ n w) (A : EndC L H) :
    Cooling.val (Radius.push (current L H θ (Z a)) (translate θ (cellOf L H a) A) 1) w =
      Cooling.val A w := by
  let U := convoy L H θ (Z a) 1
  let T := shiftOp θ (cellOf L H a)
  let y := star T w
  have hy := shift_inverse (cellOf L H a) hw
  have hu : Acts U (travel L H θ (Z a)) := by
    simpa only [Complex.ofReal_one,one_mul] using! act (L := L) (H := H) θ (Z a) 1
  obtain ⟨c,hc,he⟩ := on_sector hu (represents θ (cellOf L H a)) n
  have hh : U y = c • w := (he y hy.sector hy.low).trans
    (congrArg (c • ·) (unit_inverse (shift_isometry θ (cellOf L H a)) w))
  let B := translate θ (cellOf L H a) A
  have hv : Cooling.val (Flow.pull (star U) B) (U y) = Cooling.val A w := by
    rw [pull_val,← mul_apply_eq_comp,show star U * U = 1 from hu.unit.1,one_apply_eq_self]
    exact shift_value ..
  rw [hh,val_scale,hc,one_pow,one_mul,Flow.pull_apply,star_star] at hv
  exact hv

end Schedule

end Motion
end FCI.Box
