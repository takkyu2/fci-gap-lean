module

public import FCI.MotionSchedule

/-!
# All particle sectors of the isometric zero space are invariant under a schedule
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

abbrev number (L H : ℕ) := boundedOp (charge (Index L H))

theorem iso_charge (P : Params) :
    Commute (number L H) (iso L H θ) :=
  (commute_charge _).mpr (P.bulk θ).full.conserves

omit [NeZero L] [NeZero H] in
theorem field_charge : Commute (number L H) (f.field θ) := by
  apply (commute_charge _).mpr
  have ha (x : Cell L H) : Supported (sites univ) 0 (f.raw θ x) := by
    apply Supported.add ((count_local (mem_univ x)).smul (f.q x))
    exact Supported.sum fun i _ => Supported.sum fun y _ => Supported.sum fun j _ =>
      (bilinear_support (mem_univ _) (mem_univ _) i j).smul _
  exact (Radius.anti_support (Supported.sum fun x _ => ha x)).conserves

theorem drive_charge : Commute (number L H) (f.drive θ P) := by
  have h := iso_charge (L := L) (H := H) θ P
  have hh := f.field_charge θ
  have hk := transport_commutes P.b (self_charge L H) (self θ) h hh
  rw [drive,← transport_comm P.b MetricPath.positive (self θ)]
  exact hh.add_right ((h.mul_right hk).sub_right (hk.mul_right h))

theorem backward : star (f.move θ P) = evolve (f.drive θ P) (-1) := by
  have he : f.move θ P * evolve (f.drive θ P) (-1) = 1 := by
    rw [move,← evolve_comp,add_neg_cancel,evolve_zero]
  exact (left_inv_eq_right_inv (show star (f.move θ P)*f.move θ P = 1 from unit.1) he)

variable {θ f P} {w : Space L H} {n : ℕ}

theorem preserve (f : Schedule L H) (P : Params)
    (h : Floor (dark L H θ) cutoff (iso L H θ)) (hw : IsoZero θ n w) :
    IsoZero θ n (star (f.move θ P) w) := by
  have hi := h.initial.filtered_stable P.b h.self h.stable (f.field θ)
  have hc := (f.drive_charge θ P).smul_right (-1:ℝ) |>.exp_right
  have hd := (commute_charge (evolve (f.drive θ P) (-1))).mp hc
  rw [backward]
  apply (kernel_iff θ _ (mem_sector.mp (hd.sector _ _ (mem_sector.mpr hw.sector)))).mp
  exact evolve_invariant (W := dark L H θ) (Submodule.isClosed_of_finiteDimensional _) hi _
    ((kernel_iff θ w hw.sector).mpr hw)

end Schedule

end Motion
end FCI.Box
