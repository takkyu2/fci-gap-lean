module

public import FCI.MotionAffine

/-!
# Subtracting the uniform motion leaves an onsite charge and a sum of distant terms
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

def offsetCharge (z : ℂ) (L H : ℕ) :=
  Radius.anti (z • number L H)

omit [NeZero L] [NeZero H] in
theorem total_count : ∑ x : Cell L H, countAt x = number L H := by
  have he := from_diagonal (L := L) (H := H) (fun _ => 1)
  simp only [Matrix.diagonal_one,rotations,one_smul] at he
  exact he.symm

omit [NeZero L] [NeZero H] in
theorem total_raw (c : Cell L H) :
    ∑ x, f.raw θ x = dOp (force L H θ v) + (f.q c-affine v c) • number L H +
      ∑ x, f.discrepancy θ v c x := by
  rw [force,dOp_add,show Matrix.diagonal (position v : Index L H → ℂ) =
      Matrix.diagonal (fun i : Index L H => affine v i.1) from rfl,
    from_diagonal,rotations,← strands,← total_count,smul_sum,← sum_add_distrib,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [raw,discrepancy,errorScalar]
  simp only [sub_smul _ _ (countAt x)]
  abel

theorem total_field (c : Cell L H) :
    f.field θ = dOp (force L H θ v) + offsetCharge (f.q c-affine v c) L H +
      ∑ x, Radius.anti (f.discrepancy θ v c x) := by
  rw [field,total_raw θ v f c,Radius.anti_add,Radius.anti_add,Radius.anti_fixed
    (show star (dOp (force L H θ v)) = -dOp (force L H θ v) by rw [dOp_adj,force_skew,dOp_neg]),
    Radius.sum_anti]
  rfl

omit [NeZero L] [NeZero H] in
theorem offset_commutes (h : Commute (number L H) A) :
    Commute (offsetCharge z L H) A := by
  have he : star (number L H) = number L H := self_charge ..
  rw [offsetCharge,Radius.anti,star_smul,he]
  exact (h.smul_left z |>.sub_left (h.smul_left _) |>.smul_left _)

theorem filtered_offset :
    filtered P.b (iso L H θ) (offsetCharge z L H) = offsetCharge z L H := by
  have he := transport_source P.b MetricPath.positive (self (L := L) (H := H) θ)
    (offsetCharge z L H)
  rw [(commutes_iff ..).mp (offset_commutes z (iso_charge θ P)),
    show Flow.transport P.b (iso L H θ) 0 = 0 from (sourceMap P.b (self θ)).map_zero] at he
  exact (sub_eq_zero.mp he.symm).symm

theorem filter_add (A B : EndC L H) :
    filtered P.b (iso L H θ) (A+B) = filtered P.b (iso L H θ) A + filtered P.b (iso L H θ) B := by
  apply sub_eq_iff_eq_add.mp
  rw [← filtered_sub P.b (self θ),add_sub_cancel_right]

def remote (c x : Cell L H) :=
  filtered P.b (iso L H θ) (Radius.anti (f.discrepancy θ v c x))

theorem total_drive (c : Cell L H) :
    f.drive θ P = P.reference L H θ v + offsetCharge (f.q c-affine v c) L H +
      ∑ x, f.remote θ v P c x := by
  rw [drive,total_field θ v f c,filter_add,filter_add,filtered_offset,filtered_sum P.b (self θ)]
  rfl

end Schedule

end Motion
end FCI.Box
