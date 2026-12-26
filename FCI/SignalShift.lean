module

public import FCI.SectorShift
public import FCI.LabelledCost

/-!
# Translation of a detector leaves all its budgets unchanged
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

namespace MetricPath

open Flow Screen
variable [NeZero L] [NeZero H] {θ : Twist} {u x : Cell L H} {T : Op (Index L H)}
  {n N : ℕ} {l ν M : ℝ} {A : EndC L H}
variable (ht : Implements T (shiftCell u) (border θ u))
include ht

theorem shift_local {R : ℝ} (ha : Supported (sites (inside x R)) 0 A) :
    Supported (sites (inside (x+u) R)) 0 (Flow.pull (boundedOp T) A) := by
  obtain ⟨B,hB,he⟩ := ht.translate (Mesh.shift_sites x u R) ha
  have hb : Flow.pull (boundedOp T) A = boundedOp B := by
    rw [Flow.pull_apply,mul_assoc,
      show A * boundedOp T = boundedOp T * boundedOp B from ContinuousLinearMap.ext he,
      ← mul_assoc,show star (boundedOp T) * boundedOp T = 1 from (shift_unit ht).1,one_mul]
  rw [hb]
  exact hB

theorem shift_tail (ha : SqrtTail x 0 ν l M A) :
    SqrtTail (x+u) 0 ν l M (Flow.pull (boundedOp T) A) := by
  have h := shift_unit ht
  refine ⟨ha.pos,ha.one,(pull_norm h _).trans ha.norm,fun z hz => ?_⟩
  obtain ⟨B,hB,he⟩ := ha.approx z hz
  refine ⟨_,shift_local ht hB,?_⟩
  rw [← map_sub]
  exact (pull_norm h _).trans he

theorem shift_signal (ha : Detector (ground L H θ N) (ground L H θ n) x ν l M A) :
    Detector (ground L H θ N) (ground L H θ n) (x+u) ν l M (Flow.pull (boundedOp T) A) := by
  refine ⟨⟨fun v hv => ?_,fun v hv => ?_⟩,by rw [pull_star,ha.symm],shift_tail ht ha.tail⟩
  · rw [Flow.pull_apply,mul_apply_eq_comp,mul_apply_eq_comp,
      show A (boundedOp T v) = 0 from ha.kills _ (shift_zero ht hv),map_zero]
  · rw [Flow.pull_apply,mul_apply_eq_comp,mul_apply_eq_comp]
    exact shift_back ht (ha.acts _ (shift_zero ht hv))

theorem shift_link {a C : ℝ} {U : EndC L H} (hu : Link θ a C U) :
    Flow.pull (star U) (Flow.pull (boundedOp T) A) =
      Flow.pull (boundedOp T) (Flow.pull (star U) A) := by
  have he := (hu.commutes u T ht).eq
  have hs : Commute (boundedOp T) (star U) := by
    change boundedOp T * star U = star U * boundedOp T
    conv_lhs => rw [← one_mul (boundedOp T),← show star U * U = 1 from hu.unitary.1,
      mul_assoc (star U) U,← he,mul_assoc,mul_assoc,show U * star U = 1 from hu.unitary.2,mul_one]
  simp only [Flow.pull_apply,star_star,mul_assoc]
  have ht' := congrArg star hs.eq
  rw [star_mul,star_mul,star_star] at ht'
  rw [← mul_assoc U,ht',mul_assoc,hs.eq]

end MetricPath
end FCI.Box
