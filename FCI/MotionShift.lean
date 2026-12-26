module

public import FCI.MotionCone
public import FCI.SignalShift

/-!
# Twisted translations of every hopping row, including complement and charge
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

open MetricPath Flow Screen
variable {θ} {a b x : Cell L H} {T : Endom L H}
variable (ht : Implements T (shiftCell a) (border θ a))

def modeRow (A : Hopping (Cell L H)) (i : Index L H) :=
  boundedOp ((create i).comp (mode (A i)))

omit [NeZero L] [NeZero H] in
theorem strand_rows (A : Hopping (Cell L H)) (x : Cell L H) :
    strand A x = ∑ i : Fin 2, modeRow A (x,i) := by
  apply ContinuousLinearMap.ext
  intro w
  simp only [strand,modeRow,boundedOp,LinearMap.coe_toContinuousLinearMap',sum_apply,
    LinearMap.comp_apply,mode_apply,map_sum,map_smul,Fintype.sum_prod_type,smul_apply]
  rfl

def Invariant (θ : Twist) (a : Cell L H) (A : Hopping (Cell L H)) : Prop :=
  ∀ i j, A i j * border θ a j = border θ a i * A (shiftCell a i) (shiftCell a j)

theorem hop_invariant : Invariant θ a (hop L H θ v) :=
  twisted_row θ a (fun p q => omega (p,q) v)

include ht

theorem pull_intertwine {X Y : EndC L H} (he : ∀ w, X (T w) = T (Y w)) :
    Flow.pull (boundedOp T) X = Y := by
  rw [Flow.pull_apply,mul_assoc,
    show X * boundedOp T = boundedOp T * Y from ContinuousLinearMap.ext he,
    ← mul_assoc,show star (boundedOp T) * boundedOp T = 1 from (shift_unit ht).1,one_mul]

theorem move_row {A : Hopping (Cell L H)} (h : Invariant θ a A) (i : Index L H) :
    Flow.pull (boundedOp T) (modeRow A i) = modeRow A (shiftCell a i) := by
  apply pull_intertwine ht
  intro w
  change create i (mode (A i) (T w)) = T (create _ (mode _ w))
  rw [ht.rows (h i),map_smul,ht.raise,← mul_smul,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,border_norm]
  simp

theorem move_strand {A : Hopping (Cell L H)} (h : Invariant θ a A) (x : Cell L H) :
    Flow.pull (boundedOp T) (strand A x) = strand A (x+a) := by
  rw [strand_rows,strand_rows,map_sum]
  exact sum_congr rfl fun i _ => move_row ht h _

theorem move_count (x : Cell L H) :
    Flow.pull (boundedOp T) (countAt x) = countAt (x+a) := by
  rw [countAt,countAt,map_sum]
  refine sum_congr rfl fun i _ => pull_intertwine ht fun w => ?_
  change create (x,i) (ann (x,i) (T w)) = T (create (x+a,i) (ann (x+a,i) w))
  rw [ht.step,map_smul,ht.raise,← mul_smul,Complex.mul_conj,Complex.normSq_eq_norm_sq,border_norm]
  simp [shiftCell_at]

theorem move_iso : Flow.pull (boundedOp T) (iso L H θ) = iso L H θ := by
  rw [iso,map_add]
  congr 1
  · exact pull_intertwine ht fun w => DFunLike.congr_fun
      (MetricPath.covariant (t := isometryData θ) ht).eq.symm w
  change Flow.pull _ (dOp _) = dOp _
  rw [← strands,map_sum]
  exact Fintype.sum_equiv (Equiv.addRight a) _ _ fun x =>
    move_strand ht (twisted_complement θ a) x

end Motion
end FCI.Box
