module

public import FCI.CellPair

/-!
# Both orders of an upper-band and a pair detection
-/

@[expose] public section
noncomputable section
open Real Finset MeasureTheory
open scoped InnerProductSpace
namespace FCI.Box
open Fock _root_.FCI.Frame

variable {L H : ℕ} [NeZero L] [NeZero H]

def crossCell (t : Twist) (x : Cell L H) (v : Space L H) :=
  ∫ z in tile 1 1 0, intensity none z * excessCost t (hit t x none z v)

def pairAgain (t : Twist) (x : Cell L H) (R : ℝ) (v : Space L H) :=
  ∫ z in tile 1 1 0, intensity none z * farPair t x R (hit t x none z v)

def pairRetained (t : Twist) (R : ℝ) (v : Space L H) :=
  ∑ x, pairAgain t x R v

omit [NeZero L] [NeZero H] in
theorem cross_integral (t : Twist) (x : Cell L H) (v : Space L H) :
    IntegrableOn (fun z => intensity none z * excessCost t (hit t x none z v)) (tile 1 1 0) :=
  ((intensity_cont none).mul ((energy_cont (high L H t)).comp
    (hit_cont t x none v))).continuousOn.integrableOn_compact (compact_tile ..)

theorem again_integral (t : Twist) (x : Cell L H) (R : ℝ) (v : Space L H) :
    IntegrableOn (fun z => intensity none z * farPair t x R (hit t x none z v)) (tile 1 1 0) :=
  ((intensity_cont none).mul ((farPair_cont t x R).comp
    (hit_cont t x none v))).continuousOn.integrableOn_compact (compact_tile ..)

theorem distant_pair (t : Twist) (x : Cell L H) (R : ℝ) (v : Space L H) :
    distant t x R none v ≤ pairAgain t x R v + crossCell t x v := by
  have hi : IntegrableOn (fun z => intensity none z * far t x R (hit t x none z v))
      (tile 1 1 0) := ((intensity_cont none).mul ((far_cont t x R).comp
    (hit_cont t x none v))).continuousOn.integrableOn_compact (compact_tile 1 1 0)
  have hp := again_integral t x R v
  have hc := cross_integral t x v
  rw [pairAgain,crossCell,← integral_add hp hc]
  apply integral_mono hi (hp.add hc)
  intro z
  simpa only [Pi.add_apply,mul_add,Function.comp_apply] using
    mul_le_mul_of_nonneg_left (far_le t x R (hit t x none z v)) (intensity_nn none z)

theorem pair_high (t : Twist) (v : Space L H) :
    (⟪pairOp L H t v,high L H t v⟫_ℂ).re = ∑ x, crossCell t x v := by
  rw [pair_symm t]
  simp only [pairOp,LinearMap.sum_apply,inner_sum,Complex.re_sum,piece_re,hit_high]
  rfl

theorem cross_count (t : Twist) (v : Space L H) :
    ∑ x, crossCell t x v = ∑ i, contact t (mode ((1-lower L H t) i) v) := by
  simp_rw [← pairCell_sum]
  rw [sum_comm (s := (univ : Finset (Orb (Cell L H))))]
  refine sum_congr rfl fun x _ => ?_
  let f := fun i z => intensity none z * ‖hit t x none z (mode ((1-lower L H t) i) v)‖^2
  have hi (i) (_ : i ∈ univ) : IntegrableOn (f i) (tile 1 1 0) := event_int ..
  simp_rw [pairCell_eq]
  rw [← integral_finsetSum _ (f := f) hi]
  simp only [f,crossCell,excessCost,(lower_proj t).compl.count,mul_sum,pair_mode]

end FCI.Box
