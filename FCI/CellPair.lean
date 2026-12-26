module

public import FCI.PairLift

/-!
# Cross terms involving an upper-band hit
-/

@[expose] public section
noncomputable section
open Real Finset MeasureTheory
open scoped InnerProductSpace
namespace FCI.Box
open Fock _root_.FCI.Frame

variable {L H : ℕ}

def pairCell (t : Twist) (x : Cell L H) := energy (piece t x none)

def farPair [NeZero L] [NeZero H] (t : Twist) (u : Cell L H) (R : ℝ) (v : Space L H) :=
  ∑ x, if sep u x ≤ R then 0 else pairCell t x v

theorem pairCell_eq (t : Twist) (x : Cell L H) (v : Space L H) :
    pairCell t x v = ∫ z in tile 1 1 0, intensity none z * ‖hit t x none z v‖^2 := by
  rw [pairCell,energy,piece_re]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => congrArg (_ * ·)
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm)

theorem pairCell_nn (t : Twist) (x : Cell L H) (v : Space L H) : 0 ≤ pairCell t x v := by
  rw [pairCell_eq]
  exact integral_nonneg fun _ => mul_nonneg (intensity_nn ..) (sq_nonneg _)

theorem cell_split (t : Twist) (x : Cell L H) (v : Space L H) :
    cellCost t x v = pairCell t x v + ∑ i : Fin 2, leakage t v x i := by
  rw [← cell_energy,energy,localOp,Fintype.sum_option,LinearMap.add_apply,
    inner_add_right,Complex.add_re,LinearMap.sum_apply,inner_sum,Complex.re_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
  rw [piece_single]
  exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

variable [NeZero L] [NeZero H]

theorem pairCell_sum (t : Twist) (v : Space L H) : ∑ x, pairCell t x v = contact t v := by
  rw [← pair_energy]
  simp only [pairCell,energy,pairOp,LinearMap.sum_apply,inner_sum,Complex.re_sum]

theorem far_le (t : Twist) (u : Cell L H) (R : ℝ) (v : Space L H) :
    far t u R v ≤ farPair t u R v + excessCost t v := by
  rw [far,farPair,excessCost,(lower_proj t).compl.count,Fintype.sum_prod_type
    (fun i => ‖mode ((1-lower L H t) i) v‖^2),← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [cell_split]
  split
  · exact add_nonneg le_rfl (sum_nonneg fun _ _ => sq_nonneg _)
  · exact le_rfl

theorem farPair_le (t : Twist) (u : Cell L H) (R : ℝ) (v : Space L H) :
    farPair t u R v ≤ contact t v := by
  rw [← pairCell_sum]
  exact sum_le_sum fun x _ => by split; exact pairCell_nn ..; exact le_rfl

theorem farPair_cont (t : Twist) (u : Cell L H) (R : ℝ) : Continuous (farPair t u R) := by
  apply continuous_finsetSum
  intro x _
  by_cases hx : sep u x ≤ R
  · simpa only [hx,ite_true] using (continuous_const : Continuous (fun _ : Space L H => (0:ℝ)))
  · simpa only [hx,ite_false,pairCell] using energy_cont (piece t x none)

theorem distant_single (t : Twist) (x : Cell L H) (R : ℝ) (i : Fin 2) (v : Space L H) :
    distant t x R (some i) v ≤ aux t (mode ((1-lower L H t) (x,i)) v) := by
  rw [distant]
  simp only [hit_single,intensity,setIntegral_const,area,smul_eq_mul,Nat.cast_one]
  apply le_trans (le_of_eq (show _ = far t x R (mode ((1-lower L H t) (x,i)) v) by field_simp))
  have h := far_le t x R (mode ((1-lower L H t) (x,i)) v)
  rw [aux,add_comm]
  exact h.trans (add_le_add_left (farPair_le ..) _)

end FCI.Box
