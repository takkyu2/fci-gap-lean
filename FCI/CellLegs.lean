module

public import FCI.MetricModes

/-!
# The two local legs through a full turn and under metric interpolation
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

namespace MetricPath

variable (t : Deformation) (θ : Twist) (x : Cell L H) (w : ℂ)

def localPairOp (t : Deformation) (x : Cell L H) (w : ℂ) := atCell t x w 0 * atCell t x w 1

theorem localPair_cont : Continuous (localPairOp t x) := (cell_cont t x 0).mul (cell_cont t x 1)

theorem pair_seam [NeZero L] [NeZero H] (s : Site) (v : Space L H) :
    localPairOp t x (w+Z s) v =
      bridge t x s w ^ 2 • localPairOp t (land x s) w v := by
  let A := jets (mLocal t (land x s)) w
  have h₀ : jets (mLocal t x) (w+Z s) 0 = bridge t x s w • A 0 := by
    simp only [A,jets,iteratedDeriv_zero,mLocal_move,mode,smul_sum,mul_smul]
  have h₁ : jets (mLocal t x) (w+Z s) 1 = bridge t x s w •
      (A 1+conj (Z s) • A 0) := by
    simp only [A,jets,iteratedDeriv_zero,iteratedDeriv_one,mLocal_move_one,mode,
      smul_sum,mul_smul,add_smul,sum_add_distrib,smul_add]
  have hz : A 0 (A 0 v) = 0 := mode_self _ _
  change jets _ _ 0 (jets _ _ 1 v) = _ • A 0 (A 1 v)
  rw [h₀,h₁]
  simp only [LinearMap.smul_apply,LinearMap.add_apply,map_smul,map_add,hz,smul_zero,
    add_zero,sq,mul_smul]

theorem pair_global [NeZero L] [NeZero H] (v : Space L H) :
    bx L H t (w+Z (loc x)) v =
      bridge t (0 : Cell L H) (loc x) w ^ 2 • localPairOp t x w v := by
  have he := pair_seam t (0 : Cell L H) w (loc x) v
  rw [land,cellOf_loc,zero_add] at he
  rw [← he,localPairOp,atCell,atCell,show mLocal t (0 : Cell L H) = mRow t from
    funext (mLocal_origin t)]
  rfl

theorem local_one {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (p : Index L H) :
    deriv (mLocal (path θ hs) x p) w =
      ∑ i : Bool, basis s i * deriv (mLocal (edge θ i) x p) w := by
  have hi : HasDerivAt (fun z => ∑ i : Bool, basis s i * mLocal (edge θ i) x p z)
      (∑ i : Bool, basis s i * deriv (mLocal (edge θ i) x p) w) w :=
    HasDerivAt.fun_sum fun i _ => ((mLocal_diff (edge θ i) x p w).hasDerivAt.const_mul _)
  rw [funext (local_eq θ x p hs)]
  exact hi.deriv

theorem atCell_eq {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (n : ℕ) (hn : n ≤ 1) :
    atCell (path θ hs) x w n =
      ∑ i : Bool, basis s i • atCell (edge θ i) x w n := by
  apply ContinuousLinearMap.ext
  intro v
  interval_cases n <;> simp only [atCell,boundedOp,LinearMap.coe_toContinuousLinearMap',
    jets,iteratedDeriv_zero,iteratedDeriv_one,local_eq,local_one,mode_apply,sum_smul,
    mul_smul,sum_apply,smul_apply,smul_sum] <;> rw [sum_comm]

end MetricPath
end FCI.Box
