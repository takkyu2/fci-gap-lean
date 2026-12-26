module

public import FCI.MotionInterior

/-!
# Onsite phase rotations preserve every local algebra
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

open Flow

omit [NeZero L] [NeZero H]

def countAt (x : Cell L H) := ∑ i : Fin 2, bilinear (x,i) (x,i)

theorem count_local {S : Finset (Cell L H)} {x : Cell L H} (h : x ∈ S) :
    Supported (sites S) 0 (countAt x) := Supported.sum fun i _ => bilinear_support h h i i

theorem count_norm (x : Cell L H) : ‖countAt x‖ ≤ 2 := by
  refine (norm_sum_le ..).trans ((sum_le_sum (fun i _ =>
    bilinear_bound (x,i) (x,i))).trans_eq ?_)
  simp

def rotations (q : Cell L H → ℂ) := ∑ x, q x • countAt x

theorem from_diagonal (q : Cell L H → ℂ) :
    dOp (Matrix.diagonal (fun i : Index L H => q i.1)) = rotations q := by
  rw [dOp_sum]
  have he (i : Index L H) : (∑ j, Matrix.diagonal (fun i : Index L H => q i.1) i j •
      bilinear i j) = q i.1 • bilinear i i := by
    rw [sum_eq_single i]
    · rw [diagonal_apply_eq]
    · intro j _ hj
      rw [diagonal_apply_ne _ (Ne.symm hj)]
      exact zero_smul ℂ (bilinear i j)
    exact fun hi => (hi (mem_univ i)).elim
  simp only [he,Fintype.sum_prod_type,rotations,countAt,smul_sum]

theorem rot_preserve (q : Cell L H → ℂ) {S : Finset (Cell L H)} {A : EndC L H}
    (ha : Supported (sites S) 0 A) :
    Supported (sites S) 0 (adjointAction (rotations q) A) := by
  rw [rotations,Radius.action_sum]
  refine Supported.sum fun x _ => ?_
  by_cases h : x ∈ S
  · exact Radius.action_preserves ((count_local h).smul _) ha
  have he := ((count_local (mem_singleton_self x)).smul (q x)).commute ha
    (sites_disjoint (disjoint_singleton_left.mpr h))
  rw [action,he.eq,sub_self]
  exact Supported.zero _ _

def affine (v : ℂ) (x : Cell L H) := skew (Z (loc x)) v

theorem rotation_skew :
    star (rotations (affine v : Cell L H → ℂ)) = -rotations (affine v) := by
  rw [← from_diagonal,dOp_adj,← dOp_neg]
  congr 1
  ext i j
  by_cases h : i = j
  · subst j
    simp [affine,skew,← starRingEnd_apply,sub_eq_add_neg,mul_comm]
  simp [h,Ne.symm h]

theorem current_rotations (s : ℝ) :
    current L H θ v s =
    rotations (affine v) + dOp (hop L H (angle L H θ (s*v)) v) := by
  rw [current,force,dOp_add,← from_diagonal]
  rfl

end Motion
end FCI.Box
