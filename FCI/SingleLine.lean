module

public import FCI.OddLeg

/-!
# The one-contraction form, with its sign

The weight on the contracted line is not included in singleLine.
In particular the form itself has no positivity assumption.
-/

@[expose] public section
noncomputable section
open Finset
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock

variable {L H : ℕ} (t : Deformation)

def singleLine (v : Space L H) (i j : Index L H) :=
  -atten t j * (⟪contracted t i j v,leg t i (down t j v)⟫_ℂ).re

def singleCost (v : Space L H) := ∑ i, ∑ j, singleLine t v i j

def pairCost (v : Space L H) := (∑ i, ∑ j, ‖contracted t i j v‖^2)/2

variable [NeZero L] [NeZero H]

theorem two_down (i j : Index L H) (v : Space L H) :
    down t i (down t j (mOperator L H t v)) =
      mOperator L H t (down t i (down t j v)) -
      (atten t i:ℂ) • leg t i (down t j v) +
      (atten t j:ℂ) • leg t j (down t i v) +
      (dd t i j:ℂ) • contracted t i j v := by
  rw [down_pair,map_sub,down_pair,map_smul,eq_sub_of_add_eq (leg_down t j i v),
    contracted_flip t i j,smul_sub,smul_neg,smul_neg,dd_symm,dd,Complex.ofReal_mul,mul_smul]
  abel

theorem down_scalar (v : Space L H) (i j : Index L H) :
    dd t i j * (⟪contracted t i j v,down t i (down t j (mOperator L H t v))⟫_ℂ).re =
    dd t i j * (⟪contracted t i j v,mOperator L H t (down t i (down t j v))⟫_ℂ).re +
      (atten t i ^ 2 * singleLine t v i j + atten t j ^ 2 * singleLine t v j i) +
      dd t i j ^ 2 * ‖contracted t i j v‖^2 := by
  have h (w : Space L H) : (⟪w,w⟫_ℂ).re = ‖w‖^2 :=
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) w).symm
  rw [two_down,singleLine,singleLine,contracted_flip t i j,inner_neg_left,Complex.neg_re]
  simp only [inner_add_right,inner_sub_right,inner_smul_right,Complex.add_re,Complex.sub_re,
    Complex.re_ofReal_mul,h,dd]
  ring

theorem leg_square (v : Space L H) (i : Index L H) :
    ‖leg t i v‖^2 = ∑ j, (atten t j ^ 2 * ‖contracted t i j v‖^2 + singleLine t v i j) := by
  have h (w : Space L H) : (⟪w,w⟫_ℂ).re = ‖w‖^2 :=
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) w).symm
  rw [← h]
  conv_lhs => arg 1; lhs; rw [leg]
  simp only [sum_inner,inner_smul_left,Complex.conj_ofReal,up,
    LinearMap.adjoint_inner_left,Complex.re_sum,Complex.re_ofReal_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [eq_sub_of_add_eq (leg_down t i j v),inner_sub_right,inner_smul_right,
    Complex.sub_re,Complex.re_ofReal_mul,h,singleLine]
  ring

end FCI.Box
