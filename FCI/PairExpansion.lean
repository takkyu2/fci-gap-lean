module

public import FCI.Contraction

/-!
# Antisymmetric coefficients of the pointwise differentiated contact
-/

@[expose] public section
noncomputable section
open Finset
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets

variable {L H : ℕ} (t : Deformation)

theorem row_decomp_one (j : Index L H) (z : ℂ) :
    deriv (mRow t j) z = ∑ i, (atten t i : ℂ) * deriv (basisRow t i) z * packet t i j := by
  have h : HasDerivAt (fun w => ∑ i, (atten t i : ℂ) * basisRow t i w * packet t i j)
      (∑ i, (atten t i : ℂ) * deriv (basisRow t i) z * packet t i j) z :=
    HasDerivAt.fun_sum fun i _ =>
      (((basis_diff t i z).hasDerivAt.const_mul _).mul_const _)
  rw [← funext (mRow_decomp t j)] at h
  exact h.deriv

theorem modes_expansion (z : ℂ) (v : Space L H) :
    mModes L H t z 0 v = ∑ i, ((atten t i:ℂ)*basisRow t i z) • down t i v := by
  simp only [mModes,jets,iteratedDeriv_zero,mode_apply,mRow_decomp,sum_smul,mul_smul,
    down,smul_sum]
  rw [sum_comm]

theorem modes_expansion_one (z : ℂ) (v : Space L H) :
    mModes L H t z 1 v = ∑ i, ((atten t i:ℂ)*deriv (basisRow t i) z) • down t i v := by
  simp only [mModes,jets,iteratedDeriv_one,mode_apply,row_decomp_one,sum_smul,mul_smul,
    down,smul_sum]
  rw [sum_comm]

def dd (i j : Index L H) := atten t i * atten t j

theorem dd_symm (i j : Index L H) : dd t i j = dd t j i := mul_comm ..

theorem bx_ordered (z : ℂ) (v : Space L H) :
    bx L H t z v = ∑ i, ∑ j, ((dd t i j:ℂ) * (basisRow t i z * deriv (basisRow t j) z)) •
      down t i (down t j v) := by
  rw [bx,LinearMap.comp_apply,modes_expansion,modes_expansion_one]
  simp only [map_sum,map_smul,smul_sum,← mul_smul,dd,Complex.ofReal_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  congr 1
  ring

theorem bx_second (z : ℂ) (v : Space L H) :
    -bx L H t z v = ∑ i, ∑ j, ((dd t i j:ℂ) * (deriv (basisRow t i) z * basisRow t j z)) •
      down t i (down t j v) := by
  rw [bx_ordered,← sum_neg_distrib,sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [dd_symm t j i,mul_comm (basisRow t i z),down_anti t j i,smul_neg]

theorem bx_wedge (z : ℂ) (v : Space L H) :
    (2:ℂ) • bx L H t z v =
      ∑ i, ∑ j, ((dd t i j:ℂ) * wr t i j z) • down t i (down t j v) := by
  simp only [wr,mul_sub,sub_smul,sum_sub_distrib]
  rw [← bx_ordered,← bx_second,two_smul,sub_neg_eq_add]

end FCI.Box
