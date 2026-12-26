module

public import FCI.MotionGram

/-!
# Extending the moving line to a unitary on both physical orbitals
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
variable (k : Twist) (u v z w : ℂ)

def partner (B : Two) := (Bᴴ).adjugate
def lift (k : Twist) (u : ℂ) := relay k u + partner (relay k u)

theorem partner_mul (A B : Two) : partner (A*B) = partner A * partner B := by
  rw [partner,conjTranspose_mul,adjugate_mul_distrib]
  rfl

theorem partner_proj : partner (proj k) = 1 - proj k := by
  have hp : Projector (proj k) := P_proj ..
  have ht : (proj k).trace = 1 := P_trace ..
  rw [trace_fin_two] at ht
  rw [partner,hp.symm,adjugate_fin_two]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> linear_combination ht

theorem partner_left : proj (k+kick u) * partner (relay k u) = 0 := by
  have h := congrArg partner (relay_left k u)
  rw [partner_mul,partner_proj,Matrix.sub_mul,Matrix.one_mul] at h
  exact sub_eq_self.mp h

theorem partner_right : partner (relay k u) * proj k = 0 := by
  have h := congrArg partner (relay_right k u)
  rw [partner_mul,partner_proj,Matrix.mul_sub,Matrix.mul_one] at h
  exact sub_eq_self.mp h

theorem lift_left : proj (k+kick u) * lift k u = relay k u := by
  rw [lift,Matrix.mul_add,relay_left,partner_left,add_zero]

theorem lift_right : lift k u * proj k = relay k u := by
  rw [lift,Matrix.add_mul,relay_right,partner_right,add_zero]

theorem lift_row : rowAt (k+kick u) z ᵥ* lift k u = shiftAmp u z • rowAt k (z+u) := by
  conv_lhs => rw [← project,vecMul_vecMul,lift_left,relay_apply]

theorem lift_zero : lift k 0 = 1 := by
  rw [lift,relay_id,partner_proj,add_sub_cancel]

theorem lift_comp (ha : areaPhase v u = 1) :
    lift (k+kick u) v * lift k u = lift k (u+v) := by
  have hh : relay (k+kick u) v * partner (relay k u) = 0 := by
    rw [← relay_right (k+kick u) v,Matrix.mul_assoc,partner_left,Matrix.mul_zero]
  have hg : partner (relay (k+kick u) v) * relay k u = 0 := by
    rw [← relay_left k u,← Matrix.mul_assoc,partner_right,Matrix.zero_mul]
  rw [lift,lift,lift,Matrix.mul_add,Matrix.add_mul,Matrix.add_mul,hh,hg,zero_add,add_zero,
    ← partner_mul,relay_comp k u v ha]

theorem lift_adjoint : (lift k u)ᴴ = lift (k+kick u) (-u) := by
  rw [lift,lift,conjTranspose_add,partner,adjugate_conjTranspose,relay_adjoint]
  rfl

theorem lift_isometry : (lift k u)ᴴ * lift k u = 1 := by
  rw [lift_adjoint,lift_comp _ _ _ (opposite _),add_neg_cancel,lift_zero]

theorem lift_coisometry : lift k u * (lift k u)ᴴ = 1 :=
  mul_eq_one_comm.mp (lift_isometry k u)

end Motion
end FCI.Box
