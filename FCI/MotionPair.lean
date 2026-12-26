module

public import FCI.MotionFock

/-!
# Magnetic covariance of the two-leg annihilator and of the torus contact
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

open Flow Screen

variable {θ u} {T : EndC L H} (h : Acts T (travel L H θ u))

omit [NeZero L] [NeZero H] in
theorem bx_iso (θ : Twist) (w : Space L H) :
    bx L H (isometryData θ) z w =
      mode (free L H θ z) (mode (first L H θ z) w) := by
  simp only [bx,mModes,jets,iteratedDeriv_one,iteratedDeriv_zero]
  rfl

omit [NeZero L] [NeZero H] in
theorem intensity_move (u : ℂ) :
    intensity none z * (‖shiftAmp u z‖^2)^2 = intensity none (z+u) := by
  rw [amplitude_sq,mul_pow,← pow_mul,show 2*2=4 from rfl,env_four,intensity,intensity,
    ← exp_nat_mul,mul_assoc,← mul_assoc (exp _),← exp_add]
  simp [add_comm u z]

include h

theorem pair_move (w : Space L H) :
    bx L H (isometryData (angle L H θ u)) z (T w) =
      shiftAmp u z ^ 2 • T (bx L H (isometryData θ) (z+u) w) := by
  rw [bx_iso,bx_iso,h.mode,h.mode,free_travel,first_travel]
  have hs (a : ℂ) (f : Index L H → ℂ) : mode (a • f) = a • mode f := by
    simp only [mode,Pi.smul_apply,smul_eq_mul,smul_sum,mul_smul]
  have ht (f g : Index L H → ℂ) : mode (f-g) = mode f - mode g := by
    simp only [mode,Pi.sub_apply,sub_smul,sum_sub_distrib]
  simp only [hs,ht,LinearMap.smul_apply,LinearMap.sub_apply,map_smul,map_sub,mode_self,
    smul_zero,sub_zero,sq,mul_smul]

theorem pairing_move (w x : Space L H) :
    pairing (isometryData (angle L H θ u)) (T w) (T x) z =
      pairing (isometryData θ) w x (z+u) := by
  simp only [pairing,pair_move z h,inner_smul_left,inner_smul_right,h.inner,← mul_assoc]
  congr 1
  rw [mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,← Complex.ofReal_mul,
    intensity_move]

theorem contact_move :
    Flow.pull T (boundedOp (mOperator L H (isometryData (angle L H θ u)))) =
      boundedOp (mOperator L H (isometryData θ)) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro w
  rw [Flow.pull_apply,mul_apply_eq_comp,mul_apply_eq_comp,
    ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  simp only [boundedOp,LinearMap.coe_toContinuousLinearMap',pair_inner,fun z => pairing_move z h]
  exact tile_shift L H (pairing_twist _ w x) u

end Motion
end FCI.Box
