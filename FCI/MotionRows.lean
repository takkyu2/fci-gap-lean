module

public import FCI.MotionDrive

/-!
# The moving torus unitary implements translation on every coherent row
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

def free (L H : ℕ) (θ : Twist) (z : ℂ) :=
  fun p : Index L H => mRow (isometryData θ) p z

omit [NeZero L] [NeZero H] in
theorem free_fourier :
    free L H θ z = (fun p => basisRow θ p z) ᵥ* (U L H θ)ᴴ := by
  funext p
  simp only [free,mRow_decomp,isometryData,atten,Complex.ofReal_one,one_mul]
  rfl

omit [NeZero L] [NeZero H] in
theorem basis_beam (p : Cell L H) (i : Fin 2) :
    basisRow θ (p,i) z = (scale L H:ℂ) * rowAt (momentum θ p) z i := by
  simp only [basisRow,rowAt,beam,momentum,mul_assoc]

omit [NeZero L] [NeZero H] in
theorem block_row (A : Cell L H → Two) (p : Cell L H) (j : Fin 2) :
    ((fun i => basisRow θ i z) ᵥ* blocks A) (p,j) =
      (scale L H:ℂ) * (rowAt (momentum θ p) z ᵥ* A p) j := by
  rw [vecMul,dotProduct,Fintype.sum_prod_type,sum_eq_single p]
  · simp only [blocks,of_apply,ite_true,basis_beam,vecMul,dotProduct,mul_sum,mul_assoc]
  · intro b _ hb
    simp [blocks,hb]
  · simp

theorem moving_block :
    (fun p => basisRow (angle L H θ u) p z) ᵥ*
        blocks (fun p : Cell L H => lift (momentum θ p) u) =
      shiftAmp u z • (fun p => basisRow θ p (z+u)) := by
  funext ⟨p,j⟩
  rw [block_row,moved_momentum,lift_row,Pi.smul_apply,Pi.smul_apply,basis_beam,
    smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem free_travel :
    free L H (angle L H θ u) z ᵥ* travel L H θ u = shiftAmp u z • free L H θ (z+u) := by
  rw [free_fourier,free_fourier,travel,between,← vecMul_vecMul,← vecMul_vecMul,
    vecMul_vecMul _ (U _ _ _)ᴴ,Box.unitary',vecMul_one,moving_block,smul_vecMul]

omit [NeZero L] [NeZero H] in
theorem free_diff (p : Index L H) :
    Differentiable ℂ (fun z => free L H θ z p) := mRow_diff (isometryData θ) p

def first (L H : ℕ) (θ : Twist) (z : ℂ) :=
  fun p => deriv (fun w => free L H θ w p) z

theorem first_travel :
    first L H (angle L H θ u) z ᵥ* travel L H θ u =
      shiftAmp u z • (first L H θ (z+u) - conj u • free L H θ (z+u)) := by
  funext p
  have h : HasDerivAt (fun w => (free L H (angle L H θ u) w ᵥ* travel L H θ u) p)
      ((first L H (angle L H θ u) z ᵥ* travel L H θ u) p) z :=
    HasDerivAt.fun_sum (A := fun i w => free L H (angle L H θ u) w i * travel L H θ u i p)
      fun i _ => (((free_diff _ i z).hasDerivAt).mul_const _)
  simp only [free_travel,Pi.smul_apply,smul_eq_mul] at h
  have ha : HasDerivAt (shiftAmp u) (shiftAmp u z * -conj u) z := by
    unfold shiftAmp
    simpa only [mul_one] using! ((((hasDerivAt_id' z).const_mul (-conj u)).sub_const
      (((‖u‖^2:ℝ):ℂ)/2)).cexp)
  have hh := ha.mul (((free_diff θ p (z+u)).hasDerivAt).comp z ((hasDerivAt_id' z).add_const u))
  rw [h.unique hh]
  simp only [Function.comp_def,Pi.smul_apply,Pi.sub_apply,first,smul_eq_mul]
  ring

end Motion
end FCI.Box
