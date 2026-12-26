module

public import FCI.Kubo
public import Mathlib.Topology.Instances.Matrix

/-!
# Resolvent identity for a switched perturbation

In the limit only the derivative of the resolvent on excited states
enters. A regular inverse at zero is used to prove its continuity.
-/

@[expose] public section
noncomputable section
open Matrix Filter Topology
namespace FCI.Berry

variable {U : Type*} [Fintype U] [DecidableEq U]

def regular (H P : Matrix U U ℂ) (η : ℝ) := (shift (H+P) η)⁻¹ - P

omit [Fintype U] in
theorem shift_zero (H : Matrix U U ℂ) : shift H 0 = H := by simp [shift]
theorem regular_zero (H P : Matrix U U ℂ) : regular H P 0 = reduced H P := by
  rw [regular,shift_zero,reduced]

omit [Fintype U] in
theorem shift_cont (H : Matrix U U ℂ) : Continuous (shift H) := by
  unfold shift
  fun_prop

namespace Kernel

variable {H P : Matrix U U ℂ} (h : Kernel H P)
include h

theorem regular_cont : ContinuousAt (regular H P) 0 := by
  apply ContinuousAt.sub _ continuousAt_const
  apply (continuousAt_matrix_inv (shift (H+P) 0) _).comp (shift_cont _).continuousAt
  rw [shift_zero]
  change ContinuousAt (fun z : ℂ => Ring.inverse z) (H+P).det
  simp_rw [Ring.inverse_eq_inv]
  exact continuousAt_inv₀ h.nonsingular.ne_zero

theorem nearby : ∀ᶠ η : ℝ in 𝓝 0, IsUnit (shift (H+P) η).det := by
  simp only [isUnit_iff_ne_zero]
  exact (shift_cont (H+P)).matrix_det.continuousAt.eventually_ne
    (by rw [shift_zero]; exact h.nonsingular.ne_zero)

theorem shifted {η : ℝ} (hn : η ≠ 0) (hi : IsUnit (shift (H+P) η).det) :
    IsUnit (shift H η).det := by
  rw [← isUnit_iff_isUnit_det,← mulVec_injective_iff_isUnit] at *
  intro a b he
  have hp := congrArg P.mulVec he
  have hh : P * shift H η = -(Complex.I*(η:ℂ)) • P := by
    rw [shift,Matrix.mul_sub,h.kill',Matrix.mul_smul,Matrix.mul_one,zero_sub,neg_smul]
  have hc : -(Complex.I*(η:ℂ)) ≠ 0 := by simp [hn]
  simp only [mulVec_mulVec,hh,smul_mulVec] at hp
  have hf := smul_right_injective _ hc hp
  apply hi
  rw [show shift (H+P) η = shift H η + P by unfold shift; abel,add_mulVec,
    add_mulVec,he,hf]

theorem shift_mul {η : ℝ} (hi : IsUnit (shift (H+P) η).det)
    {Y : Matrix U U ℂ} (hy : P * Y = 0) :
    shift H η * (regular H P η * Y) = Y := by
  let A := shift (H+P) η
  have hh : P * A = A * P := by
    unfold A shift
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,h.kill,h.kill',
      Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_one]
  have he : P * A⁻¹ = A⁻¹ * P := by
    calc
      _ = A⁻¹ * (A * P) * A⁻¹ := by
        rw [← Matrix.mul_assoc,nonsing_inv_mul _ hi,Matrix.one_mul]
      _ = _ := by rw [← hh,Matrix.mul_assoc,Matrix.mul_assoc,mul_nonsing_inv _ hi,Matrix.mul_one]
  rw [show shift H η = A-P by unfold A shift; abel,regular,Matrix.sub_mul _ P Y,hy,sub_zero,
    Matrix.sub_mul,← Matrix.mul_assoc,mul_nonsing_inv _ hi,Matrix.one_mul,
    ← Matrix.mul_assoc,he,Matrix.mul_assoc,hy,Matrix.mul_zero,sub_zero]

theorem resolvent {η : ℝ} (hn : η ≠ 0) (hi : IsUnit (shift (H+P) η).det)
    {Y : Matrix U U ℂ} (hy : P * Y = 0) :
    (shift H η)⁻¹ * Y = reduced H P * Y +
      (Complex.I*(η:ℂ)) • (regular H P η * (reduced H P * Y)) := by
  have he : P * (reduced H P * Y) = 0 := by
    rw [← Matrix.mul_assoc,h.proj_reduced,Matrix.zero_mul]
  have hh : shift H η * (reduced H P * Y) =
      Y - (Complex.I*(η:ℂ)) • (reduced H P * Y) := by
    rw [shift,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,← Matrix.mul_assoc,
      h.H_reduced,Matrix.sub_mul,Matrix.one_mul,hy,sub_zero]
  apply ((isUnit_iff_isUnit_det _).mpr (h.shifted hn hi)).mul_right_inj.mp
  rw [← Matrix.mul_assoc,mul_nonsing_inv _ (h.shifted hn hi),Matrix.one_mul,
    Matrix.mul_add,hh,Matrix.mul_smul,h.shift_mul hi he,sub_add_cancel]

end Kernel
end FCI.Berry
