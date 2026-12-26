module

public import FCI.Contour

/-!
# Action of the contour integral on an eigenvector
-/

@[expose] public section
noncomputable section
open Matrix Real Metric Finset
namespace FCI.Berry

variable {U : Type*} [Fintype U] [DecidableEq U]
    {A : Matrix U U ℂ} {R : ℝ}

theorem Separated.cont (h : Separated R A) (i j : U) :
    ContinuousOn (fun z => (pencil A z)⁻¹ i j) (sphere 0 R) := by
  intro z hz
  have hu := h z (mem_sphere_zero_iff_norm.mp hz)
  have he : ContinuousAt Ring.inverse (pencil A z).det := by
    change ContinuousAt (fun z : ℂ => Ring.inverse z) _
    simp_rw [Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hu.ne_zero
  have hb : Continuous (pencil A) := by unfold pencil; fun_prop
  have hi : ContinuousAt (fun z => (pencil A z)⁻¹) z :=
    (continuousAt_matrix_inv _ he).comp hb.continuousAt
  have hc : Continuous (fun B : Matrix U U ℂ => B i j) :=
    (continuous_apply j).comp (continuous_apply i)
  exact (hc.continuousAt.comp hi).continuousWithinAt

theorem Separated.apply (h : Separated R A) (hr : 0 ≤ R) (v : U → ℂ) (i : U) :
    (contour R A *ᵥ v) i =
    (2*(π:ℂ)*Complex.I)⁻¹ * ∮ z in C(0,R), ((pencil A z)⁻¹ *ᵥ v) i := by
  have hi (j : U) (_ : j ∈ univ) :
      CircleIntegrable (fun z => (pencil A z)⁻¹ i j * v j) 0 R :=
    ((h.cont i j).mul_const (v j)).circleIntegrable hr
  simp only [contour,mulVec,dotProduct,Matrix.of_apply]
  rw [circleIntegral.integral_fun_sum hi,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_assoc]
  exact congrArg _ (show (∮ z in C(0,R), (pencil A z)⁻¹ i j) * v j =
      (∮ z in C(0,R), (pencil A z)⁻¹ i j * v j) from
    (circleIntegral.integral_smul_const (fun z => (pencil A z)⁻¹ i j) (v j) 0 R).symm)

theorem outside_pole {w : ℂ} (hr : 0 ≤ R) (hw : R < ‖w‖) :
    (∮ z in C(0,R), (z-w)⁻¹) = 0 := by
  apply DiffContOnCl.circleIntegral_eq_zero hr
  apply DifferentiableOn.diffContOnCl
  apply (differentiableOn_id.sub_const w).inv
  intro z hz
  exact sub_ne_zero.mpr (fun e => hw.not_ge
    (mem_closedBall_zero_iff.mp (e ▸ closure_ball_subset_closedBall hz)))

theorem Separated.eigen (h : Separated R A) (hr : 0 ≤ R)
    {v : U → ℂ} {w : ℂ} (he : A *ᵥ v = w • v) (hw : ‖w‖ ≠ R) :
    contour R A *ᵥ v = if ‖w‖ < R then v else 0 := by
  funext i
  rw [h.apply hr]
  have hi : Set.EqOn (fun z => ((pencil A z)⁻¹ *ᵥ v) i)
      (fun z => (z-w)⁻¹ • v i) (sphere 0 R) := by
    intro z hz
    have hz' := mem_sphere_zero_iff_norm.mp hz
    have hv : z-w ≠ 0 := sub_ne_zero.mpr (fun h => hw (h ▸ hz'))
    have hh : pencil A z *ᵥ ((z-w)⁻¹ • v) = v := by
      rw [mulVec_smul,pencil,sub_mulVec,smul_mulVec,one_mulVec,he,
        ← sub_smul,inv_smul_smul₀ hv]
    have ht := congrArg ((pencil A z)⁻¹).mulVec hh
    rw [mulVec_mulVec,nonsing_inv_mul _ (h _ hz'),one_mulVec] at ht
    exact congrFun ht.symm i
  rw [circleIntegral.integral_congr hr hi,circleIntegral.integral_smul_const]
  split
  next hl =>
    rw [circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_zero_iff.mpr hl),smul_eq_mul,
      inv_mul_cancel_left₀]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_pos.ne'))
      Complex.I_ne_zero
  next hl =>
    rw [outside_pole hr (lt_of_le_of_ne (not_lt.mp hl) hw.symm),zero_smul,mul_zero]
    rfl

end FCI.Berry
