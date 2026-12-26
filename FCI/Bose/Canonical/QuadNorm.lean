module

public import FCI.Bose.Canonical.Joint

/-!
# The occupied square in two independent relative coordinates
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Twist} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Twist) (v : Full L H K)

theorem ray_norm (x u s : ℂ) :
    ‖fourRay t v 0 s u 1 (small x)‖^2 =
      exp (‖s‖^2 + ‖u‖^2) * quadDen t v x u s := by
  simp only [fourRay,singleField,smul_apply,LinearMap.coe_toContinuousLinearMap',
    triRay,tri,zero_div,mul_one,add_zero,quadDen,removed_eq,row_eq,
    small_add,small_large,LinearMap.smul_apply,map_smul]
  simp only [norm_smul,norm_mul,norm_pow,mul_pow _ _ 2,amplitude_sq,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (env_pos _),
    add_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),exp_zero,exp_add]
  ring

theorem fourRay_centre (u s : ℂ) :
    Continuous (fourRay t v 0 s u 1) :=
  (fourRay_cont t v 0 s u).comp (continuous_const.prodMk continuous_id)

theorem quadMean_ray (u s : ℂ) :
    weight * ‖fourVec t v 0 s u 1‖^2 = exp (‖s‖^2+‖u‖^2) * quadMean t v u s := by
  rw [fourVec,pack_norm L H (fourRay_centre ..)]
  simp only [ray_norm,integral_const_mul,quadMean,mul_left_comm weight]

theorem ray_center_norm [NeZero L] [NeZero H] (u s : ℂ) :
    ‖fourVec t v 0 s u 1‖^2 =
      exp (‖s+u‖^2/4) * ‖shape t v (-(s+u)) (s-u)‖^2 := by
  have h := fourVec_inner t v 0 s u 0 s u 1 1
  have eq (a : Cloud L H K) : ⟪a,a⟫_ℂ = ((‖a‖^2:ℝ):ℂ) := by
    rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]; rfl
  rw [eq,eq,zero_add,Complex.conj_mul',map_one,mul_one,mul_one,zero_sub] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_div,Complex.ofReal_ofNat]
  simpa only [Complex.ofReal_pow,shape] using h

theorem relative_sq (u s : ℂ) :
    ‖s+u‖^2 + ‖s-u‖^2 = 2*(‖s‖^2+‖u‖^2) := by
  simp only [Complex.sq_norm,Complex.normSq_add,Complex.normSq_sub]
  ring

theorem quadMean_relative [NeZero L] [NeZero H] (u s : ℂ) :
    quadMean t v u s = weight * bell (1/4) (-(s+u)) *
      (bell (1/2) (s-u) * ‖shape t v (-(s+u)) (s-u)‖^2) := by
  have h := quadMean_ray t v u s
  rw [ray_center_norm] at h
  apply mul_left_cancel₀ (exp_pos (‖s‖^2+‖u‖^2)).ne'
  rw [← h,bell,bell,norm_neg,show ‖s+u‖^2/4 =
    ‖s‖^2+‖u‖^2 + (-(1/4)*‖s+u‖^2 + -(1/2)*‖s-u‖^2) by linarith [relative_sq u s],
    exp_add,exp_add,exp_add]
  ring

end FCI.Bose.Canonical
