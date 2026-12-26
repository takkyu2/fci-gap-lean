module

public import FCI.Bose.Canonical.Rotation

/-!
# Integrated factor and absolute convergence after rotation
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

variable [NeZero L] [NeZero H]

theorem kernel4_row (a : ℂ) : Integrable (gauss (10/19) (shape t v a)) := by
  obtain ⟨C,h⟩ := kernel4_bound t v
  refine ((((bell_int (show (0:ℝ)<1/38 by norm_num)).const_mul (bell (1/38) a)).mul_const C).div_const
    (bell (21/76) a)).mono' (gauss_cont (along_second t v a).continuous _).aestronglyMeasurable
      (Eventually.of_forall fun b => ?_)
  rw [le_div_iff₀ (bell_pos ..),mul_comm]
  have hh := h a b
  rw [kernel4,norm_mul,Real.norm_eq_abs,abs_of_pos (bell_pos ..)] at hh
  exact hh

theorem kernel4_outer : Integrable (whole t v (21/76) (10/19)) := by
  obtain ⟨C,h⟩ := kernel4_bound t v
  have hi := bell_int (show (0:ℝ)<1/38 by norm_num)
  have hj : Integrable (Function.uncurry (kernel4 t v)) (volume.prod volume) :=
    ((hi.mul_prod hi).mul_const C).mono' (kernel4_cont t v).aestronglyMeasurable
      (Eventually.of_forall (fun p => h p.1 p.2))
  simpa only [Function.uncurry_apply_pair,kernel4,integral_const_mul,whole] using!
    hj.integral_prod_left

theorem kernel4_shear : Integrable
    (Function.uncurry (fun u a => kernel4 t v a (-a-2*u))) (volume.prod volume) := by
  obtain ⟨C,h⟩ := kernel4_bound t v
  have hi := bell_int (show (0:ℝ)<1/76 by norm_num)
  have hc : Continuous (Function.uncurry (fun u a => kernel4 t v a (-a-2*u))) :=
    (kernel4_cont t v).comp (f := fun p : ℂ × ℂ => (p.2,-p.2-2*p.1)) (by fun_prop)
  refine ((hi.mul_prod hi).mul_const |C|).mono' hc.aestronglyMeasurable
    (Eventually.of_forall (fun p => ?_))
  obtain ⟨u,a⟩ := p
  refine (h a (-a-2*u)).trans ((mul_le_mul_of_nonneg_left (le_abs_self C)
    (mul_nonneg (bell_pos ..).le (bell_pos ..).le)).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)))
  simp only [bell,← exp_add,exp_le_exp]
  have he := norm_add_le a (-a-2*u)
  rw [show a+(-a-2*u) = -(2*u) by ring,norm_neg,norm_mul,Complex.norm_ofNat] at he
  nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 2*‖u‖) he 2,
    sq_nonneg (‖a‖-‖-a-2*u‖)]

def prefactor : ℝ := (20/19*weight)^2 * weight / 4

theorem fourth_integral :
    fourth t v = prefactor * ∫ a, whole t v (21/76) (10/19) a := by
  have he (u s : ℂ) : countWeight u * (countWeight s * quadMean t v u s) =
      ((20/19*weight)^2 * weight) * kernel4 t v (-(s+u)) (s-u) := by
    have h : bell (1/19) u * bell (1/19) s =
        bell (1/38) (-(s+u)) * bell (1/38) (s-u) := by
      simp only [bell,norm_neg,← exp_add]
      congr 1
      linarith [relative_sq u s]
    rw [countWeight,countWeight, mul_assoc ((20/19*weight)^2) weight,← bell_kernel4]
    linear_combination (20/19*weight)^2 * quadMean t v u s * h
  rw [fourth]
  conv_lhs => arg 2; ext u; rw [← integral_const_mul]; simp only [he]
  simp only [integral_const_mul]
  rw [rotate (f := kernel4 t v) (kernel4_shear t v)]
  simp only [kernel4,whole,prefactor,integral_const_mul]
  ring

end FCI.Bose.Canonical
