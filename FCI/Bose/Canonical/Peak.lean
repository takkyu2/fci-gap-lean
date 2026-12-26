module

public import FCI.Bose.Canonical.Bump

/-!
# A uniform point evaluation from the integral over one centred tile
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

theorem tent_estimate (x u : ℂ) :
    ‖tent u • analytic t v x u‖ ≤
      tent u * (mass t v x / 2) + mass t v (x+u) * (9/2) := by
  by_cases hu : inset ≤ ‖u‖
  · rw [show tent u = 0 from max_eq_left (sub_nonpos.mpr hu),zero_smul,norm_zero,zero_mul,zero_add]
    unfold mass; positivity
  have ht : ‖u‖ ≤ 1 := (not_le.mp hu).le.trans (min_le_left ..)
  have ha : ‖analytic t v x u‖ ≤ 3 * (‖removed t v x‖ * ‖removed t v (x+u)‖) := by
    have he := direct_norm t v x (x+u)
    rw [direct_translate,norm_smul,Real.norm_eq_abs,abs_of_pos (bell_pos ..),add_sub_cancel_left] at he
    apply le_of_mul_le_mul_left _ (bell_pos 1 u)
    rw [← mul_assoc]
    refine he.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [bell,bell]
    have hh : -(1/2:ℝ)*‖u‖^2 ≤ -1*‖u‖^2+1 := by nlinarith [norm_nonneg u]
    refine (exp_le_exp.mpr hh).trans ?_
    rw [exp_add]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.exp_one_lt_d9]) (exp_pos _).le
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (tent_nn _)]
  have hb : tent u ≤ 1 := max_le zero_le_one
    ((sub_le_self _ (norm_nonneg _)).trans (min_le_left ..))
  have h : ‖analytic t v x u‖ ≤ mass t v x/2 + mass t v (x+u)*(9/2) := by
    unfold mass
    linarith only [ha,sq_nonneg (‖removed t v x‖-3*‖removed t v (x+u)‖)]
  exact (mul_le_mul_of_nonneg_left h (tent_nn u)).trans (by
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_of_le_one_left (by unfold mass; positivity) hb))

theorem peak (x : ℂ) :
    stake * mass t v x ≤ 9 * ∫ u in patch, mass t v (x+u) := by
  have he := norm_integral_le_integral_norm (μ:=volume.restrict patch)
    (fun u => tent u • analytic t v x u)
  rw [tent_mean (analytic_diff t v x),analytic_zero,norm_smul,Real.norm_eq_abs,abs_of_pos stake_pos,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ mass t v x from sq_nonneg _)] at he
  have ht : IntegrableOn tent patch := tent_cont.continuousOn.integrableOn_compact (compact_tile ..)
  have hm : IntegrableOn (fun u => mass t v (x+u)) patch :=
    ((mass_cont t v).comp (continuous_const.add continuous_id)).continuousOn.integrableOn_compact
      (compact_tile ..)
  have h := he.trans (integral_mono (tent_int (analytic_diff t v x).continuous).integrableOn.norm
    ((ht.mul_const _).add (hm.mul_const _)) (tent_estimate t v x))
  simp only [Pi.add_apply] at h
  rw [integral_add (ht.mul_const _) (hm.mul_const _),integral_mul_const,integral_mul_const,
    setIntegral_eq_integral_of_forall_compl_eq_zero (s:=patch) (f:=tent) (fun _ => tent_off),
    ← stake] at h
  linarith only [h]

end FCI.Bose.Canonical
