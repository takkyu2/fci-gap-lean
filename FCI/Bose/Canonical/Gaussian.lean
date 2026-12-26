module

public import FCI.Bose.Canonical.Radial

/-!
# One Gaussian spectator at relative temperature 19/20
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

def countWeight (u : ℂ) := 20/19 * weight * bell (1/19) u

theorem count_pos (u : ℂ) : 0 < countWeight u :=
  mul_pos (mul_pos (by norm_num) weight_pos) (bell_pos ..)

theorem count_int : Integrable countWeight := (bell_int (by norm_num)).const_mul _

theorem count_total : ∫ u, countWeight u = 20 := by
  simp only [countWeight,integral_const_mul,bell_total (by norm_num : (0:ℝ)<1/19),weight]
  have := pi_pos
  field_simp

variable (t : Twist) (v : Full L H K)

def triMean (u : ℂ) := weight * ∫ x in dom L H, triDensity t v x u
def third := ∫ u, countWeight u * triMean t v u

variable [NeZero L] [NeZero H]

theorem count_eq (u : ℂ) : countWeight u * triMean t v u =
    20/19 * weight^2 * gauss (41/57) (fThree t v) (-u) := by
  rw [triMean,density_three,countWeight,gauss,bell,bell,bell,norm_neg]
  rw [show -(41/57)*‖u‖^2 = -(1/19)*‖u‖^2 + -(2/3)*‖u‖^2 by ring,exp_add]
  ring

theorem three_int : Integrable (gauss (41/57) (fThree t v)) := by
  obtain ⟨C,hC,h⟩ := growth_three t v
  refine ((bell_int (show (0:ℝ)<1/19 by norm_num)).mul_const C).mono'
    (gauss_cont (fThree_diff t v).continuous _).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  rw [gauss,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (bell_pos ..).le (sq_nonneg _))]
  refine (mul_le_mul_of_nonneg_left (h u) (bell_pos ..).le).trans_eq ?_
  rw [← mul_assoc,bell,bell,← exp_add]
  ring_nf

theorem count_integrable : Integrable (fun u => countWeight u * triMean t v u) := by
  simp_rw [count_eq]
  exact (three_int t v).comp_neg.const_mul _

theorem third_lower (N : ℕ) : ∑ n ∈ range N, EvenCert.w₃ n * threeMass t v n ≤ third t v := by
  simp only [third,count_eq,integral_const_mul,integral_neg_eq_self]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (gauss_lower (fThree_diff t v) (by norm_num) (three_int t v) N) (by positivity))
  rw [mul_sum]
  refine le_of_eq (sum_congr rfl fun n _ => ?_)
  unfold threeMass Hol.mass weight EvenCert.w₃ EvenCert.t
  have he : ((2*(19/20))/(3-19/20):ℝ)^n / (2/3)^n = 1/(41/57)^n := by
    rw [← div_pow,one_div,← inv_pow]
    norm_num
  have := pi_pos
  rw [div_eq_div_iff (by positivity) (by positivity)] at he
  field_simp
  ring_nf at he ⊢
  rw [← he]
  ring

end FCI.Bose.Canonical
