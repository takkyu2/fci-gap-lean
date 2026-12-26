module

public import FCI.Bose.Canonical.Summed

/-!
# Folding the weighted second detection without dropping a winding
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

def localContact (x : ℂ) := ∫ u, nearWeight u * mass t v (x+large u)
def windowAt (L H : ℕ) (x y : ℂ) := 99/100 * wrapped L H (1/8192) (small (y-x))

theorem windowAt_nn (L H : ℕ) (x y : ℂ) : 0 ≤ windowAt L H x y :=
  mul_nonneg (by norm_num) (tsum_nonneg fun _ => (bell_pos ..).le)

theorem localContact_nn (x : ℂ) : 0 ≤ localContact t v x :=
  integral_nonneg (fun _ => mul_nonneg (near_pos _).le (sq_nonneg _))

variable [NeZero L] [NeZero H]

theorem local_folding (x : ℂ) :
    localContact t v x = weight * ∫ y in dom L H, windowAt L H x y * mass t v y := by
  let f := fun y => 99/100 * bell (1/8192) (small (y-x)) * mass t v y
  have hi : Integrable f := by
    obtain ⟨M,hM,h⟩ := bound_removed t v
    have hc : Continuous f := (continuous_const.mul
      ((bell_cont _).comp (small_cont.comp (continuous_id.sub (continuous_const (y := x)))))).mul (mass_cont t v)
    refine ((((bell_int (show (0:ℝ) < 1/16384 by norm_num)).comp_sub_right x).const_mul
      (99/100)).mul_const (M^2)).mono' hc.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    have he : bell (1/8192) (small (y-x)) = bell (1/16384) (y-x) := by
      rw [bell,bell,norm_small]; ring_nf
    simp only [f,he,mass,Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (bell_pos ..).le) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h y) 2)
      (mul_nonneg (by norm_num) (bell_pos ..).le)
  have hs (y : ℂ) : HasSum (fun j => f (y+periods (2*L) H j)) (windowAt L H x y * mass t v y) := by
    refine (((wrapped_sum (show (0:ℝ)<1/8192 by norm_num) L H (small (y-x))).mul_left
      (99/100)).mul_right (mass t v y)).congr_fun fun j => ?_
    simp only [f,mass_move,add_sub_right_comm y _ x,small_add]
    rfl
  rw [dom,fold_plane (2*L) H hi hs,← integral_add_left_eq_self f x,
    integral_large (fun u => f (x+u)),smul_eq_mul,localContact]
  simp only [nearWeight,f,add_sub_cancel_left,small_large,mul_assoc,integral_const_mul]
  ring

theorem local_upper (h : ∀ z, 99/100 * wrapped L H (1/8192) z ≤ 1) (x : ℂ) :
    localContact t v x ≤ contact t v := by
  rw [local_folding,contact]
  apply mul_le_mul_of_nonneg_left _ weight_pos.le
  exact integral_mono_of_nonneg
    (Eventually.of_forall fun y => mul_nonneg (windowAt_nn ..) (sq_nonneg _))
    (mass_int t v) (Eventually.of_forall fun _ =>
      mul_le_of_le_one_left (sq_nonneg _) (h _))

end FCI.Bose.Canonical
