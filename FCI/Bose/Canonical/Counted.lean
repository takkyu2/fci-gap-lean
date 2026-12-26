module

public import FCI.Bose.Canonical.Means

/-!
# The local double contact controls all spectator populations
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

theorem triMean_upper {t : Twist} (hs : Sampled L H t) (hn : n < K) (hv : Below n v)
    (u : ℂ) : triMean t v u ≤ 21/20 * contact t v + 2 * dblMean t v u := by
  have h : (∫ x in dom L H, triDensity t v x u) ≤
      ∫ x in dom L H, 21/20 * mass t v x + 2 * dblDen t v x u :=
    integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      (((mass_int t v).const_mul _).add ((dbl_int t v u).const_mul _))
      (Eventually.of_forall fun x => row_occupation hs hn (hv.hit _) (x+large u))
  rw [integral_add ((mass_int t v).const_mul _) ((dbl_int t v u).const_mul _),
    integral_const_mul,integral_const_mul] at h
  rw [triMean,contact,dblMean]
  refine (mul_le_mul_of_nonneg_left h weight_pos.le).trans_eq ?_
  unfold mass
  ring

theorem quadMean_upper {t : Twist} (hs : Sampled L H t) (hn : n < K) (hv : Below n v)
    (u s : ℂ) : quadMean t v u s ≤
      11/5 * contact t v + 31/10 * (dblMean t v u + dblMean t v s) := by
  have h : (∫ x in dom L H, quadDen t v x u s) ≤
      ∫ x in dom L H, 11/5 * mass t v x + 31/10 * (dblDen t v x u + dblDen t v x s) :=
    integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      (((mass_int t v).const_mul _).add (((dbl_int t v u).add (dbl_int t v s)).const_mul _))
      (Eventually.of_forall fun x => row_pair_bound hs hn (hv.hit _) (x+large u) (x+large s))
  rw [integral_add (g := fun x => 31/10 * (dblDen t v x u + dblDen t v x s))
    ((mass_int t v).const_mul _)
    (((dbl_int t v u).add (dbl_int t v s)).const_mul _),integral_const_mul,integral_const_mul,
    integral_add (dbl_int t v u) (dbl_int t v s)] at h
  rw [quadMean,contact,dblMean,dblMean]
  refine (mul_le_mul_of_nonneg_left h weight_pos.le).trans_eq ?_
  unfold mass
  ring

theorem near_pos (u : ℂ) : 0 < nearWeight u :=
  mul_pos (mul_pos (by norm_num) weight_pos) (bell_pos ..)

theorem near_int : Integrable nearWeight :=
  (bell_int (by norm_num)).const_mul _

theorem countWeight_le (u : ℂ) : countWeight u ≤ 11/20 * nearWeight u := by
  rw [countWeight,nearWeight,← mul_assoc,← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) weight_pos.le)
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)))
    (bell_pos ..).le (by have := weight_pos; positivity)

variable (t : Twist) (v : Full L H K)

theorem near_nn : 0 ≤ near t v :=
  integral_nonneg (fun u => mul_nonneg (near_pos u).le (dblMean_nn ..))

variable [NeZero L] [NeZero H]

theorem dbl_weight {f : ℂ → ℝ} (hf : Integrable f) (hp : ∀ u, 0 ≤ f u) :
    Integrable (fun u => f u * dblMean t v u) := by
  obtain ⟨C,hC,h⟩ := quadMean_bound t v
  refine (hf.mul_const (C/2)).mono' (hf.aestronglyMeasurable.mul
    (dblMean_cont t v).aestronglyMeasurable) (Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hp u) (dblMean_nn ..)),dblMean_eq]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (h u u) (by norm_num)) (hp u)

theorem counted_upper : counted t v ≤ 11/20 * near t v := by
  rw [counted,near,← integral_const_mul]
  apply integral_mono (dbl_weight t v count_int (fun u => (count_pos u).le))
    ((dbl_weight t v near_int (fun u => (near_pos u).le)).const_mul _)
  intro u
  dsimp only
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (countWeight_le u) (dblMean_nn ..)

theorem take_count {f : ℂ → ℝ} {a b : ℝ} (hf : ∀ u, 0 ≤ f u)
    (h : ∀ u, f u ≤ a + b * dblMean t v u) :
    (∫ u, countWeight u * f u) ≤ 20 * a + b * counted t v := by
  have hi := count_int.mul_const a
  have hj := (dbl_weight t v count_int (fun u => (count_pos u).le)).const_mul b
  rw [counted,← count_total,← integral_mul_const,← integral_const_mul,← integral_add hi hj]
  apply integral_mono_of_nonneg (Eventually.of_forall fun u => mul_nonneg (count_pos u).le (hf u))
    (hi.add hj)
  exact Eventually.of_forall fun u =>
    (mul_le_mul_of_nonneg_left (h u) (count_pos u).le).trans_eq (by simp only [Pi.add_apply]; ring)

end FCI.Bose.Canonical
