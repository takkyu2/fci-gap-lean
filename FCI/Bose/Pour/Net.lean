module

public import FCI.Bose.Pour.Intensity
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# A fixed off-lattice stencil controls the maximum on every twisted torus
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Pour
open Fock Box MeasureTheory
open _root_.FCI.Frame
variable {L H n m : ℕ} {θ : Twist} {z w c : ℂ} {r R : ℝ} {ψ : Space L H}
variable {x y : Cell L H} {p : Orb (Cell L H)}

open Metric
section
variable (t : Twist) (v : Space L H)

def stack (z : ℂ) : Box.Bank L H := WithLp.toLp 2 (fun x => field t v x z)

theorem stack_diff : Differentiable ℂ (stack t v) :=
  (differentiable_piLp 2).mpr fun x => field_diff t v x

theorem stack_norm (z : ℂ) :
    ‖stack t v z‖^2 = exp (‖z‖^2) * signal t v z := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact field_sum t v z

theorem signal_le_stack (z : ℂ) : signal t v z ≤ ‖stack t v z‖^2 := by
  rw [stack_norm]
  exact le_mul_of_one_le_left (signal_nn ..) (one_le_exp_iff.mpr (by positivity))

theorem stack_ball {M R : ℝ} (hm : ∀ z, signal t v z ≤ M)
    {w : ℂ} (hw : ‖w‖ ≤ R) : ‖stack t v w‖^2 ≤ ceilingScale R * M := by
  rw [stack_norm]
  refine mul_le_mul (exp_le_exp.mpr ?_) (hm _) (signal_nn ..) (exp_pos _).le
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hw 2]
end

def sampleScale := ceilingScale (Frame.span 2 1+2)
def netStep := (2*√sampleScale)⁻¹

theorem sample_ge : 1 ≤ sampleScale := scale_one _
theorem sampleScale_pos : 0 < sampleScale := zero_lt_one.trans_le sample_ge
theorem netStep_pos : 0 < netStep := by have := sampleScale_pos; unfold netStep; positivity
theorem netStep_le : netStep ≤ 1 := by
  have h : 1 ≤ √sampleScale := by simpa using Real.sqrt_le_sqrt sample_ge
  exact inv_le_one_of_one_le₀ (by linarith)

structure Cover (U : Finset ℂ) : Prop where
  clear : ∀ w ∈ U, w ∉ Set.range Z
  covers : ∀ z ∈ Frame.tile 2 1 0, ∃ w ∈ U, dist z w ≤ netStep

theorem cover_exists : ∃ U : Finset ℂ, Cover U := by
  classical
  let A := (Set.range Z)ᶜ
  have ha : Dense A := Set.Countable.dense_compl ℂ (Set.countable_range Z)
  have he : Frame.tile 2 1 0 ⊆ ⋃ w : A, ball w.val netStep := by
    intro z _
    obtain ⟨w,hw,hh⟩ := ha.exists_dist_lt z netStep_pos
    exact Set.mem_iUnion.mpr ⟨⟨w,hw⟩,mem_ball.mpr hh⟩
  obtain ⟨V,hV⟩ := (compact_tile ..).elim_finite_subcover _ (fun _ => isOpen_ball) he
  refine ⟨V.image Subtype.val,fun w hw => ?_,fun z hz => ?_⟩
  · obtain ⟨x,_,rfl⟩ := mem_image.mp hw
    exact x.property
  · obtain ⟨w,hw,h⟩ := Set.mem_iUnion₂.mp (hV hz)
    exact ⟨w.val,mem_image.mpr ⟨w,hw,rfl⟩,(mem_ball.mp h).le⟩

variable {L H : ℕ} (t : Twist) (v : Space L H)

theorem close_bound {M : ℝ} (hm : ∀ z, Pour.signal t v z ≤ M)
    {z w : ℂ} (hz : z ∈ Frame.tile 2 1 0) (hw : dist z w ≤ netStep) :
    ‖stack t v w - stack t v z‖ ≤ √M/2 := by
  have hM := (Pour.signal_nn t v z).trans (hm z)
  have hin : w ∈ closedBall z 1 := by
    rw [mem_closedBall,dist_comm]
    exact hw.trans netStep_le
  have hd (u) (hu : u ∈ closedBall z 1) :
      ‖deriv (stack t v) u‖ ≤ √(sampleScale*M) := by
    have hs (a) (ha : a ∈ sphere u 1) : ‖stack t v a‖ ≤ √(sampleScale*M) := by
      apply Real.le_sqrt_of_sq_le
      have hh : ‖a‖ ≤ Frame.span 2 1+2 := by
        have h := dist_triangle a z 0
        rw [dist_zero_right] at h
        rw [mem_sphere] at ha
        rw [mem_closedBall] at hu
        linarith [dist_triangle a u z,tile_dist hz]
      exact stack_ball t v hm hh
    simpa using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (by norm_num : (0:ℝ) < 1) (stack_diff t v).diffContOnCl hs
  have ht := (convex_closedBall z (1:ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun u _ => stack_diff t v u) hd (mem_closedBall_self zero_le_one) hin
  apply ht.trans
  rw [← dist_eq_norm,dist_comm]
  apply (mul_le_mul_of_nonneg_left hw (sqrt_nonneg _)).trans_eq
  rw [netStep,Real.sqrt_mul sampleScale_pos.le]
  have h := Real.sqrt_pos_of_pos sampleScale_pos
  field_simp

theorem close_peak {z w : ℂ} (hm : ∀ u, Pour.signal t v u ≤ Pour.signal t v z)
    (hz : z ∈ Frame.tile 2 1 0) (hw : dist z w ≤ netStep) :
    Pour.signal t v z ≤ (4:ℝ) * ‖stack t v w‖^2 := by
  have h := close_bound t v hm hz hw
  rw [norm_sub_rev] at h
  have hl : √(Pour.signal t v z) ≤ ‖stack t v z‖ :=
    Real.sqrt_le_iff.mpr ⟨norm_nonneg _,signal_le_stack t v z⟩
  have ht : √(Pour.signal t v z) ≤ 2 * ‖stack t v w‖ := by
    linarith [norm_le_norm_sub_add (stack t v z) (stack t v w)]
  have ha := pow_le_pow_left₀ (sqrt_nonneg _) ht 2
  rw [Real.sq_sqrt (signal_nn ..)] at ha
  linarith only [ha]

def sense (U : Finset ℂ) (t : Twist) (v : Space L H) :=
  ∑ z ∈ U, ∑ x, ‖field t v x z‖^2

theorem sense_nn (U : Finset ℂ) : 0 ≤ sense U t v :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

variable [NeZero L] [NeZero H] {U : Finset ℂ}

theorem Cover.bound (h : Cover U) (z : ℂ) :
    signal t v z ≤ 4 * sense U t v := by
  obtain ⟨u,hu,hh⟩ := signal_max t v
  obtain ⟨w,hw,huw⟩ := h.covers u hu
  apply (hh z).trans ((close_peak t v hh hu huw).trans ?_)
  rw [PiLp.norm_sq_eq_of_L2]
  exact mul_le_mul_of_nonneg_left
    (single_le_sum (f := fun w => ∑ x, ‖field t v x w‖^2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) hw) (by norm_num)

theorem Cover.rim_bound (h : Cover U) (hc : 3000*‖c‖ ≤ r) :
    ∑ x, rim c r (field t v x) ≤ 4 * sense U t v := by
  have hr := (show 0 ≤ 3000*‖c‖ by positivity).trans hc
  have hi : ∀ x ∈ univ, CircleIntegrable (fun z => ‖field t v x z‖^2) c (10*r) :=
    fun x _ => ((field_diff t v x).continuous.norm.pow 2).continuousOn.circleIntegrable
      (by positivity)
  unfold rim
  rw [← mul_sum,← circleAverage_fun_sum hi,Real.exp_neg,← div_eq_inv_mul,
    div_le_iff₀ (exp_pos _),mul_comm (4 * _)]
  apply circleAverage_mono_on_of_le_circle (CircleIntegrable.fun_sum _ hi)
  intro z hz
  rw [field_sum]
  exact mul_le_mul (exp_le_exp.mpr (cap_circle hc hz)) (h.bound t v z)
    (signal_nn ..) (exp_pos _).le

end FCI.Bose.Pour
