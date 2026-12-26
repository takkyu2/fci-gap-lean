module

public import FCI.Bank
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# A set of non-lattice offsets independent of all physical data
-/

@[expose] public section
noncomputable section
open Finset Real Metric
namespace FCI.Box
open _root_.FCI.Frame

def scanScale := ceilingScale (Grid.D+2)
def mesh := (2*√scanScale)⁻¹

theorem scale_ge : 1 ≤ scanScale := scale_one _
theorem scanScale_pos : 0 < scanScale := zero_lt_one.trans_le scale_ge
theorem mesh_pos : 0 < mesh := by have := scanScale_pos; unfold mesh; positivity
theorem mesh_le : mesh ≤ 1 := by
  have h : 1 ≤ √scanScale := by simpa using Real.sqrt_le_sqrt scale_ge
  exact inv_le_one_of_one_le₀ (by linarith)

structure Net (U : Finset ℂ) : Prop where
  clear : ∀ w ∈ U, w ∉ Set.range Z
  covers : ∀ z ∈ tile 1 1 0, ∃ w ∈ U, dist z w ≤ mesh

theorem net_exists : ∃ U : Finset ℂ, Net U := by
  classical
  let A := (Set.range Z)ᶜ
  have ha : Dense A := Set.Countable.dense_compl ℂ (Set.countable_range Z)
  have he : tile 1 1 0 ⊆ ⋃ w : A, ball w.val mesh := by
    intro z _
    obtain ⟨w,hw,hh⟩ := ha.exists_dist_lt z mesh_pos
    exact Set.mem_iUnion.mpr ⟨⟨w,hw⟩,mem_ball.mpr hh⟩
  obtain ⟨V,hV⟩ := (compact_tile ..).elim_finite_subcover _ (fun _ => isOpen_ball) he
  refine ⟨V.image Subtype.val,fun w hw => ?_,fun z hz => ?_⟩
  · obtain ⟨x,_,rfl⟩ := mem_image.mp hw
    exact x.property
  · obtain ⟨w,hw,h⟩ := Set.mem_iUnion₂.mp (hV hz)
    exact ⟨w.val,mem_image.mpr ⟨w,hw,rfl⟩,(mem_ball.mp h).le⟩

variable {L H : ℕ} (b : Scan) (t : Twist) (v : Space L H)

theorem near_bound {M : ℝ} (hm : ∀ z, signal b t v z ≤ M)
    {z w : ℂ} (hz : z ∈ tile 1 1 0) (hw : dist z w ≤ mesh) :
    ‖bank b t v w - bank b t v z‖ ≤ √M/2 := by
  have hM := (signal_nn b t v z).trans (hm z)
  have hin : w ∈ closedBall z 1 := by
    rw [mem_closedBall,dist_comm]
    exact hw.trans mesh_le
  have hd (u) (hu : u ∈ closedBall z 1) :
      ‖deriv (bank b t v) u‖ ≤ √(scanScale*M) := by
    have hs (a) (ha : a ∈ sphere u 1) : ‖bank b t v a‖ ≤ √(scanScale*M) := by
      apply Real.le_sqrt_of_sq_le
      have hh : ‖a‖ ≤ Grid.D+2 := by
        have h := dist_triangle a z 0
        rw [dist_zero_right] at h
        rw [mem_sphere] at ha
        rw [mem_closedBall] at hu
        unfold Grid.D
        linarith [dist_triangle a u z,tile_dist hz]
      exact bank_ball b t v hm hh
    simpa using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (by norm_num : (0:ℝ) < 1) (bank_diff b t v).diffContOnCl hs
  have ht := (convex_closedBall z (1:ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun u _ => bank_diff b t v u) hd (mem_closedBall_self zero_le_one) hin
  apply ht.trans
  rw [← dist_eq_norm,dist_comm]
  apply (mul_le_mul_of_nonneg_left hw (sqrt_nonneg _)).trans_eq
  rw [mesh,Real.sqrt_mul scanScale_pos.le]
  have h := Real.sqrt_pos_of_pos scanScale_pos
  field_simp

theorem near_peak {z w : ℂ} (hm : ∀ u, signal b t v u ≤ signal b t v z)
    (hz : z ∈ tile 1 1 0) (hw : dist z w ≤ mesh) :
    signal b t v z ≤ (4*scanScale) * signal b t v w := by
  have h := near_bound b t v hm hz hw
  rw [norm_sub_rev] at h
  have hl : √(signal b t v z) ≤ ‖bank b t v z‖ :=
    Real.sqrt_le_iff.mpr ⟨norm_nonneg _,signal_le_bank b t v z⟩
  have ht : √(signal b t v z) ≤ 2 * ‖bank b t v w‖ := by
    linarith [norm_le_norm_sub_add (bank b t v z) (bank b t v w)]
  have hm' : ‖w‖ ≤ Grid.D+2 := by
    have he := dist_triangle w z 0
    rw [dist_zero_right,dist_comm w z] at he
    unfold Grid.D
    linarith [tile_dist hz,mesh_le]
  have he : ‖bank b t v w‖^2 ≤ ceilingScale (Grid.D+2) * signal b t v w := by
    rw [bank_norm]
    have hp : (b.p:ℝ) ≤ 3 := by cases b <;> norm_num [Scan.p]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (mul_le_mul hp (pow_le_pow_left₀ (norm_nonneg _) hm' 2)
        (sq_nonneg _) (by norm_num))) (signal_nn ..)
  have ha := pow_le_pow_left₀ (sqrt_nonneg _) ht 2
  rw [Real.sq_sqrt (signal_nn ..)] at ha
  unfold scanScale
  linarith only [he,ha]

end FCI.Box
