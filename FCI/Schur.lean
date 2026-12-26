module

public import FCI.Bargmann

/-!
# A translation-invariant integral bound on the torus

The sup norm is used only to justify integrability at each finite volume.
The bound itself only involves the contact and the L¹ norm on the plane.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory
open scoped InnerProductSpace
namespace FCI.Box
open _root_.FCI.Frame Radial

variable {L H : ℕ} [NeZero L] [NeZero H]
variable (t : Deformation) (v : Space L H)

theorem product_mean (u : ℂ) :
    ∫ x in tile L H 0, ‖bn t v x‖ * ‖bn t v (x+u)‖ ≤ ∫ x in tile L H 0, mDensity t v x := by
  have hi := mDensity_integrable t v
  have hj : IntegrableOn (fun x => mDensity t v (x+u)) (tile L H 0) :=
    ((mDensity_continuous t v).comp (continuous_id.add_const u)).continuousOn.integrableOn_compact
      (compact_tile ..)
  have hk : IntegrableOn (fun x => ‖bn t v x‖ * ‖bn t v (x+u)‖) (tile L H 0) :=
    ((bn_cont t v).norm.mul ((bn_cont t v).norm.comp (continuous_id.add_const u))).continuousOn.integrableOn_compact
      (compact_tile ..)
  have h := integral_mono (hk.const_mul 2) (hi.add hj) (fun x => by
    dsimp only [Pi.add_apply]
    rw [← bn_density,← bn_density]
    nlinarith only [sq_nonneg (‖bn t v x‖-‖bn t v (x+u)‖)])
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add hi hj,tile_shift L H (mDensity_periodic t v) u] at h
  linarith only [h]

omit [NeZero L] [NeZero H] in
theorem joint_int {E : Type*} [NormedAddCommGroup E] {f : ℂ × ℂ → E} (hc : Continuous f)
    {M : ℝ} {g : ℂ → ℝ} (hg : Integrable g)
    (h : ∀ x u, ‖f (x,u)‖ ≤ M * g u) :
    Integrable f ((area L H).prod volume) := by
  have hi : Integrable (fun _ : ℂ => M) (area L H) :=
    continuous_const.continuousOn.integrableOn_compact (compact_tile ..)
  exact (hi.mul_prod hg).mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall
    fun p => h p.1 p.2)

structure Dominated (t : Deformation) (v : Space L H) (K : ℂ → ℂ → ℂ) (C b : ℝ) : Prop where
  cont : Continuous (Function.uncurry K)
  nn : 0 ≤ C
  pos : 0 < b
  bound : ∀ x y, ‖K x y‖ ≤ C * bell b (y-x) * (‖bn t v x‖ * ‖bn t v y‖)

namespace Dominated
variable {t : Deformation} {v : Space L H} {K : ℂ → ℂ → ℂ} {C b : ℝ}

theorem plane_bound (h : Dominated t v K C b) :
    ∃ M, ∀ x y, ‖K x y‖ ≤ M * bell b (y-x) := by
  obtain ⟨M,hM,hb⟩ := bn_bounded t v
  refine ⟨C*(M*M),fun x y => (h.bound x y).trans ?_⟩
  rw [mul_right_comm C]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul (hb x) (hb y) (norm_nonneg _) hM) h.nn) (bell_pos ..).le

theorem row_int (h : Dominated t v K C b) (x : ℂ) : Integrable (K x) := by
  obtain ⟨M,hM⟩ := h.plane_bound
  exact (((bell_int h.pos).comp_sub_right x).const_mul M).mono'
    (h.cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall (hM x))

theorem uncurry_int (h : Dominated t v K C b) :
    Integrable (fun p : ℂ × ℂ => K p.1 (p.1+p.2)) ((area L H).prod volume) := by
  obtain ⟨M,hM⟩ := h.plane_bound
  exact joint_int (h.cont.comp (continuous_fst.prodMk (continuous_fst.add continuous_snd)))
    (M := M) (bell_int h.pos) fun x u => by simpa only [add_sub_cancel_left] using hM x (x+u)

theorem mixed_int (h : Dominated t v K C b) :
    IntegrableOn (fun x => ∫ y, K x y) (tile L H 0) := by
  have he (x : ℂ) : ∫ u, K x (x+u) = ∫ y, K x y := integral_add_left_eq_self _ _
  simpa only [he,area,IntegrableOn] using h.uncurry_int.integral_prod_left

theorem at_offset (h : Dominated t v K C b) (u : ℂ) :
    ‖∫ x in tile L H 0, K x (x+u)‖ ≤ C * bell b u * ∫ x in tile L H 0, mDensity t v x := by
  have hi : Continuous (fun x => K x (x+u)) :=
    h.cont.comp (continuous_id.prodMk (continuous_id.add_const u))
  have hj : Continuous (fun x => C * bell b u * (‖bn t v x‖ * ‖bn t v (x+u)‖)) :=
    continuous_const.mul ((bn_cont t v).norm.mul ((bn_cont t v).norm.comp (continuous_id.add_const u)))
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono (hi.norm.continuousOn.integrableOn_compact (compact_tile L H 0))
      (hj.continuousOn.integrableOn_compact (compact_tile L H 0)) ?_).trans ?_)
  · intro x
    simpa only [add_sub_cancel_left] using h.bound x (x+u)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (product_mean t v u) (mul_nonneg h.nn (bell_pos ..).le)

theorem total (h : Dominated t v K C b) :
    ‖∫ x in tile L H 0, ∫ y, K x y‖ ≤ C * (π/b) * ∫ x in tile L H 0, mDensity t v x := by
  have he (x : ℂ) : ∫ y, K x y = ∫ u, K x (x+u) := (integral_add_left_eq_self _ _).symm
  simp_rw [he]
  rw [integral_integral_swap (f := fun x u => K x (x+u)) h.uncurry_int]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono h.uncurry_int.integral_prod_right.norm
      (((bell_int h.pos).const_mul C).mul_const _) h.at_offset).trans_eq ?_)
  rw [integral_mul_const,integral_const_mul,bell_total h.pos]

end Dominated
end FCI.Box
