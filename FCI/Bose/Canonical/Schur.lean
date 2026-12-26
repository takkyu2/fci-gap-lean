module

public import FCI.Bose.Canonical.Density

/-!
# Volume-independent Schur estimate for the torus remainder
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

variable [NeZero L] [NeZero H] (t : Twist) (v : Full L H K)

theorem product_mean (u : ℂ) :
    ∫ x in Frame.tile (2*L) H 0, ‖removed t v x‖ * ‖removed t v (x+u)‖ ≤ ∫ x in Frame.tile (2*L) H 0, mass t v x := by
  have hi := mass_int t v
  unfold dom at hi
  have hj : IntegrableOn (fun x => mass t v (x+u)) (Frame.tile (2*L) H 0) :=
    ((mass_cont t v).comp (continuous_id.add_const u)).continuousOn.integrableOn_compact
      (compact_tile ..)
  have hk : IntegrableOn (fun x => ‖removed t v x‖ * ‖removed t v (x+u)‖) (Frame.tile (2*L) H 0) :=
    ((removed_cont t v).norm.mul ((removed_cont t v).norm.comp (continuous_id.add_const u))).continuousOn.integrableOn_compact
      (compact_tile ..)
  have h := integral_mono (hk.const_mul 2) (hi.add hj) (fun x => by
    dsimp only [Pi.add_apply]
    rw [mass,mass]
    nlinarith only [sq_nonneg (‖removed t v x‖-‖removed t v (x+u)‖)])
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add hi hj,tile_shift (2*L) H (mass_move t v) u] at h
  linarith only [h]

structure Dominated (t : Twist) (v : Full L H K) (F : ℂ → ℂ → ℂ) (C b : ℝ) : Prop where
  cont : Continuous (Function.uncurry F)
  nn : 0 ≤ C
  pos : 0 < b
  bound : ∀ x y, ‖F x y‖ ≤ C * bell b (y-x) * (‖removed t v x‖ * ‖removed t v y‖)

namespace Dominated
variable {t : Twist} {v : Full L H K} {F : ℂ → ℂ → ℂ} {C b : ℝ}

theorem plane_bound (h : Dominated t v F C b) :
    ∃ M, ∀ x y, ‖F x y‖ ≤ M * bell b (y-x) := by
  obtain ⟨M,hM,hb⟩ := bound_removed t v
  refine ⟨C*(M*M),fun x y => (h.bound x y).trans ?_⟩
  rw [mul_right_comm C]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul (hb x) (hb y) (norm_nonneg _) hM) h.nn) (bell_pos ..).le

theorem row_int (h : Dominated t v F C b) (x : ℂ) : Integrable (F x) := by
  obtain ⟨M,hM⟩ := h.plane_bound
  exact (((bell_int h.pos).comp_sub_right x).const_mul M).mono'
    (h.cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall (hM x))

theorem uncurry_int (h : Dominated t v F C b) :
    Integrable (fun p : ℂ × ℂ => F p.1 (p.1+p.2)) ((Box.area (2*L) H).prod volume) := by
  obtain ⟨M,hM⟩ := h.plane_bound
  exact joint_int (h.cont.comp (continuous_fst.prodMk (continuous_fst.add continuous_snd)))
    (M := M) (bell_int h.pos) fun x u => by simpa only [add_sub_cancel_left] using! hM x (x+u)

theorem mixed_int (h : Dominated t v F C b) :
    IntegrableOn (fun x => ∫ y, F x y) (Frame.tile (2*L) H 0) := by
  have he (x : ℂ) : ∫ u, F x (x+u) = ∫ y, F x y := integral_add_left_eq_self _ _
  simpa only [he,Box.area,IntegrableOn] using h.uncurry_int.integral_prod_left

theorem at_offset (h : Dominated t v F C b) (u : ℂ) :
    ‖∫ x in Frame.tile (2*L) H 0, F x (x+u)‖ ≤ C * bell b u * ∫ x in Frame.tile (2*L) H 0, mass t v x := by
  have hi : Continuous (fun x => F x (x+u)) :=
    h.cont.comp (continuous_id.prodMk (continuous_id.add_const u))
  have hj : Continuous (fun x => C * bell b u * (‖removed t v x‖ * ‖removed t v (x+u)‖)) :=
    continuous_const.mul ((removed_cont t v).norm.mul ((removed_cont t v).norm.comp (continuous_id.add_const u)))
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono (hi.norm.continuousOn.integrableOn_compact (compact_tile (2*L) H 0))
      (hj.continuousOn.integrableOn_compact (compact_tile (2*L) H 0)) ?_).trans ?_)
  · intro x
    simpa only [add_sub_cancel_left] using h.bound x (x+u)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (product_mean t v u) (mul_nonneg h.nn (bell_pos ..).le)

theorem total (h : Dominated t v F C b) :
    ‖∫ x in Frame.tile (2*L) H 0, ∫ y, F x y‖ ≤ C * (π/b) * ∫ x in Frame.tile (2*L) H 0, mass t v x := by
  have he (x : ℂ) : ∫ y, F x y = ∫ u, F x (x+u) := (integral_add_left_eq_self _ _).symm
  simp_rw [he]
  rw [integral_integral_swap (f := fun x u => F x (x+u)) h.uncurry_int]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono h.uncurry_int.integral_prod_right.norm
      (((bell_int h.pos).const_mul C).mul_const _) h.at_offset).trans_eq ?_)
  rw [integral_mul_const,integral_const_mul,bell_total h.pos]

end Dominated

end FCI.Bose.Canonical
