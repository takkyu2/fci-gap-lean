module

public import FCI.NearDouble

/-!
# A compact radial profile on the sheared torus

For side counts at least 130, at most one lift can have nonzero weight,
including on a neighborhood of each point.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology Metric
namespace FCI.Box
open Radial _root_.FCI.Frame

variable {L H : ℕ} [NeZero L] [NeZero H]

def wrapped (L H : ℕ) (z : ℂ) := ∑' j, mask (z + periods L H j)

omit [NeZero L] [NeZero H] in
theorem wrapped_periodic (z : ℂ) (i : Site) :
    wrapped L H (z+periods L H i) = wrapped L H z := by
  simpa only [wrapped,show ∀ j, Equiv.addLeft i j = i+j from fun _ => rfl,map_add,add_assoc] using
    (Equiv.addLeft i).tsum_eq (fun j => mask (z+periods L H j))

theorem lone_lift (hl : 130 ≤ L) (hh : 130 ≤ H) (z : ℂ) :
    ∃ i : Site, ∀ j, j ≠ i → 65 ≤ ‖z+periods L H j‖ := by
  by_cases he : ∀ j, 65 ≤ ‖z+periods L H j‖
  · exact ⟨0,fun j _ => he j⟩
  push Not at he
  obtain ⟨i,hi⟩ := he
  refine ⟨i,fun j hj => ?_⟩
  have ht := winding_size hl hh (sub_ne_zero.mpr hj)
  rw [map_sub,← add_sub_add_left_eq_sub (periods L H j) (periods L H i) z] at ht
  have hb := ht.trans (norm_sub_le ..)
  norm_num at hb
  linarith

theorem wrapped_sum (hl : 130 ≤ L) (hh : 130 ≤ H) (z : ℂ) :
    HasSum (fun j => mask (z+periods L H j)) (wrapped L H z) := by
  obtain ⟨i,he⟩ := lone_lift hl hh z
  exact (hasSum_single i (f := fun j => mask (z+periods L H j))
    fun j hj => mask_zero (by linarith [he j hj])).summable.hasSum

theorem wrapped_le (hl : 130 ≤ L) (hh : 130 ≤ H) (z : ℂ) :
    wrapped L H z ≤ 1 := by
  obtain ⟨i,he⟩ := lone_lift hl hh z
  rw [wrapped,tsum_eq_single i (fun j hj => mask_zero (by linarith [he j hj]))]
  exact mask_le _

theorem wrapped_cont (hl : 130 ≤ L) (hh : 130 ≤ H) : Continuous (wrapped L H) := by
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨i,he⟩ := lone_lift hl hh z
  refine (mask_cont.comp (continuous_id.add_const (periods L H i))).continuousAt.congr ?_
  filter_upwards [ball_mem_nhds z (by norm_num : (0:ℝ) < 1)] with w hw
  rw [wrapped,tsum_eq_single i]
  · rfl
  intro j hj
  apply mask_zero
  rw [mem_ball,dist_eq_norm_sub] at hw
  have hp := norm_sub_le (w+periods L H j) (w-z)
  rw [show w+periods L H j-(w-z) = z+periods L H j by abel] at hp
  linarith [he j hj]

end FCI.Box
