module

public import FCI.WrapMask

/-!
# Comparing the local integral to the cell decomposition
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Finset
namespace FCI.Box
open Radial _root_.FCI.Frame

variable {L H : ℕ} [NeZero L] [NeZero H] (t : Deformation) (v : Space L H)

def localPair (x : ℂ) := pairWeight * ∫ s, mask s * mDensity t v (x+s)
def maskDensity (x y : ℂ) := wrapped L H (y-x) * mDensity t v y

theorem maskDensity_cont (hl : 130 ≤ L) (hh : 130 ≤ H) (x : ℂ) :
    Continuous (maskDensity t v x) :=
  ((wrapped_cont hl hh).comp (continuous_id.sub (continuous_const (y := x)))).mul (mDensity_continuous t v)

omit [NeZero L] [NeZero H] in
theorem maskDensity_move (x y : ℂ) (j : Site) :
    maskDensity t v x (y+periods L H j) = maskDensity t v x y := by
  unfold maskDensity
  rw [show y+periods L H j-x = y-x+periods L H j by abel,wrapped_periodic,periods_pos,mDensity_periodic]

theorem localPair_eq (hl : 130 ≤ L) (hh : 130 ≤ H) (x : ℂ) :
    localPair t v x = pairWeight * ∫ y in tile L H 0, maskDensity t v x y := by
  rw [localPair,← tile_shift L H (maskDensity_move t v x) x]
  congr 1
  symm
  apply fold_plane L H (mask_int ((mDensity_continuous t v).comp (continuous_const.add continuous_id)))
  intro s
  change HasSum (fun j => mask (s+periods L H j) * mDensity t v (x+(s+periods L H j)))
    (maskDensity t v x (s+x))
  rw [maskDensity,add_sub_cancel_right,add_comm s x]
  refine ((wrapped_sum hl hh s).mul_right (mDensity t v (x+s))).congr_fun fun j => ?_
  rw [← add_assoc,periods_pos,mDensity_periodic]

theorem pairCell_global (t : Twist) (v : Space L H) (y : Cell L H) :
    pairCell t y v = pairWeight * ∫ z in tile 1 1 0, density t v (z+Z (loc y)) := by
  rw [pairCell_eq,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [← reading_contact,reading,intensity,hit_pair]
  norm_num [pairWeight,Scan.p,mul_assoc]

def CellBound (B : ℝ) := 0 ≤ B ∧ ∀ z ∈ tile 1 1 0, ‖z‖ ≤ B

theorem cellBound_exists : ∃ B, CellBound B := by
  obtain ⟨a,ha⟩ := (compact_tile 1 1 0).bddAbove_image
    (continuous_norm (E := ℂ)).continuousOn
  exact ⟨max a 0,le_max_right ..,fun z hz => (ha ⟨z,hz,rfl⟩).trans (le_max_left ..)⟩

theorem wrapped_far {B : ℝ} (hb : CellBound B) {u y : Cell L H}
    (hy : ¬sep u y ≤ 64 + 2*B) {z w : ℂ} (hz : z ∈ tile 1 1 0) (hw : w ∈ tile 1 1 0) :
    wrapped L H (w + Z (loc y) - (z + Z (loc u))) = 0 := by
  rw [wrapped]
  refine (tsum_congr (g := fun _ : Site => (0:ℝ)) (fun j => mask_zero ?_)).trans (by simp)
  have hu := sep_le (x := u) (y := y) (u := loc y + turn L H j + -loc u)
    (by rw [map_add,map_add,cellOf_loc,cellOf_turn,map_neg,cellOf_loc,add_zero,sub_eq_add_neg])
  let a := w+Z (loc y)-(z+Z (loc u))+periods L H j
  have he : Z (loc y + turn L H j + -loc u) = a+(z-w) := by
    rw [Z_add,Z_add,Z_neg]
    unfold a
    rw [periods_pos]; abel
  rw [he] at hu
  change 64 ≤ ‖a‖
  linarith [norm_add_le a (z-w),norm_sub_le z w,hb.2 z hz,hb.2 w hw]

end FCI.Box
