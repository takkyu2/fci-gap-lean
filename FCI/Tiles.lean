module

public import FCI.Lattice
public import FCI.Jensen
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Counting a triangular lattice in a disk by area

The auxiliary fundamental area is π. Horizontal rows of rectangles are
staggered by the shear of the second generator. The corners in a disk
of radius R cover the disk of radius R minus one rectangle diameter.
-/

@[expose] public section
noncomputable section
open Finset Real Metric MeasureTheory
namespace FCI.Frame

def turn (L H : ℕ) (j : Site) : Site := ((L:ℤ)*j.1,(H:ℤ)*j.2)
def span (L H : ℕ) := width L + height H

theorem mem_tile {L H : ℕ} {z w : ℂ} :
    w ∈ tile L H z ↔
    (z.re ≤ w.re ∧ w.re ≤ z.re+width L) ∧ (z.im ≤ w.im ∧ w.im ≤ z.im+height H) := Iff.rfl

theorem tile_dist {L H : ℕ} {z w : ℂ} (h : w ∈ tile L H z) :
    dist w z ≤ span L H := by
  obtain ⟨⟨hl,hr⟩,⟨hb,ht⟩⟩ := mem_tile.mp h
  rw [dist_eq_norm]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im, abs_of_nonneg (sub_nonneg.mpr hl),
    abs_of_nonneg (sub_nonneg.mpr hb), span]
  linarith

variable (L H : ℕ) [NeZero L] [NeZero H]

theorem width_pos : 0 < width L := by
  have := a_pos
  have hl := Nat.pos_of_ne_zero (NeZero.ne L)
  unfold width
  positivity

theorem height_pos : 0 < height H := by
  have := a_pos
  have hh := Nat.pos_of_ne_zero (NeZero.ne H)
  unfold height
  positivity

theorem span_pos : 0 < span L H := add_pos (width_pos L) (height_pos H)

theorem area (z : ℂ) :
    volume.real (tile L H z) = π * (L:ℝ)*H := by
  unfold tile Measure.real
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
    ((measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet)]
  change (volume.prod volume).real (_ ×ˢ _) = _
  rw [measureReal_prod_prod, Real.volume_real_Icc, Real.volume_real_Icc,
    add_sub_cancel_left, add_sub_cancel_left, max_eq_left (width_pos L).le,
    max_eq_left (height_pos H).le, ← cell_area, width, height]
  ring

theorem cover_tile (t w : ℂ) : ∃ j, w ∈ tile L H (t+Z (turn L H j)) := by
  have aux (x b u : ℝ) (hu : 0 < u) : ∃ i : ℤ, b+u*i ≤ x ∧ x ≤ b+u*i+u := by
    refine ⟨⌊(x-b)/u⌋, ?_⟩
    have hlo := (le_div_iff₀ hu).mp (Int.floor_le ((x-b)/u))
    have hhi := (div_lt_iff₀ hu).mp (Int.lt_floor_add_one ((x-b)/u))
    constructor <;> linarith
  obtain ⟨j,hj⟩ := aux w.im t.im (height H) (height_pos H)
  obtain ⟨i,hi⟩ := aux w.re (t.re+a*H*j/2) (width L) (width_pos L)
  refine ⟨(i,j), ?_⟩
  simp only [mem_tile, Complex.add_re, Complex.add_im, Z, turn]
  push_cast
  unfold width at hi ⊢
  unfold height at hj ⊢
  exact ⟨⟨by linarith [hi.1],by linarith [hi.2]⟩,⟨by linarith [hj.1],by linarith [hj.2]⟩⟩

theorem tile_count {S : Finset ℂ} {t c : ℂ} {r : ℝ}
    (hS : ∀ j, dist c (t+Z (turn L H j)) ≤ r → t+Z (turn L H j) ∈ S)
    (hr : span L H ≤ r) : (r-span L H)^2 ≤ S.card * ((L:ℝ)*H) := by
  have h : ball c (r-span L H) ⊆ ⋃ z ∈ S, tile L H z := by
    intro w hw
    obtain ⟨j,hj⟩ := cover_tile L H t w
    rw [Set.mem_iUnion₂]
    refine ⟨_, hS j ?_, hj⟩
    apply (dist_triangle c w _).trans
    have := mem_ball.mp hw
    rw [dist_comm c w]
    linarith [tile_dist hj]
  have hb : ⋃ z ∈ S, tile L H z ⊆ closedBall c (r+span L H+∑ z ∈ S, dist c z) := by
    intro w hw
    obtain ⟨z,hz,hw⟩ := Set.mem_iUnion₂.mp hw
    apply mem_closedBall.mpr
    apply (dist_triangle w z c).trans
    have hz' : dist c z ≤ ∑ v ∈ S, dist c v :=
      single_le_sum (f := fun v => dist c v) (fun _ _ => dist_nonneg) hz
    rw [dist_comm z c]
    linarith [tile_dist hw, span_pos L H]
  have hle := (measureReal_mono (μ := volume) h
    (isBounded_closedBall.subset hb).measure_lt_top.ne).trans
      (measureReal_biUnion_finset_le S (tile L H))
  simp only [area, sum_const, nsmul_eq_mul] at hle
  rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hr), ENNReal.coe_toReal] at hle
  apply le_of_mul_le_mul_right _ Real.pi_pos
  change (r-span L H)^2 * π ≤ _ at hle
  linarith

omit [NeZero L] [NeZero H] in
theorem finite_disk (c : ℂ) (R : ℝ) :
    {z | z ∈ Set.range Z ∧ dist c z ≤ R}.Finite := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((R+‖c‖)^2 / g)
  have hd {z : Site} (hz : dist c (Z z) ≤ R) : m z ≤ N := by
    have he : ‖Z z‖ ≤ R+‖c‖ := by
      rw [dist_comm, dist_eq_norm] at hz
      linarith [norm_le_norm_sub_add (Z z) c]
    have h := pow_le_pow_left₀ (norm_nonneg _) he 2
    rw [Z_norm, mul_comm] at h
    exact_mod_cast ((le_div_iff₀ g_pos).mpr h).trans hN.le
  let B := 4*(N:ℤ)+1
  have aux {u : ℤ} {z : Site} (hz : dist c (Z z) ≤ R)
      (hu : 3*(u.natAbs:ℤ)^2 ≤ 4*(m z:ℤ)) : u ∈ Set.Icc (-B) B := by
    have hn := hd hz
    have h : (u.natAbs:ℤ) ≤ B := by
      dsimp [B]
      nlinarith [show (m z:ℤ) ≤ N by exact_mod_cast hn]
    exact ⟨by omega,by omega⟩
  apply (((Set.finite_Icc (-B) B).prod (Set.finite_Icc (-B) B)).image Z).subset
  rintro w ⟨⟨z,rfl⟩,hz⟩
  exact ⟨z,⟨aux hz (coordinate z).1,aux hz (coordinate z).2⟩,rfl⟩

end FCI.Frame
