module

public import FCI.Bose.Pour.Census

/-!
# Recovering the leading Jensen mass on an enlarged disk
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Pour
open Fock Box MeasureTheory
open _root_.FCI.Frame
variable {L H n m : ℕ} {θ : Twist} {z w c : ℂ} {r R : ℝ} {ψ : Space L H}

open Grid

def cap (r : ℝ) := (1+1/1000) * (10*r)^2/2

theorem cap_one (hr : 2 ≤ r) : 1 ≤ cap r := by unfold cap; nlinarith

theorem cap_circle (hc : 3000*‖c‖ ≤ r) (hz : z ∈ Metric.sphere c |10*r|) :
    ‖z‖^2 ≤ 2*cap r := by
  have hr := (show 0 ≤ 3000*‖c‖ by positivity).trans hc
  have hs := Metric.mem_sphere.mp hz
  rw [abs_of_nonneg (by positivity),dist_eq_norm] at hs
  have hh : ‖z‖ ≤ 30001/3000*r := by linarith [norm_le_norm_sub_add z c]
  apply (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans
  unfold cap
  nlinarith [sq_nonneg r]

theorem slack (hc : c ∉ Set.range Z) (hn : 1000 ≤ n) :
    cap (Grid.D*n) - (∑ s ∈ disk c (10*(Grid.D*n)), logWeight c (10*(Grid.D*n)) (Z s)) ≤
    (Grid.D*n)^2/10 := by
  classical
  let S := (disk c (10*(Grid.D*n))).image Z
  have he : span 1 1 * (10*n:ℕ) = 10*(Grid.D*n) := by
    push_cast; unfold Grid.D; ring
  have h : ∀ s, dist c (0+Z (turn 1 1 s)) ≤ span 1 1 * (10*n:ℕ) →
      0+Z (turn 1 1 s) ∈ S := by
    intro s hs
    rw [zero_add,he] at hs
    rw [zero_add]
    exact mem_image.mpr ⟨_,mem_disk.mpr hs,rfl⟩
  have hs : ∀ z ∈ S, c ≠ z ∧ dist c z ≤ span 1 1 * (10*n:ℕ) := by
    intro z hz
    obtain ⟨s,hu,rfl⟩ := mem_image.mp hz
    rw [he]
    exact ⟨fun hh => hc ⟨s,hh.symm⟩,mem_disk.mp hu⟩
  have ht := log_mass h hs
  unfold S at ht
  rw [he,sum_image Z_injective.injOn] at ht
  push_cast at ht
  have hn' : (1000:ℝ) ≤ n := by exact_mod_cast hn
  have huv : 0 ≤ (n:ℝ)^2 - 700*n := by nlinarith
  unfold Grid.D at ht
  unfold cap Grid.D
  linarith only [ht,mul_nonneg huv (sq_nonneg (span 1 1))]

theorem patch_size (hn : 1000 ≤ n) :
    99/100 * (Grid.D*n)^2 ≤ (disk 0 (Grid.D*n)).card := by
  classical
  have h : ∀ s, dist 0 (0+Z (turn 1 1 s)) ≤ Grid.D*n →
      0+Z (turn 1 1 s) ∈ (disk 0 (Grid.D*n)).image Z := by
    intro s hs
    rw [zero_add] at *
    exact mem_image.mpr ⟨_,mem_disk.mpr hs,rfl⟩
  have hn' : (1000:ℝ) ≤ n := by exact_mod_cast hn
  have hu : span 1 1 ≤ Grid.D*n := by
    change Grid.D ≤ Grid.D*n
    nlinarith [Grid.D_pos]
  have ht := Frame.tile_count 1 1 h hu
  rw [card_image_of_injective _ Z_injective] at ht
  push_cast at ht
  have he : 0 ≤ (n:ℝ)^2-200*n+100 := by nlinarith
  unfold Grid.D at *
  linarith only [ht,mul_nonneg he (sq_nonneg (span 1 1))]

end FCI.Bose.Pour
