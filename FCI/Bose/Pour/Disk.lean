module

public import FCI.Bose.Pour.Sampling

/-!
# Reading the number of particles on both orbitals of a cell patch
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
open scoped Fin.CommRing
variable [NeZero L] [NeZero H]

def region (x : Cell L H) (j : ℕ) := Box.patch 0 (land x) j

theorem local_count (x : Cell L H) (j : ℕ)
    (hi : Set.InjOn (land x) ↑(disk 0 (Grid.D*j))) (v : Space L H) :
    countIn (sites (region x j)) v =
      ∑ p ∈ disk 0 (Grid.D*j) ×ˢ (univ : Finset (Fin 2)), ‖ann (pick x (place p)) v‖^2 := by
  rw [countIn,sites,sum_product,region,Box.patch,sum_image hi,sum_product]
  simp_rw [pick_place]

theorem tagged_count (x : Cell L H) (j : ℕ)
    (hi : Set.InjOn (land x) ↑(disk 0 (Grid.D*j))) (hc : c ∉ Set.range Z)
    (hr : 2 ≤ Grid.D*j) (hh : ‖c‖ ≤ Grid.D*j) (v : Space L H) :
    1/2 * countIn (sites (region x j)) v ≤
      ∑ s ∈ disk c (10*(Grid.D*j)), logWeight c (10*(Grid.D*j)) (Z s) * ‖ann (pick x s) v‖^2 := by
  let U := disk 0 (Grid.D*j) ×ˢ (univ : Finset (Fin 2))
  have hU : U.image place ⊆ disk c (10*(Grid.D*j)) := by
    intro s hs
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
    exact mem_disk.mpr (by linarith [place_dist hr hh hp,dist_nonneg (x := c) (y := Z (place p))])
  rw [local_count x j hi,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hU ?_)
  · rw [sum_image place_inj.injOn]
    exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_right
      (log_half hc _ (place_dist hr hh hp)) (sq_nonneg _)
  · intro s hs _
    have hn : 0 ≤ 10*(Grid.D*j) := by linarith
    refine mul_nonneg (logWeight_nonneg hn ?_) (sq_nonneg _)
    rw [Metric.mem_closedBall,abs_of_nonneg hn,dist_comm]
    exact mem_disk.mp hs

end FCI.Bose.Pour
