module

public import FCI.BandDC

/-!
# Finite-range endpoint and the exponential cost of cutting the hopping
-/

@[expose] public section
noncomputable section
open Module Matrix Real Filter Topology
namespace FCI.Box
open Fock Level Berry Harmonic _root_.FCI.Frame

theorem local_tail :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      (∀ i j, Summable (cost r (fun z => hop z i j))) ∧
      (∀ s ≤ r, ∀ R, weightedTail s R ≤ exp (-(r-s)*R) * C) ∧
      (∀ R x y i j, ‖h x y i j - cut R x y i j‖ ≤ exp (-r*R)*C) ∧
      ∀ (L H : ℕ) [NeZero L] [NeZero H] (R : ℕ) (t : Twist) (μ : ℝ) (N : ℕ),
      Small (truncated L H R t μ N - parent L H t μ N) (errorScale L H R r C) := by
  obtain ⟨r,C,hr,hc,hh,ht,he⟩ := cut_estimates
  exact ⟨r,C,hr,hc,fun i j => (hh i j).finite,ht,he,fun _ _ _ _ R => cutoff_bound (he R)⟩

theorem allowed_zero {L H : ℕ} {ε : ℝ} (he : 0 ≤ ε) : Allowed (0 : Operators L H) ε := by
  refine ⟨fun i j => contDiff_const,fun _ => ⟨rfl,rfl,?_,?_,small_zero.mono he⟩⟩
  · intro x y
    simp
  · intro x
    simp

/-- Finite-range hopping with precisely the original one onsite repulsion. -/
theorem truncated_hall {L H N : ℕ} [NeZero L] [NeZero H]
    (hm : L*H = 3*N) (hs : 36 < L*H) :
    ∃ (μ δ : ℝ) (R₀ : ℕ), 0 < μ ∧ 0 < δ ∧ ∀ R ≥ R₀,
      let K := fun t => truncated L H R t μ N
      ∃ P : Family L H, SplitTriple N K P δ ∧ chern P = 1 ∧
        (∀ t (ha : (K t).IsSymmetric), Tendsto (rateHall K t ha) (𝓝[>] 0) (𝓝 (equalHall P t))) ∧
        avg (equalHall P) = 1/3 := by
  obtain ⟨μ,δ,R₀,hμ,hd,h⟩ := finite_hall hm hs
  refine ⟨μ,δ,R₀,hμ,hd,fun R hr => ?_⟩
  have hh := h R hr 0 (allowed_zero (by positivity)) 1 (Set.right_mem_Icc.mpr zero_le_one)
  have he : (fun t => cutPath L H R t μ N ((0 : Operators L H) t) 1) =
      (fun t => truncated L H R t μ N) := by
    funext t
    rw [Pi.zero_apply,cutPath_one,add_zero]
  rw [he] at hh
  exact hh

end FCI.Box
