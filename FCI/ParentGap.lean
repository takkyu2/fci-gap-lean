module

public import FCI.Chemical

/-!
# A physical parent gap common to all twists of each fixed finite box
-/

@[expose] public section
noncomputable section
open Module
open scoped InnerProductSpace
namespace FCI.Box
open Fock

variable {L H N : ℕ} [NeZero L] [NeZero H]

theorem parent_kills (hm : L*H = 3*N) (hs : 36 < L*H)
    {θ : Twist} {ψ : State (Orb (Cell L H))} (hg : ψ ∈ ground L H θ N) (μ : ℝ) :
    parent L H θ μ N ψ = 0 := by
  rw [← canonical_eq hm hs θ μ] at hg
  exact hg.2

/-- Uniformity in twist, in the entire Fock space. The constants
depend on L,H. There is a whole interval of chemical potentials. -/
theorem parent_gap (hm : L*H = 3*N) (hs : 36 < L*H) :
    ∃ μ₀ δ : ℝ, 0 < μ₀ ∧ 0 < δ ∧ ∀ μ ∈ Set.Ioc 0 μ₀, ∀ θ : Twist,
      (∀ ψ, 0 ≤ energy (parent L H θ μ N) ψ) ∧
      LinearMap.ker (parent L H θ μ N) = ground L H θ N ∧
      finrank ℂ (LinearMap.ker (parent L H θ μ N)) = 3 ∧
      (∀ ψ ∈ (ground L H θ N)ᗮ, μ*δ*‖ψ‖^2 ≤ energy (parent L H θ μ N) ψ) := by
  obtain ⟨δ,hδ,hd⟩ := penalty_gap hm hs
  obtain ⟨μ₀,hμ₀,h⟩ := physical_comparison hm hs
  refine ⟨μ₀,δ,hμ₀,hδ,fun μ hμ θ => ?_⟩
  have ht := h μ hμ.1 hμ.2 θ
  have he : LinearMap.ker (parent L H θ μ N) = ground L H θ N := by
    ext ψ
    rw [LinearMap.mem_ker]
    refine ⟨fun hψ => ?_,fun hg => parent_kills hm hs hg μ⟩
    have hp := ht ψ
    rw [energy,hψ,inner_zero_right,Complex.zero_re] at hp
    exact (penalty_zero hm hs).mp (le_antisymm (nonpos_of_mul_nonpos_right hp hμ.1)
      (penalty_nonneg N θ ψ))
  refine ⟨fun ψ => (mul_nonneg hμ.1.le (penalty_nonneg N θ ψ)).trans (ht ψ),he,
    by rw [he,ground_three hm],fun ψ hψ => ?_⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hd θ ψ hψ) hμ.1.le).trans (ht ψ)

/-- No chemical shift is needed for the canonical gap. -/
theorem canonical_gap (hm : L*H = 3*N) (hs : 36 < L*H) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ θ : Twist, ∀ μ : ℝ,
      finrank ℂ (canonicalKernel L H θ μ N) = 3 ∧
      ∀ ψ ∈ (canonicalKernel L H θ μ N)ᗮ, Sector N ψ →
        δ*‖ψ‖^2 ≤ energy (parent L H θ μ N) ψ := by
  obtain ⟨δ,hδ,hd⟩ := penalty_gap hm hs
  refine ⟨δ,hδ,fun θ μ => ⟨exact_triplet hm hs θ μ,fun ψ hψ hn => ?_⟩⟩
  rw [canonical_eq hm hs] at hψ
  have h := hd θ ψ hψ
  rw [penalty,deficit_zero.mpr hn.atLeast,add_zero] at h
  simpa only [energy,parent,hn.fixed] using h

end FCI.Box
