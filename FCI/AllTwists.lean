module

public import FCI.CompactTwists

/-!
# The contact estimate at fixed volume, with one constant for all twists
and all particle numbers, including superpositions in the lower band.
-/

@[expose] public section
noncomputable section
namespace FCI.Box
open Fock

variable {L H N : ℕ} [NeZero L] [NeZero H]

theorem all_comparison (hm : L*H = 3*N) (hs : 36 < L*H) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ θ (ψ : State (Orb (Cell L H))),
      contact θ ψ ≤ C*(energy (bare (hopping L H θ)) ψ + deficit N ψ) := by
  obtain ⟨C,_,h⟩ := all_density hm hs
  exact ⟨max 1 (2*L*H*C),le_max_left _ _,fun θ ψ => integrate_density (h θ ψ)⟩

theorem all_O5 (hm : L*H = 3*N) (hs : 36 < L*H) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ θ (ψ : State (Orb (Cell L H))), Low θ ψ →
      contact θ ψ ≤ C*(samples (lower L H θ) ψ + deficit N ψ) := by
  obtain ⟨C,hC,h⟩ := all_comparison hm hs
  exact ⟨C,hC,fun θ ψ hl => (h θ ψ).trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (bare_le_samples hl) _) (zero_le_one.trans hC))⟩

end FCI.Box
