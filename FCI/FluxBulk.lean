module

public import FCI.FluxEquations
public import FCI.FluxCoordinates

/-!
# Physical spectral and propagation data for the twist derivatives
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
namespace FCI.Box
open Cooling Fock Screen Flow Flow.Resolution
namespace Flux

variable {L H : ℕ} [NeZero L] [NeZero H] {r R ρ δ η m b M ε : ℝ}
    {A B C D K J U : EndC L H} {x y : Cell L H} {V : Submodule ℂ (Space L H)}
    {n : ℕ} {t : Twist}
variable {X Y P G : EndC L H} {d : Twist} {c s : ℝ}
variable {F Q : Field L H} {W : Cell L H → Field L H}
variable {Y₁ Y₂ : Terms L H}

open Berry Matrix
variable {S : Family L H} {Z : Operators L H}

open Radius
variable {N : ℕ} {hr : 0 < r} {ℓ C₀ : ℝ}

def hamiltonian (Z : Operators L H) : Field L H := fun t => boundedOp (Z t)

structure Bulk (N : ℕ) (Z : Operators L H) (S : Family L H) (hr : 0 < r)
    (M δ η ℓ : ℝ) : Prop where
  smooth : Smooth S
  energy : Smooth (fun t => matrixOf (Z t))
  mean : avg (equalHall S) = 1/3
  budget : ∀ t, Distributed (Scale.linear L H hr) M (hamiltonian Z t)
  band : ∀ t, ∃ V, field S t = Submodule.starProjection V ∧
    Narrow N δ η ℓ (hamiltonian Z t) V

namespace Bulk
variable (p : Bulk N Z S hr M δ η ℓ)
include p

theorem self (t : Twist) : star (hamiltonian Z t) = hamiltonian Z t := by
  obtain ⟨_,_,h⟩ := p.band t
  exact h.gap.self

theorem variation (d t : Twist) :
    Variation (hamiltonian Z t) (field S t)
      (act (Berry.D d (fun t => matrixOf (Z t)) t)) (act (Berry.D d S t)) := by
  apply along_variation (op_along p.energy d t) (field_along p.smooth d t) p.self
  · intro s
    obtain ⟨V,hv,_⟩ := p.band s
    rw [hv,proj_star]
  · intro s
    obtain ⟨V,hv,_⟩ := p.band s
    rw [hv,projection_sq]
  · intro s
    obtain ⟨V,hv,ht⟩ := p.band s
    rw [hv]
    exact ht.gap.comm

theorem phase (he : (1:ℝ)/4^n ≤ ε) (he' : ε ≤ 1) (hη : η ≤ ε) (hℓ : 3*R ≤ ℓ)
    (ha : ∀ t, Reach (hamiltonian Z t) δ R ε n)
    (hb : ∀ t, Reach (hamiltonian Z t) δ (64*R) ε n) :
    Phase (hamiltonian Z) (field S) δ R ε n := by
  refine ⟨he,he',ha,hb,?_,fun t d _ => ⟨_,_,op_along p.energy d t,field_along p.smooth d t,
    p.variation d t⟩,?_⟩
  · intro t
    obtain ⟨V,hv,ht⟩ := p.band t
    exact ⟨V,_,_,hv,ht.rank,ht.gap⟩
  intro t x A hA
  obtain ⟨V,hv,ht⟩ := p.band t
  rw [hv]
  exact (ht.local_bound x A (Submodule.subset_span ⟨0,hA.enlarge hℓ⟩)).trans
    (mul_le_mul_of_nonneg_right hη (norm_nonneg _))

end Bulk

end Flux
end FCI.Box
