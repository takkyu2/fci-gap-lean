module

public import FCI.MetricCarry

/-!
# A common stretched exponential moment for the charge-preserving connection
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

namespace MetricPath

open Flow Filtering Radius Screen
variable (b : Window cutoff)

theorem distributed :
    ∃ (r : ℝ) (hr : 0 < r), ∃ M ≥ (0:ℝ), ∀ (L H : ℕ) [NeZero L] [NeZero H] (θ : Twist),
      Flat cutoff (hamiltonian L H θ) (velocity L H θ) →
      ∀ s ∈ Set.Icc (0:ℝ) 1,
        Distributed (Scale.rooted L H hr) M (connection L H θ b s) := by
  obtain ⟨r,hr,M,hM,h⟩ := costs
  let V := volumeSum (r/2)
  let ν := Radius.exponent b.κ r V M
  have hv : 0 < ν := exponent_pos b hr V hM
  have hf := gain_nn b (volumeSum_pos (r/2))
  have hp := packing_pos hv
  refine ⟨ν/8,by positivity,M*Radius.gain b.mass (volumeSum (r/2))*packing ν,by positivity,?_⟩
  intro L H _ _ θ hh s hs
  obtain ⟨hK,F,hf,he⟩ := h L H θ s hs
  have hk := (hh.floor s hs).self
  refine ⟨fun x => Flow.transport b (hamiltonian L H θ s) (F x),fun x => ?_,?_⟩
  · exact root_series hv (filter_local b hr hM hK hk (hf x)).2
  rw [← transport_sum b hk,he,connection,course_eq b hs]

end MetricPath
end FCI.Box
