module

public import FCI.MetricSymmetry

/-!
# Uniform two-sided local equivalence of all zero-energy sectors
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
structure Link [NeZero L] [NeZero H] (θ : Twist) (a C : ℝ) (U : EndC L H) : Prop where
  unitary : U ∈ _root_.unitary (EndC L H)
  charge : ∀ n v, Sector n v ↔ Sector n (U v)
  high : ∀ v, Low θ v ↔ Low θ (U v)
  zero : ∀ n v, v ∈ ground L H θ n ↔ IsoZero θ n (U v)
  commutes : ∀ u T, Implements T (shiftCell u) (border θ u) → Commute (boundedOp T) U
  localize : ∀ x : Cell L H, ∀ l R : ℝ, 0 ≤ l → 0 ≤ R → ∀ A : EndC L H,
    Supported (sites (inside x (l^2))) 0 A →
    let ε := ‖A‖*C*attenuation a (R-8*l)
    confined x R ε (Flow.pull U A) ∧ confined x R ε (Flow.pull (star U) A)

theorem uniform :
    ∃ a > (0:ℝ), ∃ C ≥ (0:ℝ), ∃ m₀ : ℕ,
      ∀ (L H : ℕ) [NeZero L] [NeZero H], m₀ ≤ L → m₀ ≤ H →
      ∀ θ, ∃ U : EndC L H, Link θ a C U := by
  obtain ⟨b⟩ := window_exists positive
  obtain ⟨r,hr,M,hM,h⟩ := distributed b
  obtain ⟨m₀,hf⟩ := flat
  refine ⟨r/2,by positivity,reach r M,mul_nonneg (rootVolume_nn ..) (exp_pos _).le,m₀,?_⟩
  intro L H _ _ hl hh θ
  have hy := hf L H hl hh θ
  obtain ⟨_,hg⟩ := hy.driven b
  exact ⟨change L H θ b,unit b hy,fun n v => charge_invariant b hy v n,low_invariant b hy,
    fun n v => carry b hy v n,fun _ _ => change_comm b hy,fun _ _ _ hu hv _ ha =>
      both hr hg hM (h L H θ hy) hu ha hv⟩

end MetricPath
end FCI.Box
