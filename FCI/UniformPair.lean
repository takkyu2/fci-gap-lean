module

public import FCI.Retain

/-!
# Uniform coercivity with a retained distant term

The side threshold in the pair inequality is independent of the twist,
the filling and the aspect ratio. Neither detection is normalized by its
probability. The removal and comparison steps use the full Fock space.
-/

@[expose] public section
noncomputable section
namespace FCI.Box
open Fock Level

theorem pair_square :
    ∃ R ≥ (1:ℝ), ∃ m₀ : ℕ, ∀ L H : ℕ, ∀ [NeZero L] [NeZero H], m₀ ≤ L → m₀ ≤ H →
      ∀ t : Twist, PairSquare L H t R (1/200) := by
  obtain ⟨B,hB⟩ := cellBound_exists
  obtain ⟨m₁,hu⟩ := cross_paid
  refine ⟨64+2*B,by linarith [hB.1],max 130 m₁,?_⟩
  intro L H hL hH hl hh t v
  have hi := hu L H (le_of_max_le_right hl) (le_of_max_le_right hh) (original t) v
  rw [mOperator_original,show mContact (original t) v = contact t v from rfl] at hi
  linarith only [hi,near_lower (original t) v,
    retained_local t v (le_of_max_le_left hl) (le_of_max_le_left hh) hB]

theorem full_square :
    ∃ R ≥ (1:ℝ), ∃ m₀, ∀ A, SquareBound A m₀ R (1/200) := by
  obtain ⟨R,hR,m₀,hu⟩ := pair_square
  refine ⟨R,hR,m₀,fun A => PairBound.full ?_ (by norm_num)⟩
  intro m hm L H N hL hH hw t
  rw [← hw.size] at hm
  exact hu L H (le_min_iff.mp hm).1 (le_min_iff.mp hm).2 t

theorem uniform_aux (A : ℕ) : ∃ m₀, ∃ β > 0, AuxGap A m₀ β β := by
  obtain ⟨R,hR,m₀,h⟩ := full_square
  exact ⟨m₀,(h A).gap hR (by norm_num)⟩

theorem uniform_comparison (A : ℕ) :
    ∃ k > 0, ∃ C > 0, ∃ m₁, Controls A k C m₁ := by
  obtain ⟨m₀,β,hβ,h⟩ := uniform_aux A
  exact (h.charge_bound hβ hβ).controls (by positivity)

theorem uniform_O5 (A : ℕ) : UniformO5 A := by
  obtain ⟨_,hk,_,hc,_,h⟩ := uniform_comparison A
  exact h.o5 hk hc

theorem uniform_cluster (A : ℕ) :
    ∃ μ > 0, ∃ δ > 0, ∃ m₀, ∀ m ≥ m₀, ∀ (L H N : ℕ) [NeZero L] [NeZero H],
      Region A m L H N → ∀ t : Twist,
        Cluster (parent L H t μ N) 0 δ ∧
        Cluster (E := ↥(chargeSpace L H N))
          (compress (chargeSpace L H N) (parent L H t μ N)) 0 δ := by
  obtain ⟨m₀,β,hβ,h⟩ := uniform_aux A
  exact h.physical hβ hβ

end FCI.Box
