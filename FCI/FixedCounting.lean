module

public import FCI.LocalBall
public import FCI.UniformSignals

/-!
# Fixed radius and a local ball from detector counting
-/

@[expose] public section
noncomputable section
open Finset Module Real Filter Topology
namespace FCI.Box
open Fock Cooling Screen
open Radius (Distributed Series Scale)

variable {L H N : ℕ} [NeZero L] [NeZero H] {t : Twist} {V : Submodule ℂ (Space L H)}
  {A B : EndC L H} {x : Cell L H} {ν a ε η m z M : ℝ}

variable {r C μ : ℝ} {hr : 0 < r}

open Level

theorem fixed_of_counting :
    ∃ μ₀ d : ℝ, 0 < μ₀ ∧ 0 < d ∧ ∀ μ ∈ Set.Ioc 0 μ₀, ∀ K ≥ (1:ℝ),
    ∀ ν ∈ Set.Ioc (0:ℝ) (1/3200), ∀ q ≥ 10, ∀ B ≥ (0:ℝ),
    ∃ b > 0, ∃ m₀ R₀ : ℕ, ∀ r ≥ (0:ℝ), ∃ ε > 0,
    ∀ (L H N : ℕ) [NeZero L] [NeZero H], m₀ ≤ min L H →
    (max L H:ℕ) ≤ K*(min L H:ℕ) → L*H = 3*N →
    ∀ t : Twist, DemandBound L H N t ν (q+4) B →
    width b L H ≤ μ*d/128 ∧
    ∀ R ≥ R₀, ∀ W, BallPerturbation r ε W → ∀ s ∈ Set.Icc (0:ℝ) 1,
      let A := cutPath L H R t μ N W s
      Island N (width b L H) (μ*d) A ∧
      ∃ c : ℝ, Levels A c (width b L H) (μ*d) ∧
        Levels (E := ↥(chargeSpace L H N))
          (compress (chargeSpace L H N) A) c (width b L H) (μ*d) := by
  obtain ⟨μ₀,d,hμ,hd,h⟩ := stable_interval
  refine ⟨μ₀,d,hμ,hd,fun μ hu K hk ν hv q hq B hb => ?_⟩
  obtain ⟨m₁,h₁⟩ := uniform_signals hk
  obtain ⟨Z,hZ,hz⟩ := h₁ ν hv (q+4) B hb
  obtain ⟨P⟩ := h μ hu K hk q hq Z hZ
  refine ⟨P.b,P.exponent,max m₁ P.m₀,P.R₀,fun r hr => ?_⟩
  obtain ⟨ε,he,hε⟩ := BallPerturbation.threshold P.p.pos (half_pos P.threshold) hr
  refine ⟨ε,he,?_⟩
  intro L H N _ _ hm hK hN t hD
  obtain ⟨hm₁,hm₂⟩ := max_le_iff.mp hm
  have hv := hz L H N hm₁ hK hN t hD
  obtain ⟨hL,hH⟩ := le_min_iff.mp (P.size.trans hm₂)
  refine ⟨(P.stable L H N hm₂ hK hN).1,fun R hR W hW s hs => ?_⟩
  have hi := P.path hm₂ hK hN hv hR (hε L H W hW) hs
  exact ⟨hi,hi.levels hN (unrestricted hL hH hN).large⟩

end FCI.Box
