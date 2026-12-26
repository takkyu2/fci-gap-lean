module

public import FCI.DenseDemand
public import FCI.FixedCounting

/-!
# Common scales for the full physical interval and every large enough cutoff
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Box
open Cooling Fock Screen


/-- The constants and the deficit estimate are chosen before any of the physical boxes. -/
structure FixedData (K μ δ : ℝ) where
  q : ℕ
  Z : ℝ
  data : StableData K Z q μ δ
  m₀ : ℕ
  size : data.m₀ ≤ m₀
  holes : ∀ (L H N : ℕ) [NeZero L] [NeZero H], m₀ ≤ min L H →
    (max L H:ℕ) ≤ K*(min L H:ℕ) → L*H = 3*N → ∀ t, HoleTest L H N t (q+8) Z

theorem fixed_data :
    ∃ μ₀ d : ℝ, 0 < μ₀ ∧ 0 < d ∧ ∀ μ ∈ Set.Ioc 0 μ₀, ∀ K ≥ (1:ℝ),
      Nonempty (FixedData K μ (μ*d)) := by
  obtain ⟨μ₀,d,hμ,hd,h⟩ := stable_interval
  refine ⟨μ₀,d,hμ,hd,fun μ hu K hk => ?_⟩
  let q := 2048*2051
  have hv : (1:ℝ)/3200 ∈ Set.Ioc (0:ℝ) (1/3200) := ⟨by positivity,le_rfl⟩
  obtain ⟨B,hb,m₁,h₁⟩ := uniform_counting hk hv.1 (q := q+4) (by unfold q; omega)
  obtain ⟨m₂,h₂⟩ := uniform_signals hk
  obtain ⟨Z,hz,he⟩ := h₂ _ hv (q+4) B hb
  obtain ⟨P⟩ := h μ hu K hk q (by decide) Z hz
  refine ⟨q,Z,P,max P.m₀ (max m₁ m₂),le_max_left ..,?_⟩
  intro L H N _ _ hm hK hN t
  obtain ⟨hm₁,hm₂⟩ := max_le_iff.mp (le_of_max_le_right hm)
  exact he L H N hm₂ hK hN t (h₁ L H N hm₁ hK hN t)

end FCI.Box
