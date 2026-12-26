module

public import FCI.UniformPair
public import FCI.ParentLower

/-!
# Volume-independent lower bound on the physical ground-space complement
-/

@[expose] public section
noncomputable section
namespace FCI.Box

theorem uniform_lower (A : ℕ) :
    ∃ μ₀ d : ℝ, 0 < μ₀ ∧ 0 < d ∧ ∃ m₀, ∀ m ≥ m₀, ∀ L H N [NeZero L] [NeZero H],
      Region A m L H N → ∀ μ ∈ Set.Ioc 0 μ₀, ParentLower L H N μ (μ*d) := by
  obtain ⟨m₁,β,hβ,hg⟩ := uniform_aux A
  obtain ⟨k,hk,C,hc,m₂,hu⟩ := (hg.charge_bound hβ hβ).controls (by positivity)
  let a := (1+k*β)/(7*C)
  let δ := k/(7*C)*β
  have ha : 0 < a := by unfold a; positivity
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨a,δ/a,ha,by positivity,max m₁ m₂,?_⟩
  intro m hm L H N hL hH hw μ hμ
  refine ParentLower.interval (δ := δ) ?_ hμ
  intro t v hv
  rw [show δ = k/(7*C)*β from rfl,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hg m (le_of_max_le_left hm) L H N hw t v hv)
    (by positivity)).trans (hu.energy hc β (le_of_max_le_right hm) hw t v)

end FCI.Box
