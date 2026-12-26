module

public import FCI.Bose.Spin.CenterBand
public import FCI.SplitScale

/-!
# Exponential splitting and local indistinguishability at fixed hopping radius
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Cooling Screen Flow
open Flow.Resolution

section
variable {L H N : ℕ} [NeZero L] [NeZero H] {K μ δ r M j a ε η s m b ρ : ℝ}
  {A B W : EndC L H} {T : Submodule ℂ (Space L H)} {x : Cell L H} {t : Twist}
  {hr : 0 < r} {w : Filtering.Window δ}

structure Narrow (N : ℕ) (δ η m : ℝ) (A : EndC L H)
    (T : Submodule ℂ (Space L H)) : Prop where
  sector : T ≤ chargeSpace L H N
  rank : finrank ℂ T = 2
  gap : Gap T A (Net.pairMean T A) η δ
  conserve : Conserves A.toLinearMap
  local_bound : ∀ x : Cell L H, ∀ B : EndC L H,
    B ∈ spinSpace (sites (inside x m)) → ‖centeredPart T B‖ ≤ η*‖B‖

theorem Narrow.island (h : Narrow N δ η m A T) : Island N η δ A.toLinearMap :=
  ⟨to_symm h.gap.self,h.conserve,_,T,h.sector,h.rank,h.gap.band⟩

namespace FixedData
variable (P : FixedData K μ δ)

structure Accuracy (P : FixedData K μ δ) where
  ρ : ℝ
  b : ℝ
  radius : 0 < ρ
  pos : 0 < b
  m₀ : ℕ
  size : P.m₀ ≤ m₀
  bound : ∀ (L H : ℕ), m₀ ≤ min L H → (max L H:ℕ) ≤ K*(min L H:ℕ) →
    exp (-b*(min L H:ℕ)) ≤ δ/2/128
  all : ∀ {r ε : ℝ}, P.Tolerance r ε →
    ∀ (L H N : ℕ) [NeZero L] [NeZero H], m₀ ≤ min L H →
    (max L H:ℕ) ≤ K*(min L H:ℕ) → L*H = 2*N →
    ∀ t : Twist, ∀ R ≥ P.R₀, ∀ W, BallPerturbation r ε W → ∀ s ∈ Set.Icc (0:ℝ) 1,
    ∃ T : Submodule ℂ (Space L H), Narrow N (δ/2) (exp (-b*(min L H:ℕ))) (ρ*(min L H:ℕ))
      (boundedOp (Short.path L H R t μ N W s)) T

theorem accuracy : Nonempty P.Accuracy := by
  obtain ⟨ρ,hρ,a,ha,m₁,hm₁,h₁⟩ := P.local_band
  obtain ⟨b,hb,m₂,h₂⟩ := split_scale P.p.pos hρ ha P.gap
    (add_nonneg (base_nn P.p μ) zero_le_one) K
  refine ⟨ρ,b,hρ,hb,max m₁ m₂,hm₁.trans (le_max_left ..),
    fun L H hl hk => (h₂ L H (le_of_max_le_right hl) hk).1,?_⟩
  intro r ε ht L H N _ _ hl hk hn t R hR W hW s hs
  obtain ⟨hv,he,hd⟩ := h₂ L H (le_of_max_le_right hl) hk
  obtain ⟨T,hT⟩ := h₁ ht L H N (le_of_max_le_left hl) hk hn t R hR W hW s hs
  obtain ⟨c,hg⟩ := hT.gap
  have hb' := trace_band hg hT.rank ((hT.energy (by positivity)).trans hd)
  refine ⟨T,hT.sector,hT.rank,⟨half_pos hg.positive,hv,(exp_pos _).le,hg.self,hg.stable,hb'⟩,
    hT.localSum.full.conserves,fun x B hB => ?_⟩
  exact (hT.test.charged_norm hT.sector (by positivity) hB).trans
    (mul_le_mul_of_nonneg_right (by linarith only [he]) (norm_nonneg _))

end FixedData
end

end FCI.Bose.Spin
