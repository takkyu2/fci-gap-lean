module

public import FCI.LocalMixing
public import FCI.TerminalOp

/-!
# A uniform time estimate in the physical algebra
-/

@[expose] public section
noncomputable section
namespace FCI.Box
open Cooling

theorem uniform_mixing :
    ∃ r > 0, ∃ M > 0, ∃ W ≥ (0:ℝ), ∃ C ≥ (0:ℝ), ∃ B ≥ (0:ℝ),
    ∃ μ₀ > 0, ∃ c ≥ (1:ℝ), ∃ D > 0, ∃ m₀ : ℕ,
    ∀ (L H N : ℕ) [NeZero L] [NeZero H], m₀ ≤ L → m₀ ≤ H → L*H = 3*N →
    ∀ t : Twist, ∃ p : Pulse (Space L H), Nonempty (JumpTerms p r M W) ∧
      MixingData p (r/4) (2*M^2*W) C ∧ LocalMixing p B ∧
      ∀ μ ∈ Set.Ioc 0 μ₀, Cooled p t N μ c (D/μ) := by
  obtain ⟨_,_,_,_,K,hK,μ₀,hμ,D,hD,r,hr,M,hM,W,hW,m₀,h⟩ := uniform_light_cone
  obtain ⟨C,hC,hc⟩ := aux_upper
  refine ⟨r,hr,M,hM,W,hW,C,hC,mixCost (r/4) (2*M^2*W) C,mixCost_nn _ _ hC,
    μ₀,hμ,400*(K+2),by linarith,D,hD,m₀,?_⟩
  intro L H N hL hH hl hh he t
  obtain ⟨b,ha,hb,hp⟩ := h L H N hl hh he t
  have hh' := hp μ₀ ⟨hμ,le_rfl⟩
  have hmix : MixingData b.channel (r/4) (2*M^2*W) C :=
    ⟨by positivity,by positivity,hh'.gap,⟨hC,fun v => by rw [b.rate_val]; exact hc t v⟩,hb⟩
  exact ⟨b.channel,ha,hmix,hmix.mix,hp⟩

end FCI.Box
