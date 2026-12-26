module

public import FCI.BathTerms
public import FCI.JumpCone
public import FCI.CoolingTransfer

/-!
# Uniform local dynamics with a controlled limiting charge

The light cone, relaxation and physical energy comparison refer to
one and the same dynamics at each twist.
-/

@[expose] public section
noncomputable section
namespace FCI.Box
open Cooling Screen Fock

variable {L H N : ℕ} [NeZero L] [NeZero H]

def LightCone (p : Pulse (Space L H)) (r D : ℝ) :=
  ∀ u : Cell L H, ∀ m ≥ (1:ℝ), ∀ X : EndC L H, Supported (sites (inside u m)) 0 X →
    ∀ R ≥ m, ∀ s ≥ (0:ℝ), ∃ Y : EndC L H,
      Supported (sites (inside u R)) 0 Y ∧ ‖Y‖ ≤ ‖X‖ ∧
        ‖p.run s X - Y‖ ≤ ‖X‖ * cone r D m R s

theorem JumpTerms.light {p : Pulse (Space L H)} {r M W : ℝ} (b : JumpTerms p r M W) :
    LightCone p (r/4) (2*M^2*W) :=
  fun _ _ hm _ hx _ hR _ hs => b.approx hm hx hR hs

theorem uniform_light_cone :
    ∃ R ≥ (1:ℝ), ∃ B ≥ R, ∃ K ≥ (0:ℝ), ∃ μ₀ > 0, ∃ D > 0,
    ∃ r > 0, ∃ M > 0, ∃ W ≥ (0:ℝ), ∃ m₀ : ℕ,
    ∀ (L H N : ℕ) [NeZero L] [NeZero H], m₀ ≤ L → m₀ ≤ H → L*H = 3*N →
    ∀ t : Twist, ∃ b : Bath L H t R K B (1/400),
      Nonempty (JumpTerms b.channel r M W) ∧ LightCone b.channel (r/4) (2*M^2*W) ∧
      ∀ μ ∈ Set.Ioc 0 μ₀, Cooled b.channel t N μ (400*(K+2)) (D/μ) := by
  obtain ⟨R,hR,B,hB,K,hK,μ₀,hμ,D,hD,m₀,h⟩ := uniform_cooling_transfer
  obtain ⟨P,hP⟩ := instrument
  have hm := P.Mpos
  refine ⟨R,hR,B,hB,K,hK,μ₀,hμ,D,hD,P.r,P.pos,1*Real.exp (P.r*B)*P.M^4,by positivity,
    6*2^⌈K⌉₊*volumeSum (P.r/4),mul_nonneg (by positivity) (volumeSum_pos _),m₀,?_⟩
  intro L H N hL hH hl hh he t
  obtain ⟨b,hb⟩ := h L H N hl hh he t
  let a := b.terms (zero_le_one.trans (hR.trans hB)) hP
  exact ⟨b,⟨a⟩,a.light,hb⟩

end FCI.Box
