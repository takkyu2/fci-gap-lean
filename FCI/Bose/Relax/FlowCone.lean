module

public import FCI.Bose.Relax.FlowTerms
public import FCI.Bose.Relax.Equivalent

/-!
# A volume-independent light cone for the gapped cooling dynamics
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Relax
open Box Screen Cooling Cap
variable {L H N : ℕ} [NeZero L] [NeZero H]

def LightCone (p : Pulse (Chamber L H)) (r D : ℝ) :=
  ∀ u : Cell L H, ∀ m ≥ (1:ℝ), ∀ X : Action L H, Supported (sites (inside u m)) 0 X →
    ∀ R ≥ m, ∀ s ≥ (0:ℝ), ∃ Y : Action L H,
      Supported (sites (inside u R)) 0 Y ∧ ‖Y‖ ≤ ‖X‖ ∧
        ‖p.run s X - Y‖ ≤ ‖X‖ * cone r D m R s

theorem JumpTerms.light {p : Pulse (Chamber L H)} {r M W : ℝ} (b : JumpTerms p r M W) :
    LightCone p (r/4) (2*M^2*W) :=
  fun _ _ hm _ hx _ hR _ hs => b.approx hm hx hR hs

theorem light (L H : ℕ) [NeZero L] [NeZero H] (t : Twist) :
    LightCone (flow L H t) speed moment :=
  (terms L H t).light

theorem joint (hl : design.minimum ≤ L) (hh : design.minimum ≤ H) (t : Twist) :
    LightCone (flow L H t) speed moment ∧ Pulse.Gapped (flow L H t) (1/100) (1/200) :=
  ⟨light L H t, gapped hl hh t⟩

theorem slower (hl : design.minimum ≤ L) (hh : design.minimum ≤ H) (t : Twist) :
    Pulse.Gapped (flow L H t) (1/200) (1/400) := by
  have h := gapped hl hh t
  refine ⟨by norm_num,by norm_num,fun v => ?_,fun s hs v => ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) (h.gap v)
  exact (h.decay s hs v).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (by linarith)) ((flow L H t).rate_nn v))

end FCI.Bose.Relax
