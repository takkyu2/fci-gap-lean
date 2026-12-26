module

public import FCI.Bose.Relax.LocalDifference

/-!
# Exponential local convergence uniform in volume and twist
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Relax
open Box Screen Cooling
variable {L H : ℕ} [NeZero L] [NeZero H] {p : Pulse (Chamber L H)}
  {C r D t m : ℝ} {u : Cell L H} {X : Action L H}

def LocalMixing (p : Pulse (Chamber L H)) (B : ℝ) :=
  ∀ u : Cell L H, ∀ m ≥ (1:ℝ), ∀ X : Action L H, Supported (sites (inside u m)) 0 X →
    ∀ t ≥ (0:ℝ), ‖p.run t X - p.terminal X‖ ≤ B*m^2*‖X‖*timeFactor t

theorem MixingData.mix (h : MixingData p r D C) : LocalMixing p (mixCost r D C) := by
  intro u m hm X hx t ht
  have hb := mul_nonneg (mul_nonneg (stepCost_nn r D h.rate.nn) (sq_nonneg m)) (norm_nonneg X)
  rw [norm_sub_rev]
  refine (telescope hb ht (h.gap.op_tends X)
    (fun s hs => h.step hm hx hs (by linarith) le_rfl)).trans_eq ?_
  unfold mixCost
  ring

theorem uniform_data (hl : Cap.design.minimum ≤ L) (hh : Cap.design.minimum ≤ H) (t : Twist) :
    MixingData (flow L H t) speed moment ceiling :=
  ⟨speed_pos,moment_nn,slower hl hh t,⟨ceiling_nn,fun _ _ hv => by
    rw [← mul_assoc]; exact rate_ceiling _ hv⟩,light L H t⟩

theorem uniform_mix (hl : Cap.design.minimum ≤ L) (hh : Cap.design.minimum ≤ H) (t : Twist) :
    LocalMixing (flow L H t) (mixCost speed moment ceiling) := (uniform_data hl hh t).mix

end FCI.Bose.Relax
