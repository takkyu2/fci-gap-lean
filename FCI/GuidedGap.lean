module

public import FCI.PhysicalIsland
public import FCI.CoarseScale

/-!
# The transported triplet is an invariant, separated subspace of the prescribed charge
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
namespace FCI.Box
open Cooling Fock Screen Flow Flow.Resolution


variable {L H N : ℕ} [NeZero L] [NeZero H] {K μ δ r M j a ε η s m b ρ : ℝ}
  {A B W : EndC L H} {T : Submodule ℂ (Space L H)} {x : Cell L H} {t : Twist}
  {hr : 0 < r} {w : Filtering.Window δ}

theorem Guided.invariant (h : Guided w hr N t M j a ε η A W)
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Stable (carried (track w A W s) (ground L H t N)) (Flow.ramp A W s) := by
  let V := ground L H t N
  let i : Fin (finrank ℂ V) := ⟨0,by rw [show finrank ℂ V = 3 from h.readable.rank]; decide⟩
  let e := stdOrthonormalBasis ℂ V
  have hi := (h.initial.continue_path w h.path.hw (e i).property h.width h.small
    (fun _ hu => h.derivative (e i).property (e.norm_eq_one i) hu) s hs).1
  rintro _ ⟨v,rfl⟩
  have hv := hi v.val v.property
  rw [rotate,Flow.pull_apply,mul_apply_eq_comp,mul_apply_eq_comp] at hv
  exact ⟨⟨_,hv⟩,unit_inverse (track_unit w h.path.hk h.path.hw s) _⟩

theorem Guided.resolved (h : Guided w hr N t M j a ε η A W)
    (he : η ≤ δ/128) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∃ c, Gap (carried (track w A W s) (ground L H t N)) (Flow.ramp A W s) c η δ := by
  obtain ⟨c,hg⟩ := h.band hs
  exact ⟨c,h.initial.pos,he,h.width,ramp_self h.path.hk h.path.hw s,h.invariant hs,
    hg.relax le_rfl (by linarith [h.initial.pos])⟩

theorem Guided.charged (h : Guided w hr N t M j a ε η
    (boundedOp (parent L H t μ N)) W) (s : ℝ) :
    carried (track w (boundedOp (parent L H t μ N)) W s) (ground L H t N) ≤
      chargeSpace L H N := by
  let A := boundedOp (parent L H t μ N)
  let U := track w A W s
  have hc : Conserves U.toLinearMap :=
    (commute_charge U).mp (track_commutes w (self_charge L H)
      h.path.hk ((commute_charge A).mpr (physical_conserves _ _ _)) h.path.hw
      ((commute_charge W).mpr h.path.change.full.conserves) s)
  rintro _ ⟨v,rfl⟩
  exact hc.sector N _ (ground_sector L H N t v.property)

end FCI.Box
