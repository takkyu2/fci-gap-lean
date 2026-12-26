module

public import FCI.Bose.Spin.Ball

/-!
# An isolated band of two levels on the physical spin space
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Cooling Screen Flow
variable {L H N : ℕ} [NeZero L] [NeZero H] {t : Twist} {V : Submodule ℂ (Space L H)}
  {A B : EndC L H} {x : Cell L H} {ν a ε η m z M : ℝ}
variable {r C μ : ℝ} {hr : 0 < r}
open Filtering Level
variable {W : Op (Orb (Cell L H))} {Δ s j : ℝ} {b : Window Δ}

section
structure Island (N : ℕ) (η Δ : ℝ) (W : Op (Orb (Cell L H))) : Prop where
  self : W.IsSymmetric
  charge : Conserves W
  bounds : ∃ c : ℝ, ∃ V : Submodule ℂ (Space L H), V ≤ chargeSpace L H N ∧ finrank ℂ V = 2 ∧
    Band V (centered (boundedOp W) c) η Δ

theorem Guided.island (h : Guided b hr N t M j a ε η
    (boundedOp (hard L H t μ N)) (boundedOp W))
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Island N η (3*Δ/2-η) (hard L H t μ N + (s:ℂ) • W) := by
  let A := boundedOp (hard L H t μ N)
  let B := boundedOp W
  have ha : Conserves A.toLinearMap := spin_conserves _ _ _
  have hb : Conserves B.toLinearMap := h.path.change.full.conserves
  let U := track b A B s
  have hu := track_unit b h.path.hk h.path.hw s
  have hc : Conserves U.toLinearMap :=
    (commute_charge U).mp (track_commutes b (self_charge L H)
      h.path.hk ((commute_charge A).mpr ha) h.path.hw ((commute_charge B).mpr hb) s)
  have he : Flow.ramp A B s = boundedOp (hard L H t μ N + (s:ℂ) • W) := by
    rw [Flow.ramp,← Complex.coe_smul]
    rfl
  have hh : (Flow.ramp A B s).toLinearMap.IsSymmetric :=
    to_symm (ramp_self h.path.hk h.path.hw s)
  rw [he] at hh
  obtain ⟨c,hk⟩ := h.band hs
  rw [he] at hk
  refine ⟨hh,ha.add (hb.smul (s:ℂ)),c,_,?_,(carried_rank hu _).trans h.readable.rank,hk⟩
  rintro _ ⟨v,rfl⟩
  exact hc.sector N _ (Bose.ground_sector L H N t v.property)

omit [NeZero L] [NeZero H] in
theorem Island.relax {δ : ℝ} (h : Island N η Δ W) (he : η ≤ ε) (hd : δ ≤ Δ) :
    Island N ε δ W := by
  obtain ⟨c,V,hv,hr,hk⟩ := h.bounds
  exact ⟨h.self,h.charge,c,V,hv,hr,hk.relax he hd⟩
end

end FCI.Bose.Spin
