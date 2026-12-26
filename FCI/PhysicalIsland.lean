module

public import FCI.MicroBudget

/-!
# A charged triplet for the total Hamiltonian in the original Fock space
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

open Flow Filtering Level

variable {W : Op (Orb (Cell L H))} {Δ s j : ℝ} {b : Window Δ}

omit [NeZero L] [NeZero H] in
theorem self_charge (L H : ℕ) :
    star (boundedOp (charge (Orb (Cell L H)))) = boundedOp (charge (Orb (Cell L H))) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.star_eq_adjoint]
  have he : LinearMap.adjoint (charge (Orb (Cell L H))) = charge (Orb (Cell L H)) := by
    rw [charge,dΓ_adj,Matrix.conjTranspose_one]
  exact DFunLike.congr_fun ((ContinuousLinearMap.adjoint_toLinearMap
    (boundedOp (charge (Orb (Cell L H))))).symm.trans he) v

omit [NeZero L] [NeZero H] in
theorem commute_charge (A : EndC L H) :
    Commute (boundedOp (charge (Orb (Cell L H)))) A ↔ Conserves A.toLinearMap :=
  ⟨fun h v => DFunLike.congr_fun h.eq v,fun h => ContinuousLinearMap.ext h⟩

structure Island (N : ℕ) (η Δ : ℝ) (W : Op (Orb (Cell L H))) : Prop where
  self : W.IsSymmetric
  charge : Conserves W
  bounds : ∃ c : ℝ, ∃ V : Submodule ℂ (Space L H), V ≤ chargeSpace L H N ∧ finrank ℂ V = 3 ∧
    Band V (centered (boundedOp W) c) η Δ

theorem Guided.island (h : Guided b hr N t M j a ε η
    (boundedOp (parent L H t μ N)) (boundedOp W))
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Island N η (3*Δ/2-η) (parent L H t μ N + (s:ℂ) • W) := by
  let A := boundedOp (parent L H t μ N)
  let B := boundedOp W
  have ha : Conserves A.toLinearMap := physical_conserves _ _ _
  have hb : Conserves B.toLinearMap := h.path.change.full.conserves
  let U := track b A B s
  have hu := track_unit b h.path.hk h.path.hw s
  have hc : Conserves U.toLinearMap :=
    (commute_charge U).mp (track_commutes b (self_charge L H)
      h.path.hk ((commute_charge A).mpr ha) h.path.hw ((commute_charge B).mpr hb) s)
  have he : Flow.ramp A B s = boundedOp (parent L H t μ N + (s:ℂ) • W) := by
    rw [Flow.ramp,← Complex.coe_smul]
    rfl
  have hh : (Flow.ramp A B s).toLinearMap.IsSymmetric :=
    to_symm (ramp_self h.path.hk h.path.hw s)
  rw [he] at hh
  obtain ⟨c,hk⟩ := h.band hs
  rw [he] at hk
  refine ⟨hh,ha.add (hb.smul (s:ℂ)),c,_,?_,(carried_rank hu _).trans h.readable.rank,hk⟩
  rintro _ ⟨v,rfl⟩
  exact hc.sector N _ (ground_sector L H N t v.property)

omit [NeZero L] [NeZero H] in
theorem Island.relax {δ : ℝ} (h : Island N η Δ W) (he : η ≤ ε) (hd : δ ≤ Δ) :
    Island N ε δ W := by
  obtain ⟨c,V,hv,hr,hk⟩ := h.bounds
  exact ⟨h.self,h.charge,c,V,hv,hr,hk.relax he hd⟩

end FCI.Box
