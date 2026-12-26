module

public import FCI.Bose.Winding
public import FCI.Bose.Removal

/-!
# Three or more hard-core particles force zero pair amplitude everywhere
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock

open _root_.FCI.Frame
variable {L H : ℕ} {x y : ℝ} {z w u : ℂ} {i j : Site} {α β : Fin 2}

open Matrix

open Box
variable {N n : ℕ} {θ : Twist} {ψ : Space L H} {p : Orb (Cell L H)}

def extraMark (p i : Orb (Cell L H)) := 1 + if i = p then 1 else 0

theorem extra_count (p : Orb (Cell L H)) :
    ∑ i, (extraMark p i : ℝ) = 2*L*H+1 := by
  simp [extraMark,sum_add_distrib]
  ring

theorem extra_zero (h : Low (plane L H θ) ψ) {s : Config L H} (hp : p ∈ s) :
    AtMarks (2*L) H tile (diagonalPair θ ψ) (observe s) (extraMark p) := by
  intro i j n hn
  by_cases hi : n = 0
  · rw [hi,iteratedDeriv_zero,pair_at h,map_zero]
  obtain ⟨rfl,he⟩ : n = 1 ∧ i = p := by
    unfold extraMark at hn
    split at hn
    · exact ⟨by omega,by assumption⟩
    omega
  subst i
  rw [iteratedDeriv_one,observe_at]
  exact killed (removed_deriv h p j) hp

theorem pair_annihilates [NeZero L] [NeZero H]
    (h : Low (plane L H θ) ψ) (hn : AtLeast 3 ψ) : diagonalPair θ ψ = 0 := by
  ext1 z
  change diagonalPair θ ψ z = 0
  by_contra hc
  obtain ⟨s,hs⟩ := some_component hc
  have ha : AtLeast 1 (diagonalPair θ ψ z) := take_one (take_one hn _) _
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (ha s hs)
  have hd := diagonal_diff θ ψ
  have hg := growth_of_periods hd.continuous (pair_covariant θ ψ)
  have hb : ∀ i, 0 < extraMark p i := fun i => by unfold extraMark; omega
  have hu := degree_marks tile_distinct zero_le_one hd
    (show observe s (diagonalPair θ ψ z) ≠ 0 from hs) hg hb (extra_zero h hp)
  rw [extra_count] at hu
  push_cast at hu
  linarith

theorem hard_pair [NeZero L] [NeZero H] (hn : Sector N ψ) (hN : 3 ≤ N) (μ : ℝ)
    (h : hard L H θ μ N ψ = 0) (z : ℂ) :
    probe L H θ z (probe L H θ z ψ) = 0 :=
  congrFun (pair_annihilates ((kernel_fixed hn μ).mp h) (fun s hs => hN.trans (hn s hs).ge)) z

end FCI.Bose
