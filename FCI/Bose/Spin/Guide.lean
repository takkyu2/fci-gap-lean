module

public import FCI.Bose.Spin.Readable

/-!
# Closing the spectral continuation from the form bound
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Cooling Screen Flow

section
variable {L H N : ℕ} [NeZero L] [NeZero H] {t : Twist} {V : Submodule ℂ (Space L H)}
  {A B : EndC L H} {x : Cell L H} {ν a ε η m z M : ℝ}

open Filtering
variable {Δ r C μ s j : ℝ} {hr : 0 < r} {q : ℕ} {W : EndC L H}
  {u : Space L H}
  {b : Window Δ}
end

section


variable {L H N : ℕ} [NeZero L] [NeZero H] {t : Twist} {V : Submodule ℂ (Space L H)}
  {A B : EndC L H} {x : Cell L H} {ν a ε η m z M : ℝ}

open Filtering
variable {Δ r C μ s j : ℝ} {hr : 0 < r} {q : ℕ} {W : EndC L H}
  {u : Space L H}
  {b : Window Δ}

structure Guided (b : Window Δ) (hr : 0 < r) (N : ℕ) (t : Twist) (M j a ε η : ℝ)
    (A W : EndC L H) : Prop where
  path : Path hr M j A W
  initial : Flow.Floor (Bose.ground L H t N) Δ A
  readable : Readable (Bose.ground L H t N) (Radius.finalRate b.κ r M) a ε
  width : 0 ≤ η
  small : η ≤ Δ/8
  errors : L*(H:ℝ)*(12*(j*Radius.finalCost b r M)*ε) ≤ η
  forms : ∃ C : ℝ, ∃ q : ℕ, C*(8*(j*Radius.finalCost b r M)) ≤ 1/4 ∧
    ∀ v, FormBound (Bose.ground L H t N) a q v (C*Cooling.val A v)

namespace Guided
variable (h : Guided b hr N t M j a ε η A W)
include h

theorem derivative (hu : u ∈ Bose.ground L H t N) (hn : ‖u‖ = 1)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (hg : Segment b (Bose.ground L H t N) A W s) :
    RelativeTo u A (Flow.piece b A W s W) η := by
  obtain ⟨Y,hy,he⟩ := h.path.summands b hs
  obtain ⟨C,q,hc,hf⟩ := h.forms
  rw [← hy]
  exact h.readable.relative _ (fun x => (he x).2) (fun x => (he x).1)
    (fun x => piece_stable b h.initial.pos h.path.hk h.path.hw h.initial.stable hs.1 hg (Y x))
    hu hn hf h.initial.positive hc h.errors

theorem band (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∃ c : ℝ, Band (carried (track b A W s) (Bose.ground L H t N))
      (centered (Flow.ramp A W s) c) η (3*Δ/2-η) := by
  let V := Bose.ground L H t N
  let i : Fin (finrank ℂ V) := ⟨0,by rw [show finrank ℂ V = 2 from h.readable.rank]; decide⟩
  let e := stdOrthonormalBasis ℂ V
  exact ⟨_,h.initial.physical b h.path.hw (e i).property h.width h.small
    (fun _ ht => h.derivative (e i).property (e.norm_eq_one i) ht) hs⟩

end Guided
end

end FCI.Bose.Spin
