module

public import FCI.Readable
public import FCI.ParentLower

/-!
# The differential estimate and the transported triplet at finite volume
-/

@[expose] public section
noncomputable section
open Finset Module Real Filter Topology
namespace FCI.Box
open Fock Cooling Screen Flow

variable {L H N : ℕ} [NeZero L] [NeZero H] {t : Twist} {V : Submodule ℂ (Space L H)}
  {A B : EndC L H} {x : Cell L H} {ν a ε η m z M : ℝ}

open Filtering
variable {Δ r C μ s j : ℝ} {hr : 0 < r} {q : ℕ} {W : EndC L H}
  {u : Space L H}
  {b : Window Δ}

theorem parent_floor (hd : 0 < Δ) (hm : L*H = 3*N) (hs : 36 < L*H)
    (h : ParentLower L H N μ (2*Δ)) (t : Twist) :
    Flow.Floor (ground L H t N) Δ (boundedOp (parent L H t μ N)) := by
  refine ⟨hd,?_,fun v => (mul_nonneg (by positivity) (sq_nonneg _)).trans
    (h.all hm hs t v),fun _ hv => parent_kills hm hs hv μ,h t⟩
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.star_eq_adjoint]
  exact DFunLike.congr_fun (ContinuousLinearMap.adjoint_toLinearMap
    (boundedOp (parent L H t μ N)) |>.symm.trans (parent_hermitian ..)) v

structure Guided (b : Window Δ) (hr : 0 < r) (N : ℕ) (t : Twist) (M j a ε η : ℝ)
    (A W : EndC L H) : Prop where
  path : Radius.Path hr M j A W
  initial : Flow.Floor (ground L H t N) Δ A
  readable : Readable (ground L H t N) (Radius.finalRate b.κ r M) a ε
  width : 0 ≤ η
  small : η ≤ Δ/8
  errors : L*(H:ℝ)*(12*(j*Radius.finalCost b r M)*ε) ≤ η
  forms : ∃ C : ℝ, ∃ q : ℕ, C*(8*(j*Radius.finalCost b r M)) ≤ 1/4 ∧
    ∀ v, FormBound (ground L H t N) a q v (C*Cooling.val A v)

namespace Guided
variable (h : Guided b hr N t M j a ε η A W)
include h

theorem derivative (hu : u ∈ ground L H t N) (hn : ‖u‖ = 1)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (hg : Segment b (ground L H t N) A W s) :
    RelativeTo u A (Flow.piece b A W s W) η := by
  obtain ⟨Y,hy,he⟩ := h.path.summands b hs
  obtain ⟨C,q,hc,hf⟩ := h.forms
  rw [← hy]
  exact h.readable.relative _ (fun x => (he x).2) (fun x => (he x).1)
    (fun x => piece_stable b h.initial.pos h.path.hk h.path.hw h.initial.stable hs.1 hg (Y x))
    hu hn hf h.initial.positive hc h.errors

theorem band (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∃ c : ℝ, Band (carried (track b A W s) (ground L H t N))
      (centered (Flow.ramp A W s) c) η (3*Δ/2-η) := by
  let V := ground L H t N
  let i : Fin (finrank ℂ V) := ⟨0,by rw [show finrank ℂ V = 3 from h.readable.rank]; decide⟩
  let e := stdOrthonormalBasis ℂ V
  exact ⟨_,h.initial.physical b h.path.hw (e i).property h.width h.small
    (fun _ ht => h.derivative (e i).property (e.norm_eq_one i) ht) hs⟩

end Guided
end FCI.Box
