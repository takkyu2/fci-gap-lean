module

public import FCI.Bose.Cap.Physical

/-!
# Fixed onsite Hilbert dimension and explicit finite family for the cooling construction
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Cap
open Box MeasureTheory Canonical Hol
variable {L H K n m : ℕ} {t s : Twist} {v w : Full L H K}

def room (L H c : ℕ) := Fintype.card (SiteId L H)*c+c+2

theorem room_gt (L H c : ℕ) : c < room L H c := by unfold room; omega

theorem room_enough (L H c : ℕ) : Fintype.card (SiteId L H)*c+1 < room L H c := by
  unfold room; omega

variable (p : Design)

abbrev Design.depth := p.buffer+2
abbrev Design.space (L H : ℕ) := Full L H p.depth

def Design.net (L H : ℕ) (t : Twist) : Grid L H (room L H p.depth) t :=
  grid L H (room L H p.depth) t

abbrev Design.Index (L H : ℕ) (t : Twist) := (p.net L H t).ChannelId

def Design.jump (L H : ℕ) (t : Twist) : p.Index L H t → Act (SiteId L H) p.depth :=
  joint p.depth (p.net L H t).all p.a

def Design.core (L H : ℕ) (t : Twist) := gramOp (p.jump L H t)

variable [NeZero L] [NeZero H]

theorem Design.form (t : Twist) (u : p.space L H) :
    ip u (p.core L H t u) = fee p.a t u :=
  (p.net L H t).fee (room_gt ..) p.a u

theorem Design.vacuum (t : Twist) (u : p.space L H) :
    ip u (p.core L H t u) = 0 ↔ ∃ ψ : Space L H, includeSpin p.buffer ψ = u ∧ spinCost t ψ = 0 := by
  rw [p.form,fee_kernel]

theorem Design.local_square (hl : p.minimum ≤ L) (hh : p.minimum ≤ H) (t : Twist) (u : p.space L H) :
    1/100 * fee p.a t u + cascade (p.jump L H t) ((p.net L H t).apart p.R) u ≤
      ‖p.core L H t u‖^2 := by
  rw [←p.form]
  exact p.fixed hl hh p.capacity (room_gt ..) (room_enough ..) (p.net L H t) u

end FCI.Bose.Cap
