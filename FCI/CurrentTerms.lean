module

public import FCI.CurrentEdge

/-!
# Local current terms have a bound independent of the torus
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
namespace FCI.Box
open Cooling Fock Screen Flow Flow.Resolution
namespace Flux

variable {L H : ℕ} [NeZero L] [NeZero H] {r R ρ δ η m b M ε : ℝ}
    {A B C D K J U : EndC L H} {x y : Cell L H} {V : Submodule ℂ (Space L H)}
    {n : ℕ} {t : Twist}
variable {X Y P G : EndC L H} {d : Twist} {c s : ℝ}
variable {F Q : Field L H} {W : Cell L H → Field L H}

open _root_.FCI.Frame
open scoped Fin.CommRing ComplexConjugate
variable {z : Cell L H} {u v : Site}

variable {D₀ : ℝ} {Y₁ Y₂ : Terms L H}


open Berry
variable {κ a ℓ ν : ℝ} {S : Family L H} {E : Operators L H} {N R₀ : ℕ} {hr : 0 < r}

open Radius
variable {D N₁ C : ℝ}

def currentPiece (Y₁ : Terms L H) (t d : Twist) : Terms L H :=
  fun x => phased seamUnit x (wireFlow Y₁ d x) t

omit [NeZero L] [NeZero H] in
theorem piece_ne (h : currentPiece Y₁ t d x ≠ 0) : bracket (gate x d) (Y₁ x) ≠ 0 := by
  intro he
  exact h (by simp [currentPiece,phased,wireFlow,he])

theorem current_local (hy : Localized D ν Y₁) (hD : 1 ≤ D) (hd : Axis d) (t : Twist) :
    Localized D (196*D^2*ν) (currentPiece Y₁ t d) := by
  refine ⟨fun x => seam_keep x t (gate_disk x d (hy.disk x)),fun x => ?_⟩
  have hn := (norm_nonneg _).trans (hy.norm x)
  refine (Flow.pull_norm (seam_unit x t) _).trans ?_
  rw [wireFlow,local_gate (hy.disk x)]
  refine (norm_sum_le ..).trans ((sum_le_sum (g := fun _ => 2*1*ν)
    (fun i _ => (bracket_norm ..).trans ?_)).trans ?_)
  · gcongr
    · exact gatePart_bound hd _ _
    · exact hy.norm x
  rw [sum_const, nsmul_eq_mul, sites, card_product, card_univ,Fintype.card_fin]
  push_cast
  calc
    _ ≤ 49*D^2*2*(2*1*ν) := by gcongr; exact inside_card x hD
    _ = _ := by ring

omit [NeZero L] [NeZero H] in
theorem current_along (Y₁ : Terms L H) (t d : Twist) :
    Along (total seamUnit Y₁) d t (∑ x, currentPiece Y₁ t d x) := seam_total Y₁ t d

end Flux
end FCI.Box
