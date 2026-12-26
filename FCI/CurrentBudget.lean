module

public import FCI.CurrentGlobal
public import FCI.SeamBound

/-!
# Budgets for derivatives of the physical Hamiltonian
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

variable {ζ : ℝ} (w : Filtering.Window (δ/2))

def derivative (E : Operators L H) (d t : Twist) :=
  act (Berry.D d (fun u => matrixOf (E u)) t)

theorem Bulk.derivative_eq (p : Bulk N E S hr M δ ε ℓ)
    (he : hamiltonian E = total seamUnit Y₁) (d t : Twist) :
    derivative E d t = ∑ x, currentPiece Y₁ t d x := by
  have hf : Along (hamiltonian E) d t (derivative E d t) := op_along p.energy d t
  rw [he] at hf
  exact hf.unique (current_along ..)

theorem Bulk.currents (p : Bulk N E S hr M δ ε ℓ) (hu : 0 ≤ M) (hm : 1 ≤ m)
    (hK : (max L H:ℕ) ≤ κ*m) (hD : 1 ≤ D) (hc : 2*D < (min L H:ℕ)) (hd : D ≤ ℓ)
    (hy : Localized D ν Y₁) (he : hamiltonian E = total seamUnit Y₁)
    (ht : Narrow N δ ε ℓ (hamiltonian E t) V) :
    Switch.Currents w V (hamiltonian E t) (derivative E dx t) (derivative E dy t)
      ε (extensive w κ (196*D^2*ν) * m^2) (crossCost w D (196*D^2*ν) r M) := by
  have ha := current_local hy hD (Or.inl rfl) t
  have hb := current_local hy hD (Or.inr rfl) t
  have hh := extensive_one w ((norm_nonneg _).trans (ha.norm 0)) hm κ
  obtain ⟨hl,hx⟩ := current_total w ht hK ha hd
  obtain ⟨hr',hz⟩ := current_total w ht hK hb hd
  rw [p.derivative_eq he dx,p.derivative_eq he dy]
  exact ⟨hh.1,hh.2,hl,hr',hx,hz,current_growth w (p.budget t) hu (p.self t) hD hc hy t⟩

def actual (E : Operators L H) (d t : Twist) := act (Berry.current (fun u => matrixOf (E u)) d t)

omit [NeZero L] [NeZero H] in
theorem actual_eq (E : Operators L H) (d t : Twist) : actual E d t = -derivative E d t :=
  map_neg _ _

end Flux
end FCI.Box
