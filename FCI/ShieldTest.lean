module

public import FCI.SeamBath

/-!
# Test-independent bounds for a twist seam
-/

@[expose] public section
noncomputable section
open Real
namespace FCI.Box.Mesh
open Cooling Fock Screen

structure Precision (P : LocalRates) (r C m ε : ℝ) : Prop where
  trunc : exp (-P.r*m) ≤ ε
  leak : P.leak*m^2*timeFactor m ≤ ε
  seam : C*exp (-r*m) ≤ ε

variable {L H n : ℕ} [NeZero L] [NeZero H] {t : Twist} {P : LocalRates}
    {r C c m ε : ℝ} {x : Cell L H} {A : EndC L H}

theorem Precision.pos (h : Precision P r C m ε) : 0 < ε := (exp_pos _).trans_le h.trunc

def travel (P : LocalRates) (m : ℝ) (L H : ℕ) (ε : ℝ) :=
  Pulse.drift m (L*(H:ℝ)*P.W) P.M ε

theorem Shield.cross (b : Shield P r C c L H t) (ha : Test x m A)
    (hx : Clear x (P.reach*m+m+m)) (he : Precision P r C m ε) (s : Twist) (n : ℕ) :
    CrossTest (ground L H t n) (ground L H s n) A (travel P m L H ε) :=
  ha.cross b.mix b.relax b.j he.leak he.trunc (b.probe ha.size hx he.seam s n)

theorem Shield.lift (b : Shield P r C c L H t) (ha : Test x m A)
    (he : Precision P r C m ε) (n : ℕ) :
    ∃ E B : EndC L H, star E = E ∧
      (∀ v : ground L H t n, E v.val = (readout (ground L H t n) A v).val) ∧
      Supported (sites (inside x (P.reach*m))) 0 B ∧ ‖E-B‖ ≤ ε := by
  obtain ⟨B,hb,_,hd⟩ := ha.lift b.mix he.leak
  exact ⟨b.p.terminal A,B,by rw [b.mix.gap.terminal_star,ha.symm],
    terminal_readout b.relax b.mix.gap ha.localOp.conserves,hb,hd⟩

end FCI.Box.Mesh
