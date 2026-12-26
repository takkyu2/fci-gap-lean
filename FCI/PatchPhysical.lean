module

public import FCI.PatchLift
public import FCI.PatchTail

/-!
# A simultaneous motion on the original physical zero sectors
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

namespace Motion

open Matrix
variable [NeZero L] [NeZero H] (θ : Twist) (u v z : ℂ)

open Flow Cooling Screen MetricPath
open Radius (Series)

namespace Schedule
variable (f : Schedule L H) (P : Params) {c x : Cell L H} {A : EndC L H}
variable {l d b m C B M K : ℝ}

def advance (U : EndC L H) := Flow.pull U (star (f.move θ P))

variable {θ} {U : EndC L H} {r η J : ℝ} {w : Space L H} {n : ℕ}

omit [NeZero L] [NeZero H] in
theorem advance_apply (θ : Twist) (U : EndC L H) (w : Space L H) :
    f.advance θ P U w = star U (star (f.move θ P) (U w)) := by
  rw [advance,Flow.pull_apply,mul_apply_eq_comp,mul_apply_eq_comp]

theorem advance_unit (hu : Link θ η J U) :
    f.advance θ P U ∈ _root_.unitary (EndC L H) := by
  rw [advance,Flow.pull_apply]
  exact (_root_.unitary (EndC L H)).mul_mem
      ((_root_.unitary (EndC L H)).mul_mem (unit_star hu.unitary) (unit_star unit)) hu.unitary

theorem advance_zero (hu : Link θ η J U)
    (hf : Floor (dark L H θ) cutoff (iso L H θ)) (hw : w ∈ ground L H θ n) :
    f.advance θ P U w ∈ ground L H θ n := by
  rw [hu.zero,advance_apply,unit_inverse hu.unitary]
  exact f.preserve P hf ((hu.zero _ _).mp hw)

variable {P f} {a : Site}

def stepCost (P : Params) (L H : ℕ) (K C B d b r η J : ℝ) :=
  6*(1+2*J)*(error P L H K C B d b + attenuation (liftedRate r η/32) b)

theorem Matches.physical (hm : f.Matches (x+cellOf L H a) (Z a) b) (h : f.Bounded P C B)
    (hv : P.Velocity (Z a) C) (hc : Room L H K d) (hb : b ≤ d) (hl : 512*l ≤ b)
    (hu : Link θ η J U) (hj : 0 < η) (hJ : 0 ≤ J)
    (ha : SqrtTail x 0 r l 1 A) (hw : w ∈ ground L H θ n) (hn : ‖w‖ = 1) :
    |‖A w‖^2 - ‖translate θ (cellOf L H a) A (f.advance θ P U w)‖^2| ≤
      stepCost P L H K C B d b r η J := by
  have hs := lift_test θ hu hj hJ ha.square
  have hh := hm.tail h hv hc hb (by linarith) hs ((hu.zero _ _).mp hw)
    ((unit_vec hu.unitary w).trans hn)
  rw [← translate_link θ hu,translate_mul,translate_adj,pull_val,pull_val,← mul_apply_eq_comp,
    show star U * U = 1 from hu.unitary.1,one_apply_eq_self,square_val,square_val,
    ← advance_apply] at hh
  exact hh.trans_eq (by unfold stepCost; ring)

end Schedule

end Motion
end FCI.Box
