module

public import FCI.PatchTest

/-!
# One step for a test with a nonzero tail, uniformly on every normalized sector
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

variable {θ P f} {n : ℕ} {w : Space L H} {a : Site} {r : ℝ}

theorem Matches.tail (hm : f.Matches (x+cellOf L H a) (Z a) b) (h : f.Bounded P C B)
    (hv : P.Velocity (Z a) C) (hc : Room L H K d) (hb : b ≤ d) (hl : 32*l ≤ b)
    (ha : SqrtTail x 0 r l M A) (hw : IsoZero θ n w) (hn : ‖w‖ = 1) :
    |Cooling.val A w - Cooling.val (translate θ (cellOf L H a) A) (star (f.move θ P) w)| ≤
      2*M*(error P L H K C B d b + attenuation (r/32) b) := by
  have hb' : 0 ≤ b := by linarith [ha.one]
  obtain ⟨Y,hy,hy',he⟩ := ha.bounded (show l ≤ b/16 by linarith [ha.one])
  have hp := hm.test h hv hc (by nlinarith) (by linarith [ha.one]) (by linarith)
    (by linarith) hy hw hn
  have h₁ := value_distance hn A Y
  let y := cellOf L H a
  have h₂ := value_distance ((unit_vec (unit_star (unit (f := f) (P := P) (θ := θ))) w).trans hn)
    (translate θ y A) (translate θ y Y)
  rw [← map_sub] at h₂
  have h₃ : ‖A-Y‖ ≤ M*attenuation (r/32) b :=
    he.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_left hl ha.pos.le])) ha.nn)
  have h₄ := h₂.trans ((pull_norm (shift_isometry θ y) _).trans h₃)
  have h₅ := hp.trans (mul_le_mul_of_nonneg_right hy' (error_nn P hc.ratio hv.nn (h.nn x)))
  unfold y at h₄
  rw [abs_le] at h₄ h₅ ⊢
  have h₆ := abs_le.mp (h₁.trans h₃)
  constructor <;> linarith only [h₄,h₅,h₆]

end Schedule

end Motion
end FCI.Box
