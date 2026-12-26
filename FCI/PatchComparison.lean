module

public import FCI.MotionRemote
public import FCI.ActionComparison

/-!
# Operator norm comparison on a protected patch before changing coordinates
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

def error (L H : ℕ) (K C B d b : ℝ) :=
  P.amplification C * (6*C*(1+P.gain)*edgeLoss L H P.ν d +
    farCost P K C B * attenuation (P.ν/8) b)

omit [NeZero L] [NeZero H] in
theorem error_nn (hK : 1 ≤ K) (hC : 0 ≤ C) (hB : 0 ≤ B) :
    0 ≤ error P L H K C B d b := by
  have hA := zero_le_one.trans (P.growth hC)
  have hg := P.gain_nn
  exact mul_nonneg hA (add_nonneg (mul_nonneg (by positivity) edgeLoss_nn)
    (mul_nonneg (far_nn P hK hC hB) (attenuation_pos ..).le))

theorem push_charge (ha : Commute (number L H) A) (s : ℝ) :
    Commute (number L H) (Radius.push (current L H θ v) A s) := by
  have hc : Commute (number L H) (convoy L H θ v s) :=
    (commute_charge _).mpr ((act θ v s).conserves (travel_isometry θ _))
  exact (hc.mul_right ha).mul_right (Commute.star_right (by
    change Commute (star (number L H)) (convoy L H θ v s)
    rw [number,self_charge]
    exact hc))

variable {P f v}

theorem Matches.compare (hm : f.Matches c v b) (h : f.Bounded P C B)
    (hv : P.Velocity v C) (hc : Central c K d) (hb : b^2 ≤ 32*d^2) (hl : 1 ≤ l)
    (h₁ : 16*l ≤ b) (h₂ : 4*l ≤ d) (ha : Supported (sites (inside c (l^2))) 0 A) :
    ‖Radius.push (current L H θ v) A 1 - Flow.pull (star (f.move θ P)) A‖ ≤
      ‖A‖*error P L H K C B d b := by
  obtain ⟨_,hg⟩ := current_driven (L := L) (H := H) θ v
  apply Radius.push_comparison hg skew_drive
  intro s hs
  have hd := hv.during θ hl ha hs
  have hi := hv.interior θ hd hc.clear h₂ hs
  have hj := hm.remote_sum θ h hv hc hb (by linarith) hd
  have hh := push_charge θ v ((commute_charge _).mpr ha.conserves) s
  rw [total_drive θ v f P c,← sub_sub,← sub_sub,map_sub,map_sub,
    (commutes_iff ..).mp (offset_commutes _ hh).symm,sub_zero]
  exact (norm_sub_le ..).trans ((add_le_add hi hj).trans_eq (by unfold error; ring))

end Schedule

end Motion
end FCI.Box
