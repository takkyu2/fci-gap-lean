module

public import FCI.PatchEndpoint
public import FCI.PatchCoordinates

/-!
# Moving a fixed local charge-preserving test from any starting cell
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

structure Room (L H : ℕ) (K d : ℝ) : Prop where
  one : 1 ≤ d
  horizontal : 320*d^2 ≤ L
  vertical : 320*d^2 ≤ H
  ratio : 1 ≤ K
  extent : Motion.extent L H ≤ K*(32*d^2)

theorem Room.center (h : Room L H K d) (x : Cell L H) :
    ∃ u : Cell L H, Central (x+u) K d := by
  obtain ⟨a,ha⟩ := Mesh.center_box (R := 32*d^2) (by nlinarith [h.one])
    (by linarith [h.horizontal]) (by linarith [h.vertical]) x
  exact ⟨_,ha,h.ratio,h.extent⟩

omit [NeZero L] [NeZero H] in
theorem value_distance {w : Space L H} (hw : ‖w‖ = 1) (A B : EndC L H) :
    |Cooling.val A w - Cooling.val B w| ≤ ‖A-B‖ := by
  rw [← val_sub]
  exact (val_bound _ w).trans_eq (by rw [hw,one_pow,mul_one])

theorem read_shift (a : Cell L H) (w : Space L H) (A : EndC L H) :
    Cooling.val (translate θ a A) (star ((f.shift a).move θ P) (star (shiftOp θ a) w)) =
      Cooling.val A (star (f.move θ P) w) := by
  rw [← shift_move,← translate_adj,translate,pull_val,
    Flow.pull_apply,mul_apply_eq_comp,unit_inverse (shift_isometry θ a),mul_apply_eq_comp,
    unit_inverse (shift_isometry θ a)]

variable {P f θ} {a : Site} {n : ℕ} {w : Space L H}

theorem Matches.at_center (hm : f.Matches c (Z a) b) (h : f.Bounded P C B)
    (hv : P.Velocity (Z a) C) (hc : Central c K d) (hb : b^2 ≤ 32*d^2)
    (hl : 1 ≤ l) (h₁ : 16*l ≤ b) (h₂ : 4*l ≤ d)
    (ha : Supported (sites (inside c (l^2))) 0 (translate θ (cellOf L H a) A))
    (hw : IsoZero θ n w) (hn : ‖w‖ = 1) :
    |Cooling.val A w - Cooling.val (translate θ (cellOf L H a) A) (star (f.move θ P) w)| ≤
      ‖A‖*error P L H K C B d b := by
  have he := hm.compare θ h hv hc hb hl h₁ h₂ ha
  have hh := (value_distance hn _ _).trans he
  rw [reference_value a hw,pull_val] at hh
  have ht : ‖translate θ (cellOf L H a) A‖ ≤ ‖A‖ := pull_norm (shift_isometry ..) A
  exact hh.trans (mul_le_mul_of_nonneg_right ht (error_nn P hc.ratio hv.nn (h.nn c)))

theorem Matches.test (hm : f.Matches (x+cellOf L H a) (Z a) b) (h : f.Bounded P C B)
    (hv : P.Velocity (Z a) C) (hc : Room L H K d) (hb : b^2 ≤ 32*d^2)
    (hl : 1 ≤ l) (h₁ : 16*l ≤ b) (h₂ : 4*l ≤ d)
    (ha : Supported (sites (inside x (l^2))) 0 A) (hw : IsoZero θ n w) (hn : ‖w‖ = 1) :
    |Cooling.val A w - Cooling.val (translate θ (cellOf L H a) A) (star (f.move θ P) w)| ≤
      ‖A‖*error P L H K C B d b := by
  obtain ⟨u,hu⟩ := hc.center (x+cellOf L H a)
  have hh : Supported (sites (inside ((x+cellOf L H a)+u) (l^2))) 0
      (translate θ (cellOf L H a) (translate θ u A)) := by
    rw [translate_comm θ u (cellOf L H a) ha]
    exact shift_local (represents θ u) (shift_local (represents θ (cellOf L H a)) ha)
  have he := (hm.shift u).at_center (h.shift u) hv hu hb hl h₁ h₂ hh (shift_inverse u hw)
    ((unit_vec (unit_star (shift_isometry θ u)) w).trans hn)
  rw [shift_value,translate_comm θ u (cellOf L H a) ha,read_shift] at he
  have ht : ‖translate θ u A‖ ≤ ‖A‖ := pull_norm (shift_isometry θ u) A
  exact he.trans (mul_le_mul_of_nonneg_right ht (error_nn P hc.ratio hv.nn (h.nn x)))

end Schedule

end Motion
end FCI.Box
