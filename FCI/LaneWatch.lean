module

public import FCI.LaneSend
public import FCI.PatchCount

/-!
# A single positive observable controlling all the guard patterns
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

open Flow Cooling Screen MetricPath Routing

set_option exponentiation.threshold 4096

variable {ι : Type} {s : Finset ι} {b B : ℕ} {x y : ι → Point} {c : Cell L H}

variable {θ} {r l : ℝ} {m W n N : ℕ} {w : Space L H}
   {A U V : EndC L H} {p : List ℕ}

open Lanes

variable {X : ι → EndC L H} {f : ι → Fin W} {ε δ τ : ℝ}

def atGate (θ : Twist) (c : Cell L H) (x y : ι → Point) (X : ι → EndC L H)
    (i : ι) (j a : Fin W) := station θ c (x i) (gate (y i) j a) (X i)

def checkedGate (θ : Twist) (c : Cell L H) (x y : ι → Point) (X : ι → EndC L H)
    (i : ι) (j a : Fin W) :=
  star (atGate θ c x y X i j a)*atGate θ c x y X i j a

def watch (θ : Twist) (c : Cell L H) (s : Finset ι) (x y : ι → Point) (W : ℕ)
    (X : ι → EndC L H) := ∑ i ∈ s, ∑ j : Fin W, ∑ a : Fin W, checkedGate θ c x y X i j a

def chosen (θ : Twist) (c : Cell L H) (x y : ι → Point) (X : ι → EndC L H)
    (i : ι) (j : Fin W) := station θ c (x i) (target (y i) j) (X i)

theorem watch_value (θ : Twist) (c : Cell L H) (s : Finset ι) (x y : ι → Point)
    (W : ℕ) (X : ι → EndC L H) (w : Space L H) :
    Cooling.val (watch θ c s x y W X) w =
      ∑ i ∈ s, ∑ j : Fin W, ∑ a : Fin W, ‖atGate θ c x y X i j a w‖^2 := by
  change expectation w (watch θ c s x y W X) = _
  have hs (A : EndC L H) : expectation w (star A*A) = ‖A w‖^2 := square_val A w
  simp only [watch,checkedGate,map_sum,hs]

theorem watch_nn (θ : Twist) (c : Cell L H) (s : Finset ι) (x y : ι → Point)
    (W : ℕ) (X : ι → EndC L H) (w : Space L H) :
    0 ≤ Cooling.val (watch θ c s x y W X) w := by
  rw [watch_value]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem watch_conserves (θ : Twist) (y : ι → Point) (W : ℕ)
    (hx : ∀ i ∈ s, SqrtTail (place c (x i)) 0 r l 1 (X i)) :
    Conserves (watch θ c s x y W X).toLinearMap := by
  have he : Supported univ 0 (watch θ c s x y W X) := by
    refine .sum fun i hi => .sum fun j _ => .sum fun a _ => ?_
    exact (station_tail (u := gate (y i) j a) (hx i hi) θ).square.global
  exact he.conserves

theorem gate_kills (hk : Kills (ground L H θ N) A) (c : Cell L H) (p q : Point) :
    Kills (ground L H θ N) (station θ c p q A) := by
  let a := place c q-place c p
  intro w hw
  change translate θ a A w = 0
  have he := MetricPath.shift_zero (represents θ a) hw
  unfold translate
  rw [Flow.pull_apply,mul_apply_eq_comp,mul_apply_eq_comp,hk (shiftOp θ a w) he,map_zero]

end Motion
end FCI.Box
