module

public import FCI.MotionTails

/-!
# Common localization constants and a finite palette of displacements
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

open Radius (Series Distributed)
open MetricPath Filtering Flow

structure Params where
  p : Kit
  b : Window cutoff
  M : ℝ
  nn : 0 ≤ M
  bulk : ∀ {L H : ℕ} [NeZero L] [NeZero H] θ,
    Distributed (fast L H p.positive) M (iso L H θ)

theorem parameters : Nonempty Params := by
  obtain ⟨p⟩ := kit_exists
  obtain ⟨b⟩ := window_exists MetricPath.positive
  obtain ⟨M,hm,h⟩ := p.bulk
  exact ⟨p,b,M,hm,h⟩

namespace Params
variable (P : Params) {x : Cell L H} {A : EndC L H} {C : ℝ}

def V := volumeSum (P.p.rate/2)
def ν := Radius.exponent P.b.κ P.p.rate P.V P.M
def gain := Radius.gain P.b.mass P.V
theorem V_nn : 0 ≤ P.V := volumeSum_pos _
theorem pos : 0 < P.ν := Radius.exponent_pos P.b P.p.positive _ P.nn
theorem small : P.ν ≤ P.p.rate/4 := min_le_left ..
theorem weak : P.ν ≤ P.p.rate := P.small.trans (by linarith [P.p.positive])
theorem weak' : P.ν ≤ P.p.r := P.weak.trans (by unfold Kit.rate; linarith [P.p.pos])
theorem gain_nn : 0 ≤ P.gain := Radius.gain_nn P.b P.V_nn

theorem tails (ha : Series (fast L H P.p.positive) x C A) :
    SqrtTail x 0 P.ν 1 (C*P.gain) (filtered P.b (iso L H θ) A) ∧
    SqrtTail x 0 P.ν 1 (C*P.gain) (Flow.transport P.b (iso L H θ) A) :=
  Radius.filter_local P.b P.p.positive P.nn (P.bulk θ) (self θ) ha

structure Velocity (P : Params) (v : ℂ) (C : ℝ) : Prop where
  norm : ‖v‖ ≤ C
  source : ∀ {L H : ℕ} [NeZero L] [NeZero H] (θ : Twist) (s : ℝ)
    {x : Cell L H} {m : ℝ}, Mesh.Clear x m →
    Series (fast L H P.p.positive) x (toll L H s P.p.r m * C)
      (cellEnergy (angle L H θ (s*v)) x - cellEnergy θ x)
  row : ∀ {L H : ℕ} [NeZero L] [NeZero H] (θ : Twist) (x : Cell L H),
    Series (fast L H P.p.positive) x C (strand (hop L H θ v) x)
  diff : ∀ {L H : ℕ} [NeZero L] [NeZero H] (θ : Twist) (s : ℝ)
    {x : Cell L H} {m : ℝ}, Mesh.Clear x m →
    Series (fast L H P.p.positive) x (toll L H s P.p.r m * C)
      (strand (hop L H (angle L H θ (s*v)) v) x - strand (hop L H θ v) x)

theorem velocity_bound : ∃ C, P.Velocity v C := by
  obtain ⟨a,_,ha⟩ := P.p.boundary v
  obtain ⟨b,_,hb⟩ := P.p.velocities v
  let u := P.p.rowFee b
  let c := max ‖v‖ (max a (max u (strain v P.p.r*u)))
  refine ⟨c,le_max_left ..,fun θ s x m hx => (ha θ s hx).mono ?_,
    fun θ x => (P.p.velocity_row θ v hb x).mono ?_,
    fun θ s x m hx => (P.p.changed_velocity θ v s hb hx).mono ?_⟩
  · exact mul_le_mul_of_nonneg_left ((le_max_left ..).trans (le_max_right ..)) (toll_nn s)
  · exact ((le_max_left u _).trans (le_max_right ..)).trans (le_max_right ..)
  · exact mul_le_mul_of_nonneg_left (((le_max_right u _).trans (le_max_right ..)).trans
      (le_max_right ..)) (toll_nn s)

variable {P v}

theorem Velocity.nn (hv : P.Velocity v C) : 0 ≤ C := (norm_nonneg _).trans hv.norm

theorem Velocity.mono (hv : P.Velocity v C) {D : ℝ} (h : C ≤ D) : P.Velocity v D :=
  ⟨hv.norm.trans h,fun θ s _ _ hx =>
    (hv.source θ s hx).mono (mul_le_mul_of_nonneg_left h (toll_nn s)),
    fun θ x => (hv.row θ x).mono h,fun θ s _ _ hx =>
    (hv.diff θ s hx).mono (mul_le_mul_of_nonneg_left h (toll_nn s))⟩

theorem velocities (P : Params) (D : Finset Site) :
    ∃ C ≥ (0:ℝ), ∀ a ∈ D, P.Velocity (Z a) C := by
  choose C h using fun a => P.velocity_bound (Z a)
  exact ⟨∑ a ∈ D, C a,sum_nonneg fun a _ => (h a).nn,fun a ha =>
    (h a).mono (single_le_sum (fun b _ => (h b).nn) ha)⟩

end Params

end Motion
end FCI.Box
