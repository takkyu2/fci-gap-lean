module

public import FCI.SeamDiagonal

/-!
# The physical charge gate and its generator on each axis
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

open Matrix Berry
variable {f g : Config L H → ℂ}

omit [NeZero L] [NeZero H]

def angle (x y : Cell L H) (t : Twist) :=
  t.1*(axisJump x.1 y.1 : ℝ) + t.2*(axisJump x.2 y.2 : ℝ)

def phaseSum (x : Cell L H) (s : Config L H) (t : Twist) :=
  ∑ i ∈ s, angle x i.1 t

def wire (x y : Cell L H) (t : Twist) := cis (angle x y t)

def gate (x : Cell L H) (d : Twist) : EndC L H :=
  diagOp fun s => -((phaseSum x s d : ℂ)*Complex.I)

theorem axis_bound (hd : Axis d) (x y : Cell L H) : |angle x y d| ≤ 1 := by
  rcases hd with rfl|rfl
  · simpa [angle,dx] using! jump_unit x.1 y.1
  · simpa [angle,dy] using! jump_unit x.2 y.2

theorem phase_bound (hd : Axis d) (x : Cell L H) (s : Config L H) :
    |phaseSum x s d| ≤ 2*Fintype.card (Cell L H) := by
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (s := s)
    (fun i _ => axis_bound hd x i.1)).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_one]
  have hs := Nat.cast_le (α := ℝ) |>.mpr (card_le_univ s)
  refine hs.trans_eq ?_
  simp only [Orb,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem seam_eq (x : Cell L H) (t : Twist) :
    seamUnit x t = diagOp fun s => cis (phaseSum x s t) := rfl

theorem seam_unit (x : Cell L H) (t : Twist) :
    seamUnit x t ∈ _root_.unitary (EndC L H) := by
  rw [seam_eq]
  exact diag_unit (fun _ => cis_norm _)

theorem seam_zero (x : Cell L H) : seamUnit x 0 = 1 := by
  rw [seam_eq]
  simpa only [phaseSum,angle,Prod.fst_zero,Prod.snd_zero,zero_mul,zero_add,sum_const_zero,
    cis_zero] using! (show diagOp (fun _ : Config L H => 1) = 1 from diag_one)

theorem gate_skew (x : Cell L H) (d : Twist) : star (gate x d) = -gate x d := by
  rw [gate,diag_star]
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro s
  simp [neg_apply,diag_apply,Complex.conj_I]

theorem gate_norm (hd : Axis d) (x : Cell L H) :
    ‖gate x d‖ ≤ 2*Fintype.card (Cell L H) := by
  refine diag_bound (by positivity) (fun s => ?_)
  rw [norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
  exact phase_bound hd x s

theorem gate_comm (x : Cell L H) (d t : Twist) : Commute (gate x d) (seamUnit x t) := by
  rw [gate,seam_eq]
  show _ * _ = _ * _
  rw [diag_mul,diag_mul]
  exact congrArg diagOp (funext fun _ => mul_comm ..)

end Flux
end FCI.Box
