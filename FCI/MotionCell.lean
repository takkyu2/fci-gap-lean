module

public import FCI.MotionFloor

/-!
# Exactly one lattice displacement in the physical momentum convention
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
variable (k : Twist) (u v z w : ℂ)

variable (a : Site)

theorem phase_period (p : Site) :
    Frame.phase (k+kick (Z a)).1 (k+kick (Z a)).2 p = Frame.phase k.1 k.2 p := by
  rw [phase_move,skew_lattice,Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem frame_period : frameRad (k+kick (Z a)) = frameRad k := by
  have hg : G (k+kick (Z a)).1 (k+kick (Z a)).2 = G k.1 k.2 := by
    apply Matrix.ext
    intro i j
    rw [← (overlap_sum _ _ i j).tsum_eq,← (overlap_sum k.1 k.2 i j).tsum_eq]
    simp only [Frame.overlap,phase_period]
  simp only [frameRad,← weighted_re,weighted,hg]

theorem read_period (i : Fin 2) (f : ℂ → ℂ) :
    read (k+kick (Z a)) i f = read k i f := by rw [read,read,frame_period]

theorem beam_cell (i : Fin 2) :
    slide (Z a) (beam k i) z = Frame.phase k.1 k.2 a * beam k i z := by
  rw [slide,beam,translate_theta,multiplier,shiftAmp,
    show -(conj (Z a))*z-((‖Z a‖^2:ℝ):ℂ)/2 =
      -(conj (Z a)*z+((‖Z a‖^2:ℝ):ℂ)/2) by ring,Complex.exp_neg,beam]
  field_simp

theorem relay_cell : relay k (Z a) = Frame.phase k.1 k.2 a • proj k := by
  apply Matrix.ext
  intro i j
  rw [relay,of_apply,read_period,funext (fun z => beam_cell k z a j),
    Matrix.smul_apply,smul_eq_mul,← read_beam,read,read,
    (((beam_section k j).entire 0).hasDerivAt.const_mul (Frame.phase k.1 k.2 a)).deriv]
  split <;> ring

variable [NeZero L] [NeZero H] (θ : Twist)

theorem travel_cell :
    travel L H θ (Z a) * lower L H θ =
      between θ θ (fun p => ((parity a:ℂ)*chi θ p (-a)) • proj (momentum θ p)) := by
  rw [travel,lower_eq,between_mul]
  simp only [lift_right,relay_cell]
  rw [between,between,moved_fourier,gauge_cell,Matrix.one_mul]
  simp only [momentum,chi_phase]

end Motion
end FCI.Box
