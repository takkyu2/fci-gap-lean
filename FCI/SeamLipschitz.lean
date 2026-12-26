module

public import FCI.MotionEndpoint
public import FCI.Seam
public import FCI.ShortPhase

/-!
# Lipschitz control of winding phases along the seam gauge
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
variable (θ : Twist) (u v z : ℂ)

def extent (L H : ℕ) := 1+(L:ℝ)+H

theorem extent_one : 1 ≤ extent L H := by unfold extent; linarith [Nat.cast_nonneg (α := ℝ) L,Nat.cast_nonneg (α := ℝ) H]

theorem extent_pos : 0 < extent L H := lt_of_lt_of_le zero_lt_one extent_one

def strain (v : ℂ) (r : ℝ) := 16*(1+2/r)*‖v‖

theorem strain_nn {r : ℝ} (hr : 0 ≤ r) : 0 ≤ strain v r := by unfold strain; positivity

theorem lump_move [NeZero L] [NeZero H] (a : Site) :
    lump L H (angle L H θ u) a = Complex.exp (skew (Z (-a)) u) * lump L H θ a := by
  have he (k : Cell L H) : chi (angle L H θ u) k a =
      Complex.exp (skew (Z (-a)) u) * chi θ k a := by
    simpa only [neg_neg] using chi_step θ u k (-a)
  simp only [lump,he,← mul_sum]
  ring

theorem norm_drift (x y : Cell L H) (a : Site) :
    ‖Z (-(-loc x+loc y+-a))‖ ≤ 4*extent L H + 2*(Harmonic.radius a:ℝ) := by
  rw [Z_neg,norm_neg,Z_add,Z_neg,Z_add,Z_neg]
  refine (norm_add_le ..).trans ((add_le_add_left (norm_add_le ..) _).trans ?_)
  rw [norm_neg,norm_neg]
  unfold extent
  linarith only [anchor_bound x,anchor_bound y,norm_radius a]

theorem drift_weight {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    4*(4*extent L H + 2*t) ≤ 16*extent L H*(1+2/r)*exp (r/2*t) := by
  have h : 1 ≤ extent L H := extent_one
  have e := one_le_exp_iff.mpr (by positivity : 0 ≤ r/2*t)
  have ht' : t ≤ 2/r * exp (r/2*t) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    linarith only [add_one_le_exp (r/2*t)]
  nlinarith only [mul_le_mul_of_nonneg_left e (extent_pos.le : 0 ≤ extent L H),
    ht, ht',mul_le_mul_of_nonneg_right h (show 0 ≤ 2/r*exp (r/2*t) by positivity)]

end Motion
end FCI.Box
