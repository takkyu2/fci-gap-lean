module

public import FCI.MotionRate

/-!
# The seam gauge at the displaced physical twist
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

def angle (L H : ℕ) (θ : Twist) (u : ℂ) : Twist :=
  θ + ((L:ℝ)*(kick u).1,(H:ℝ)*(kick u).2)

omit [NeZero L] [NeZero H] in
theorem angle_zero : angle L H θ 0 = θ := by ext <;> simp [angle,kick_zero]

omit [NeZero L] [NeZero H] in
theorem angle_add : angle L H (angle L H θ u) v = angle L H θ (u+v) := by
  ext <;> simp [angle,kick_add,mul_add,add_assoc]

theorem moved_momentum (p : Cell L H) :
    momentum (angle L H θ u) p = momentum θ p + kick u := by
  have he {m : ℕ} [NeZero m] (t a : ℝ) (i : Fin m) :
      freq (t+m*a) i = freq t i+a := by
    have hm : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
    unfold freq
    field_simp
    ring
  exact Prod.ext (he _ _ _) (he _ _ _)

theorem chi_step (p : Cell L H) (a : Site) :
    chi (angle L H θ u) p (-a) = Complex.exp (skew (Z a) u)*chi θ p (-a) := by
  rw [← char_at,← char_at,moved_momentum,character,character,map_add,Complex.exp_add,
    phase_kick,mul_comm]

def position (v : ℂ) (x : Index L H) := skew (Z (loc x.1)) v
def gauge (L H : ℕ) (u : ℂ) : Hopping (Cell L H) :=
  Matrix.diagonal fun x => Complex.exp (position u x)

theorem moved_fourier :
    U L H (angle L H θ u) = gauge L H u * U L H θ := by
  ext i j
  rw [gauge,diagonal_mul,U,U,of_apply,of_apply,chi_step,position]
  split <;> ring

omit [NeZero L] [NeZero H] in
theorem gauge_zero : gauge L H 0 = 1 := by
  simp [gauge,position,skew]

omit [NeZero L] [NeZero H] in
theorem gauge_cell (a : Site) : gauge L H (Z a) = 1 := by
  simp [gauge,position,skew_lattice,Complex.exp_int_mul_two_pi_mul_I]

end Motion
end FCI.Box
