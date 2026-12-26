module

public import FCI.Bose.Half
public import FCI.Bose.Odd
public import FCI.Bloch

/-!
# The two physical evaluation functionals have a singular Bloch Gram matrix
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock

open _root_.FCI.Frame
variable {L H : ℕ} {x y : ℝ} {z w u : ℂ} {i j : Site} {α β : Fin 2}

open Matrix

theorem gram_apply (α β : Fin 2) (x y : ℝ) :
    gram x y α β = weightAt α * periodize β x y (subsite α) := rfl

theorem dependent (x y : ℝ) (u z : ℂ) :
    periodize 0 x y u * periodize 1 x y z = periodize 1 x y u * periodize 0 x y z := by
  let b := (u+z)/2
  have he := half_zero (odd_diff x y b) (odd_growth x y b) (odd_zero x y b)
  have hi := congrFun he ((u-z)/2)
  rw [oddPart, show b+(u-z)/2 = u by unfold b; ring,
    show b-(u-z)/2 = z by unfold b; ring, Pi.zero_apply] at hi
  exact sub_eq_zero.mp hi

theorem gram_det (x y : ℝ) : (gram x y).det = 0 := by
  rw [Matrix.det_fin_two]
  simp only [gram_apply]
  linear_combination weightAt 0 * weightAt 1 * dependent x y (subsite 0) (subsite 1)

def overlap (u v s : ℂ) :=
  Complex.exp ((expo u 0 + expo s u + expo v (u-s))/2)

def entry (α β : Fin 2) (x y : ℝ) (i : Site) :=
  Frame.phase x y i * overlap (subsite α) (subsite β) (pos i) / 2

theorem entry_eq (α β : Fin 2) (x y : ℝ) (i : Site) :
    entry α β x y i = weightAt α * atom β x y i (subsite α) := by
  unfold entry weightAt atom blochTerm gaussian overlap
  rw [add_div, add_div, Complex.exp_add, Complex.exp_add]
  ring

theorem gram_sum (α β : Fin 2) (x y : ℝ) :
    HasSum (entry α β x y) (gram x y α β) := by
  rw [gram_apply,periodize]
  simp_rw [funext (entry_eq α β x y)]
  exact (atom_sum β x y _).hasSum.mul_left _

end FCI.Bose
