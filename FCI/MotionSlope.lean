module

public import FCI.MotionRaw

/-!
# Differentiating finite-dimensional unitaries entry by entry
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

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A B : ℝ → Matrix ι ι ℂ} {X Y : Matrix ι ι ℂ} {s : ℝ}

def Slope (A : ℝ → Matrix ι ι ℂ) (X : Matrix ι ι ℂ) (s : ℝ) :=
  ∀ i j, HasDerivAt (fun t => A t i j) (X i j) s

omit [Fintype ι] [DecidableEq ι] in
theorem Slope.unique (h : Slope A X s) (g : Slope A Y s) : X = Y :=
  Matrix.ext fun i j => (h i j).unique (g i j)

omit [Fintype ι] [DecidableEq ι] in
theorem Slope.adj (h : Slope A X s) : Slope (fun t => (A t)ᴴ) Xᴴ s :=
  fun i j => (h j i).star

omit [Fintype ι] [DecidableEq ι] in
theorem Slope.add (h : Slope A X s) (g : Slope B Y s) :
    Slope (fun t => A t+B t) (X+Y) s :=
  fun i j => (h i j).add (g i j)

omit [DecidableEq ι] in
theorem Slope.mul (h : Slope A X s) (g : Slope B Y s) :
    Slope (fun t => A t*B t) (X*B s + A s*Y) s := by
  intro i j
  simp only [Matrix.add_apply,Matrix.mul_apply,← sum_add_distrib]
  exact HasDerivAt.fun_sum fun l _ => (h i l).mul (g l j)

omit [DecidableEq ι] in
theorem Slope.right (h : Slope A X s) (Y : Matrix ι ι ℂ) :
    Slope (fun t => A t*Y) (X*Y) s := by
  intro i j
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun l _ => (h i l).mul_const _

theorem Slope.skew (h : Slope A X s) (e : A s = 1) (hu : ∀ t, (A t)ᴴ*A t=1) :
    Xᴴ = -X := by
  have hh := h.adj.mul h
  simp only [hu,e,conjTranspose_one,Matrix.one_mul,Matrix.mul_one] at hh
  exact eq_neg_of_add_eq_zero_left (hh.unique (fun _ _ => hasDerivAt_const _ _))

end

theorem Slope.partner_map {A : ℝ → Two} {X : Two} {s : ℝ} (h : Slope A X s) :
    Slope (fun t => partner (A t)) (partner X) s := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [partner,adjugate_fin_two,
    Fin.zero_eta,Fin.mk_one] <;>
    first | exact h.adj _ _ | exact (h.adj _ _).neg

end Motion
end FCI.Box
