module

public import FCI.MotionRows

/-!
# Differentiation of the annihilator on the full Fock space
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

namespace Motion

open Matrix Flow Cooling
variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : ι → ℂ} {G A B : Matrix ι ι ℂ}
   {U : BOp ι} {s : ℝ}

def dOp (D : Matrix ι ι ℂ) := boundedOp (dΓ D)
def annihilate (f : ι → ℂ) := boundedOp (mode f)

theorem bAdj (T : Op ι) : star (boundedOp T) = boundedOp (LinearMap.adjoint T) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.star_eq_adjoint]
  exact DFunLike.congr_fun (ContinuousLinearMap.adjoint_toLinearMap (boundedOp T)).symm v

theorem dOp_adj (A : Matrix ι ι ℂ) : star (dOp A) = dOp Aᴴ := by
  rw [dOp,bAdj,dΓ_adj]; rfl

theorem dOp_neg (A : Matrix ι ι ℂ) : dOp (-A) = -dOp A := by
  simp only [dOp,dΓ,Matrix.neg_apply,neg_smul,sum_neg_distrib]
  rfl

theorem dOp_add (A B : Matrix ι ι ℂ) : dOp (A+B) = dOp A+dOp B := by
  simp only [dOp,dΓ,Matrix.add_apply,add_smul,sum_add_distrib]
  rfl

theorem annihilate_eq (f : ι → ℂ) : annihilate f = ∑ i, f i • boundedOp (ann i) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [sum_apply]
  exact mode_apply _ _

theorem annihilate_slope {A : ℝ → Matrix ι ι ℂ} (h : Slope A B s) (f : ι → ℂ) :
    HasDerivAt (fun t => annihilate (f ᵥ* A t)) (annihilate (f ᵥ* B)) s := by
  simp only [annihilate_eq,vecMul,dotProduct]
  exact HasDerivAt.fun_sum fun i _ => (HasDerivAt.fun_sum (u := univ)
    (fun j _ => (h j i).const_mul (f j))).smul_const (boundedOp (ann i))

theorem mode_action (f : ι → ℂ) (G : Matrix ι ι ℂ) :
    annihilate f * dOp G - dOp G * annihilate f = annihilate (f ᵥ* G) := by
  apply ContinuousLinearMap.ext
  intro v
  change mode f (dΓ G v) - dΓ G (mode f v) = _
  rw [mode_lift,add_sub_cancel_left]
  rfl

theorem tangent_lift {A : ℝ → Matrix ι ι ℂ} (h : Slope A (G*A s) s)
    (hg : Gᴴ = -G) (f : ι → ℂ) :
    HasDerivAt (fun t => annihilate (f ᵥ* (A t)ᴴ))
      (-(annihilate (f ᵥ* (A s)ᴴ) * dOp G - dOp G * annihilate (f ᵥ* (A s)ᴴ))) s := by
  have hh := annihilate_slope h.adj f
  rw [conjTranspose_mul,hg,Matrix.mul_neg,vecMul_neg,← vecMul_vecMul,annihilate_eq] at hh
  simp only [Pi.neg_apply,neg_smul,sum_neg_distrib] at hh
  rw [mode_action,annihilate_eq (f ᵥ* _ ᵥ* _)]
  exact hh

end Motion
end FCI.Box
