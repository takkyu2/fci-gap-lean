module

public import FCI.SeamWinding
public import FCI.FourMoment

/-!
# Interaction norms linear in the row size, including zero rows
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

open Screen Cooling

variable {r C : ℝ} {x : Cell L H} {f : Index L H → ℂ}

theorem exact_weight (hr : 0 < r) (hc : 0 ≤ C) (hf : Rooted (2*r) C x f) :
    (∑ i, ‖f i‖ * exp (r*sep x i.1)) ≤ rowSum r C := by
  let g := fun i => (exp (r*sep x i.1):ℂ) * f i
  have he (i) : ‖g i‖ = ‖f i‖ * exp (r*sep x i.1) := by
    rw [show g i = _ * f i from rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (exp_pos _),mul_comm]
  have hg : Rooted r C x g := by
    intro i
    rw [he]
    refine (mul_le_mul_of_nonneg_right (hf i) (exp_pos _).le).trans_eq ?_
    rw [mul_assoc,decay,decay,← exp_add]
    ring_nf
  simpa only [he] using! hg.sum hr hc

def exact_terms (hr : 0 < r) (hc : 0 ≤ C) (hf : Rooted (2*r) C x f) :
    RadialTerms x r 1 (rowSum r C) (boundedOp (mode f)) where
  I := Orb (Cell L H)
  finite := inferInstance
  op i := f i • boundedOp (ann i)
  ρ i := sep x i.1
  nn i := sep_nn _ _
  supported i := Supported.smul (show Supported (sites (inside x (sep x i.1))) 1 (boundedOp (ann i)) from
    Body.lower (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,le_rfl⟩,mem_univ _⟩)) _
  total := by
    apply ContinuousLinearMap.ext
    intro v
    rw [sum_apply]
    exact (mode_apply f v).symm
  cost := by
    refine le_trans ?_ (exact_weight hr hc hf)
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (ann_bound i)

variable {A B : EndC L H} {M N : ℝ} {d : ℤ}

def together (a : RadialTerms x r d M A) (b : RadialTerms x r d N B) :
    RadialTerms x r d (M+N) (A+B) where
  I := a.I ⊕ b.I
  finite := inferInstance
  op := Sum.elim a.op b.op
  ρ := Sum.elim a.ρ b.ρ
  nn := by rintro (i|i); exact a.nn i; exact b.nn i
  supported := by rintro (i|i); exact a.supported i; exact b.supported i
  total := by rw [Fintype.sum_sum_type]; exact congrArg₂ (· + ·) a.total b.total
  cost := by rw [Fintype.sum_sum_type]; exact add_le_add a.cost b.cost

end Motion
end FCI.Box
