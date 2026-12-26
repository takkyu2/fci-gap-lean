module

public import FCI.Bose.Relax.LocalPieces
public import FCI.RadialTerms

/-!
# Exponentially weighted expansions for capped bosons
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Relax
open Box Screen Cooling
variable {L H : ℕ} [NeZero L] [NeZero H] {x : Cell L H} {r R m : ℝ}

structure RadialTerms (x : Cell L H) (r : ℝ) (d : ℤ) (M : ℝ) (A : Action L H) where
  I : Type
  finite : Fintype I
  op : I → Action L H
  ρ : I → ℝ
  nn : ∀ i, 0 ≤ ρ i
  supported : ∀ i, Supported (sites (inside x (ρ i))) d (op i)
  total : ∑ i, op i = A
  cost : (∑ i, ‖op i‖*exp (r*ρ i)) ≤ M

attribute [instance] RadialTerms.finite

namespace RadialTerms

variable {d e : ℤ} {M N : ℝ} {A B : Action L H}

def single (x : Cell L H) (r : ℝ) (hr : 0 ≤ R) (ha : Supported (sites (inside x R)) d A)
    (hm : ‖A‖ ≤ M) : RadialTerms x r d (M*exp (r*R)) A where
  I := Unit
  finite := inferInstance
  op _ := A
  ρ _ := R
  nn _ := hr
  supported _ := ha
  total := by simp
  cost := by simpa using mul_le_mul_of_nonneg_right hm (exp_pos (r*R)).le

def mono (a : RadialTerms x r d M A) (h : M ≤ N) : RadialTerms x r d N A :=
  ⟨a.I,a.finite,a.op,a.ρ,a.nn,a.supported,a.total,a.cost.trans h⟩

theorem nonneg (a : RadialTerms x r d M A) : 0 ≤ M :=
  (sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (exp_pos _).le)).trans a.cost

def product (a : RadialTerms x r d M A) (b : RadialTerms x r e N B) :
    RadialTerms x r (d+e) (M*N) (A*B) where
  I := a.I × b.I
  finite := inferInstance
  op i := a.op i.1 * b.op i.2
  ρ i := a.ρ i.1 + b.ρ i.2
  nn i := add_nonneg (a.nn _) (b.nn _)
  supported i :=
    ((a.supported _).mono (sites_mono (inside_mono (le_add_of_nonneg_right (b.nn _)) x))).mul
      ((b.supported _).mono (sites_mono (inside_mono (le_add_of_nonneg_left (a.nn _)) x)))
  total := by
    simp only [Fintype.sum_prod_type,← mul_sum,← sum_mul,a.total,b.total]
  cost := by
    have hn := sum_nonneg (s := univ) (f := fun i => ‖b.op i‖*exp (r*b.ρ i))
      (fun _ _ => mul_nonneg (norm_nonneg _) (exp_pos _).le)
    refine le_trans ?_ (mul_le_mul a.cost b.cost hn a.nonneg)
    rw [Fintype.sum_prod_type,sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [mul_add,exp_add]
    refine (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (by positivity)).trans_eq ?_
    ring

end RadialTerms

end FCI.Bose.Relax
