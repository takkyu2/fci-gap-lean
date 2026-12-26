module

public import FCI.LaplaceBlock

/-!
# The two signs of the Liouvillian and the even resolvent
-/

@[expose] public section
noncomputable section
open Real Finset Module MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Switch
open Cooling Level Flow Flow.Resolution Filtering


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {A B H K U : Obs E} {s t c a b M ε η δ : ℝ}
    {V W : Submodule ℂ E} {u v : E}

variable {α β ω γ ξ : ℝ} {X Y Z P Q : Obs E}

theorem negative (h : star H = H) : star (-H) = -H := by rw [star_neg,h]

omit [FiniteDimensional ℂ E] in
theorem shift_minus (H A : Obs E) (η : ℝ) :
    shift (-H) η A = (η:ℂ) • A - Complex.I • adjointAction H A := by
  rw [shift_apply,action,action,neg_mul,mul_neg,← neg_sub_neg,neg_neg,neg_neg]
  simp only [sub_eq_add_neg,smul_add,smul_neg]
  abel

def even (H A : Obs E) (η : ℝ) :=
  ((η:ℂ)^2) • A + adjointAction H (adjointAction H A)

omit [FiniteDimensional ℂ E] in
theorem shift_forward (H A : Obs E) (η : ℝ) :
    shift H η (shift (-H) η A) = even H A η := by
  rw [shift_minus,map_sub,map_smul,map_smul,shift_apply,shift_apply,smul_add,smul_add,
    smul_smul,smul_smul Complex.I Complex.I,Complex.I_mul_I,neg_one_smul,
    smul_comm Complex.I (η:ℂ),even,sq]
  abel

omit [FiniteDimensional ℂ E] in
theorem shift_backward (H A : Obs E) (η : ℝ) :
    shift (-H) η (shift H η A) = even H A η := by
  rw [shift_apply H,map_add,map_smul,map_smul,shift_minus,shift_minus,smul_sub,smul_sub,
    smul_smul,smul_smul Complex.I Complex.I,Complex.I_mul_I,neg_one_smul,
    smul_comm Complex.I (η:ℂ),even,sq]
  abel

theorem laplace_pair (h : star H = H) (he : 0 < η) (A : Obs E) :
    laplace H (even H A η) η + laplace (-H) (even H A η) η = (2*(η:ℂ)) • A := by
  conv_lhs =>
    lhs
    rw [← shift_forward,laplace_shift h he]
  rw [← shift_backward,laplace_shift (negative h) he,shift_apply (H := H),shift_minus,
    mul_smul,two_smul]
  abel

theorem pair_commutes (h : star H = H) (he : 0 < η) (hc : Commute P H)
    (hb : Commute P (B - even H X η)) :
    Commute P (laplace H B η + laplace (-H) B η - (2*(η:ℂ)) • X) := by
  have hi := (laplace_comm h he hc hb).add_right (laplace_comm (negative h) he hc.neg_right hb)
  rw [laplace_sub h he,laplace_sub (negative h) he,sub_add_sub_comm,laplace_pair h he] at hi
  exact hi

end FCI.Switch
