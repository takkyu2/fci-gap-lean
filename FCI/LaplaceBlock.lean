module

public import FCI.LaplaceEquation

/-!
# Restriction of the switched orbit to an invariant sector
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

omit [FiniteDimensional ℂ E] in
theorem shift_block (hc : Commute P H) (hd : Commute Q H) (A : Obs E) (η : ℝ) :
    shift H η (P*A*Q) = P*shift H η A*Q := by
  rw [shift_apply,shift_apply,action,action,mul_add,add_mul,mul_smul_comm,mul_smul_comm,
    smul_mul_assoc,smul_mul_assoc,mul_sub,sub_mul,← mul_assoc H,← mul_assoc H,hc.eq.symm]
  simp only [mul_assoc,hd.eq]

theorem laplace_block (h : star H = H) (he : 0 < η) (hc : Commute P H) (hd : Commute Q H)
    (A : Obs E) : laplace H (P*A*Q) η = P*laplace H A η*Q := by
  apply shift_injective h he
  rw [shift_laplace h he,shift_block hc hd,shift_laplace h he]

theorem laplace_comm (h : star H = H) (he : 0 < η) (hc : Commute P H) (hd : Commute P A) :
    Commute P (laplace H A η) := by
  have hl := laplace_block h he hc (Commute.one_left _) A
  have hr := laplace_block h he (Commute.one_left _) hc A
  rw [mul_one,mul_one,hd.eq] at hl
  rw [one_mul,one_mul] at hr
  exact hl.symm.trans hr

theorem laplace_center (h : star H = H) (he : 0 < η) (hc : Commute P H) (z : ℂ) :
    laplace H (z • P) η = (z/(η:ℂ)) • P := by
  apply shift_injective h he
  rw [shift_laplace h he,map_smul,shift_apply,action,hc.eq,sub_self,smul_zero,add_zero,
    smul_smul,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr he.ne')]

theorem laplace_neg (h : star H = H) (he : 0 < η) (A : Obs E) :
    laplace H (-A) η = -laplace H A η := by
  apply shift_injective h he
  rw [map_neg,shift_laplace h he,shift_laplace h he]

theorem laplace_diff (h : star H = H) (he : 0 < η) (A : Obs E) :
    laplace H (adjointAction H A) η =
      Complex.I • ((η:ℂ) • laplace H A η - A) := by
  apply shift_injective h he
  rw [shift_laplace h he,map_smul,map_sub,map_smul,shift_laplace h he,shift_apply,
    sub_add_cancel_left,smul_neg,smul_smul,Complex.I_mul_I,neg_one_smul,neg_neg]

end FCI.Switch
