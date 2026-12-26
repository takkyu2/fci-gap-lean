module

public import FCI.PulseDecay

/-!
# The carré du champ identity, with the full complex adjoint
-/

@[expose] public section
noncomputable section
open Finset ContinuousLinearMap
open scoped InnerProductSpace
namespace FCI.Cooling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem square_inner (A : Obs E) (v w : E) :
    ⟪v,(star A*A) w⟫_ℂ = ⟪A v,A w⟫_ℂ := by
  rw [mul_apply_eq_comp,star_eq_adjoint,adjoint_inner_right]

theorem square_val (A : Obs E) (v : E) : val (star A*A) v = ‖A v‖^2 := by
  rw [val,square_inner,InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  rfl

theorem square_symm (A : Obs E) (v w : E) :
    ⟪(star A*A) v,w⟫_ℂ = ⟪v,(star A*A) w⟫_ℂ := by
  rw [square_inner,mul_apply_eq_comp,star_eq_adjoint,adjoint_inner_left]

theorem pair_value (A B : Obs E) (v : E) :
    val (star B*A+star A*B) v = 2*(⟪A v,B v⟫_ℂ).re := by
  rw [val_add,val,val,mul_apply_eq_comp,mul_apply_eq_comp,star_eq_adjoint,star_eq_adjoint,
    adjoint_inner_right,adjoint_inner_right,← inner_conj_symm (A v) (B v),Complex.conj_re,two_mul]

namespace Pulse
variable (p : Pulse E)

theorem square_algebra (A : Obs E) (v : E) :
    val (p.gen (star A*A)-(star (p.gen A)*A+star A*p.gen A)) v =
      val (p.gain (star A*A)) v - 2*(⟪A v,p.gain A v⟫_ℂ).re + val p.rate (A v) := by
  rw [val_sub,pair_value,p.gen_val _ (square_symm _),← p.rate_symm,square_inner,
    ← inner_conj_symm (A (p.rate v)) (A v),Complex.conj_re,p.gen_apply]
  simp only [sub_apply,smul_apply,add_apply,mul_apply_eq_comp,inner_sub_right,inner_smul_right,
    inner_add_right,Complex.sub_re,Complex.re_ofReal_mul,Complex.add_re,val]
  ring

theorem square_identity (A : Obs E) (v : E) :
    val (p.gen (star A*A)-(star (p.gen A)*A+star A*p.gen A)) v =
      ∑ i, p.a i * ‖p.op i (A v) - A (p.op i v)‖^2 := by
  rw [p.square_algebra,p.gain_val,p.gain_inner,p.rate_val,Complex.re_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [square_val,Complex.re_ofReal_mul,norm_sub_sq (𝕜 := ℂ)]
  change _ = _ * (_ - 2 * (⟪_,_⟫_ℂ).re + _)
  ring

end Pulse
end FCI.Cooling
