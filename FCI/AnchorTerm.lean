module

public import FCI.Facing

/-!
# The reserved relative mode equals a Taylor coefficient of the two pairs
-/

@[expose] public section
noncomputable section
open Real Finset Filter
namespace FCI.Hol

theorem tay_vec_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a : E) (m n : ℕ) : tay (fun z : ℂ => z^m • a) n = if n=m then a else 0 := by
  have hh : Differentiable ℂ (fun z : ℂ => z^m) := by fun_prop
  have he := congrArg (fun z : ℂ => z • a) (tay_pow m n)
  simpa only [tay,iteratedDeriv_smul_const hh.contDiff.contDiffAt,smul_eq_mul,mul_smul,
    ite_smul,one_smul,zero_smul] using! he

end FCI.Hol

namespace FCI.Box
open Hol
variable {L H : ℕ} (t : Deformation) (v : Space L H)

theorem facing_poly_diff (d : ℕ) :
    Differentiable ℂ (fun b => tay (fFour t v 1 b) d) := by
  simp only [fFour,fourVec_tay]
  fun_prop

theorem facing_poly (d : ℕ) :
    (fun b => tay (fFour t v 1 b) d) =
      fun b => ∑ r ∈ range (d+1), b^r • relColumn t v d r := by
  have hd : Differentiable ℂ (fun b : ℂ => ∑ r ∈ range (d+1), b^r • relColumn t v d r) := by
    fun_prop
  refine (Complex.analyticOnNhd_univ_iff_differentiable.mpr
    (facing_poly_diff t v d)).eq_of_frequently_eq
      (Complex.analyticOnNhd_univ_iff_differentiable.mpr hd)
      ((punctured Complex.continuous_ofReal Complex.ofReal_injective 0).frequently
        (Frequently.of_forall fun b => ?_))
  simpa only [Complex.ofReal_one,one_pow,mul_one,Complex.ofReal_pow] using fFour_tay t v 1 b d

theorem anchor_vector (d : ℕ) :
    relColumn t v (d+1) 1 = tay (twinVec t v) d := by
  have hv : Differentiable ℂ (fun z => tay (fun b => fFour t v 1 b z) 1) := by
    simp only [fFour_b_first]
    exact differentiable_id.smul (twinVec_diff t v)
  have he := Hol.swap (fFour_joint t v) (fFour_b_diff t v) (fFour_diff t v 1) 1 (d+1)
    (facing_poly_diff t v (d+1)) hv
  rw [facing_poly,funext (fFour_b_first t v),tay_linear (twinVec_diff t v),
    tay_sum_fin (f := fun r b => b^r • relColumn t v (d+1) r)
      (fun i _ => by fun_prop)] at he
  simpa only [tay_vec_pow,sum_ite_eq,mem_range,ite_eq_left (by omega : 1 < d+1+1)] using he

theorem anchor_mass (d : ℕ) :
    fourMass t v (d+1) 0 = 2 * 4^d * d.factorial * pairWeight * ‖tay (twinVec t v) d‖^2 := by
  rw [fourMass,relGram_diag]
  simp only [mul_zero,zero_add,anchor_vector,Cert.u,Cert.splitFact,Nat.add_sub_cancel,
    Nat.factorial_one,Nat.cast_one]
  rw [pow_succ,div_div_eq_mul_div]
  ring

end FCI.Box
