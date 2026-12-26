module

public import FCI.PulseTail

/-!
# From real quadratic-form bounds to an operator norm bound

Two real tests control arbitrary complex-linear observables. This allows
non-self-adjoint terms throughout the locality argument.
-/

@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace FCI.Cooling
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {A : Obs E} {b : ℝ}

theorem BoundedBy.real_cross (h : BoundedBy A b) (x y : E) :
    (⟪x,A y⟫_ℂ).re + (⟪y,A x⟫_ℂ).re ≤ b * (‖x‖^2 + ‖y‖^2) := by
  have hp := (abs_le.mp (h (x+y))).2
  have hm := (abs_le.mp (h (x-y))).1
  rw [val,map_add,inner_add_left,inner_add_right,inner_add_right,Complex.add_re,
    Complex.add_re,Complex.add_re,norm_add_sq (𝕜 := ℂ)] at hp
  rw [val,map_sub,inner_sub_left,inner_sub_right,inner_sub_right,Complex.sub_re,
    Complex.sub_re,Complex.sub_re,norm_sub_sq (𝕜 := ℂ)] at hm
  linarith only [hp,hm]

theorem BoundedBy.inner_le (h : BoundedBy A b) (hi : BoundedBy (Complex.I • A) b)
    (x y : E) : (⟪x,A y⟫_ℂ).re ≤ b * (‖x‖^2 + ‖y‖^2) := by
  have he := hi.real_cross (Complex.I • x) y
  rw [smul_apply,smul_apply,map_smul,smul_smul,Complex.I_mul_I,neg_one_smul,inner_neg_right,
    Complex.neg_re,inner_smul_left,inner_smul_right,Complex.conj_I,← mul_assoc,neg_mul,
    Complex.I_mul_I,neg_neg,one_mul,norm_smul,Complex.norm_I,one_mul] at he
  linarith only [he,h.real_cross x y]

theorem BoundedBy.norm_le (h : BoundedBy A b) (hi : BoundedBy (Complex.I • A) b) (hb : 0 ≤ b) :
    ‖A‖ ≤ 2*b := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  by_cases hw : A v = 0
  · rw [hw,norm_zero]
    positivity
  have hv : v ≠ 0 := fun hh => hw (by rw [hh,map_zero])
  have ha := norm_pos_iff.mpr hw
  have hp := norm_pos_iff.mpr hv
  let z := ‖v‖/‖A v‖
  let x := (z:ℂ) • A v
  have hx : ‖x‖ = ‖v‖ := by
    rw [show x = _ • A v from rfl,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (div_pos hp ha)]
    exact div_mul_cancel₀ _ ha.ne'
  have he := h.inner_le hi x v
  have hq : (⟪x,A v⟫_ℂ).re = ‖v‖ * ‖A v‖ := by
    rw [show x = _ • A v from rfl,inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul,
      show (⟪A v,A v⟫_ℂ).re = ‖A v‖^2 from
        (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm]
    unfold z
    field_simp
  rw [hx,hq] at he
  exact le_of_mul_le_mul_left (he.trans_eq (by ring)) hp

end FCI.Cooling
