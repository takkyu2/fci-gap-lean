module

public import FCI.PulseContract

/-!
# Mixed terms of a single Lindblad jump

Each mixed term kills the identity. Contractivity will be used only after
summing both indices over the same set.
-/

@[expose] public section
noncomputable section
namespace FCI.Cooling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def sandwich (A B : Obs E) : Channel E :=
  (ContinuousLinearMap.mul ℂ (Obs E) A).comp ((ContinuousLinearMap.mul ℂ (Obs E)).flip B)

theorem sandwich_apply (A B X : Obs E) : sandwich A B X = A*X*B := (mul_assoc ..).symm

variable [CompleteSpace E]

def dissipator (A B : Obs E) : Channel E :=
  sandwich (star A) B - ((1/2:ℝ):ℂ) • (sandwich (star A*B) 1 + sandwich 1 (star A*B))

theorem dissipator_apply (A B X : Obs E) :
    dissipator A B X = star A*X*B - ((1/2:ℝ):ℂ) • (star A*B*X + X*(star A*B)) := by
  simp only [dissipator,sub_apply,smul_apply,add_apply,sandwich_apply,mul_one,one_mul]

theorem dissipator_vanish {A B X : Obs E} (ha : Commute X (star A)) (hb : Commute X B) :
    dissipator A B X = 0 := by
  rw [dissipator_apply,← mul_assoc,mul_assoc (star A) X, hb.eq, ← mul_assoc,
    ha.eq,mul_assoc (star A) X,hb.eq,← mul_assoc,
    ← two_smul ℂ,smul_smul,show ((1/2:ℝ):ℂ)*2 = 1 by norm_num,one_smul,sub_self]

theorem dissipator_bound (A B : Obs E) : ‖dissipator A B‖ ≤ 2*‖A‖*‖B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro X
  rw [dissipator_apply]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have h (U V W : Obs E) : ‖U*V*W‖ ≤ ‖U‖*‖V‖*‖W‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  rw [← mul_assoc X]
  refine le_trans (add_le_add (h ..) (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add (h ..) (h ..))) (by norm_num))) ?_
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint.norm_map]
  exact le_of_eq (by ring)

end FCI.Cooling
