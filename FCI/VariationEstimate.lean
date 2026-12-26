module

public import FCI.Variation

/-!
# Uniform operator-norm error in the first variation of a spectral projection
-/

@[expose] public section
noncomputable section
open Real Finset Module MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Flow
open Cooling Level
namespace Resolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {A B H K U : Obs E} {s t c a b M ε η δ : ℝ}
    {V W : Submodule ℂ E} {u v : E}

variable {P X Y D : Obs E}

theorem complementary (V : Submodule ℂ E) :
    Vᗮ.starProjection = 1-V.starProjection := by
  apply ContinuousLinearMap.ext
  intro v
  exact Submodule.starProjection_orthogonal_val v

theorem orthogonal_zero (V : Submodule ℂ E) : Vᗮ.starProjection * V.starProjection = 0 := by
  rw [complementary,sub_mul,projection_sq,one_mul,sub_self]

theorem tangent_corner (h : X*V.starProjection + V.starProjection*X = X) :
    X*V.starProjection = leak V X := by
  have he := congrArg (· * V.starProjection) h
  rw [add_mul,mul_assoc,projection_sq,add_eq_left] at he
  rw [leak,complementary,sub_mul,one_mul,sub_mul,he,sub_zero]

theorem leak_bracket (V : Submodule ℂ E) (A : Obs E) :
    leak V (bracket A V.starProjection) = leak V A := by
  rw [leak,bracket,mul_sub,← mul_assoc,← mul_assoc,orthogonal_zero,zero_mul,
    sub_zero,mul_assoc,projection_sq,leak]

theorem Gap.action_corner (h : Gap V H c η δ) (X : Obs E) :
    adjointAction H (leak V X) = leak V (adjointAction H X) := by
  simp only [action,leak,mul_sub,sub_mul,mul_assoc,h.comm.eq]
  rw [← mul_assoc H Vᗮ.starProjection,← h.complement.eq,mul_assoc]

namespace Gap
variable (h : Gap V H c η δ)
include h

theorem variation (hv : Variation H V.starProjection A X) :
    δ*‖X‖ ≤ 4*‖leak V A‖ := by
  have hi := h.inverse _ (leak_left V X) (leak_right ..)
  rw [h.action_corner,hv.equation,show leak V (-bracket A V.starProjection) =
      -leak V (bracket A V.starProjection) by rw [leak,leak,mul_neg,neg_mul],
    leak_bracket,norm_neg] at hi
  have hl : X = leak V X + star (leak V X) := by
    rw [← tangent_corner hv.tangent,star_mul,hv.symm,proj_star,hv.tangent]
  have hx : ‖X‖ ≤ ‖leak V X‖ + ‖leak V X‖ := by
    calc
      _ = ‖leak V X + star (leak V X)‖ := congrArg norm hl
      _ ≤ _ := (norm_add_le ..).trans_eq (by rw [norm_adj])
  linarith only [mul_le_mul_of_nonneg_left hx h.positive.le,hi,
    mul_le_mul_of_nonneg_right h.thin (norm_nonneg (leak V X)),
    mul_nonneg h.positive.le (norm_nonneg (leak V X))]

theorem driver_error (hv : Variation H V.starProjection A X) (n : ℕ) :
    ‖X - bracket (driver H δ A n) V.starProjection‖ ≤ 4/δ * (‖A‖/4^n) := by
  have hw := hv.subtract (projection_sq V) (proj_star V) h.self h.comm
    (driver_skew h.self hv.self δ n)
  rw [driver_comm h.positive,add_sub_cancel] at hw
  have he := h.variation hw
  have hz : ‖leak V (smoothen H δ A n)‖ ≤ ‖A‖/4^n :=
    (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact h.suppressed A n)
  apply le_of_mul_le_mul_left _ h.positive
  rw [← mul_assoc, mul_div_cancel₀ _ h.positive.ne']
  exact he.trans (mul_le_mul_of_nonneg_left hz (by norm_num))

end Gap

end Resolution
end FCI.Flow
