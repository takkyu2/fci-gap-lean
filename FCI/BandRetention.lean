module

public import FCI.OrbitStep

/-!
# Retention of nonscalar information under the same averaging step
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


theorem block_left (V : Submodule ℂ E) (A : Obs E) (a : ℝ) :
    V.starProjection * block V A a = block V A a := by
  rw [block,mul_sub,mul_smul_comm,projection_sq,← mul_assoc,← mul_assoc,projection_sq]

theorem block_right (V : Submodule ℂ E) (A : Obs E) (a : ℝ) :
    block V A a * V.starProjection = block V A a := by
  rw [block,sub_mul,smul_mul_assoc,projection_sq,mul_assoc,projection_sq]

namespace Gap
variable (h : Gap V H c η δ)
include h

theorem drift (A : Obs E) (a : ℝ) :
    ‖adjointAction H (V.starProjection*A*V.starProjection)‖ ≤ 2*η*‖block V A a‖ := by
  let X := block V A a
  let K := centered H c
  have he : V.starProjection*K = K*V.starProjection := by
    unfold K centered
    rw [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,one_mul,mul_one,h.comm.eq]
  have hg : adjointAction H X = adjointAction H (V.starProjection*A*V.starProjection) := by
    rw [show X = _ - _ from rfl,map_sub,map_smul,(commutes_iff ..).mp h.comm.symm,smul_zero,sub_zero]
  rw [← hg,← centered_action H X c,action]
  have hx : K*X = (K*V.starProjection)*X := by
    rw [mul_assoc,show V.starProjection*X = X from block_left ..]
  have hy : X*K = X*(K*V.starProjection) := by
    rw [← he,← mul_assoc,show X*V.starProjection = X from block_right ..]
  change ‖K*X-X*K‖ ≤ 2*η*‖X‖
  rw [hx,hy]
  have hu : ‖K*V.starProjection‖ ≤ η := h.internal
  exact (norm_sub_le ..).trans ((add_le_add ((norm_mul_le ..).trans
    (mul_le_mul_of_nonneg_right hu (norm_nonneg _))) ((norm_mul_le ..).trans
    (mul_le_mul_of_nonneg_left hu (norm_nonneg _)))).trans_eq (by ring))

theorem retain (A : Obs E) (a : ℝ) :
    ‖block V A a‖ ≤ 2*‖block V (timeMean H A (duration δ)) a‖ := by
  have ht := duration_pos h.positive
  have hb := (mean_variation h.self (V.starProjection*A*V.starProjection) ht).trans
    (mul_le_mul_of_nonneg_right (h.drift A a) ht.le)
  have hi : 2*η*duration δ ≤ 1/2 := by
    rw [duration,← mul_div_assoc,div_le_iff₀ h.positive]
    linarith [h.thin,h.positive]
  have he : ‖block V (timeMean H A (duration δ)) a - block V A a‖ ≤
      1/2*‖block V A a‖ := by
    rw [block,block,sub_sub_sub_cancel_right,mean_corners h.self h.comm h.comm]
    rw [mul_right_comm (2*η)] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
  linarith only [he,(norm_sub_norm_le (block V A a)
    (block V (timeMean H A (duration δ)) a)).trans (norm_sub_rev _ _).le]

end Gap

end Resolution
end FCI.Flow
