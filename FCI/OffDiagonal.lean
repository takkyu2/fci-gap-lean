module

public import FCI.ResolvedBand

/-!
# A dimension-independent bound on the inverse commutator between the band and its complement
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


theorem projection_sq (V : Submodule ℂ E) : V.starProjection * V.starProjection = V.starProjection := by
  apply ContinuousLinearMap.ext
  intro v
  exact Submodule.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem v)

def leak (V : Submodule ℂ E) (A : Obs E) : Obs E := Vᗮ.starProjection*A*V.starProjection

theorem leak_right (V : Submodule ℂ E) (A : Obs E) :
    leak V A * V.starProjection = leak V A := by rw [leak,mul_assoc,projection_sq]

theorem leak_left (V : Submodule ℂ E) (A : Obs E) :
    Vᗮ.starProjection * leak V A = leak V A := by rw [leak,← mul_assoc,← mul_assoc,projection_sq]

theorem leak_norm (V : Submodule ℂ E) (A : Obs E) : ‖leak V A‖ ≤ ‖A‖ := by
  refine (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) (proj_norm V)).trans ?_)
  exact (norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) (proj_norm Vᗮ))

omit [FiniteDimensional ℂ E] in
theorem centered_action (H A : Obs E) (c : ℝ) :
    adjointAction (centered H c) A = adjointAction H A := by
  rw [action,action,centered,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  abel

namespace Gap
variable (h : Gap V H c η δ)
include h

theorem inverse (X : Obs E) (hl : Vᗮ.starProjection*X = X) (hr : X*V.starProjection = X) :
    (δ-η)*‖X‖ ≤ ‖adjointAction H X‖ := by
  let K := centered H c
  have hδ := h.positive
  have ho : δ*‖X‖ ≤ ‖K*X‖ := by
    rw [mul_comm,← le_div_iff₀ hδ]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ hδ,mul_comm]
    have hi : X v ∈ Vᗮ := Submodule.starProjection_eq_self_iff.mp
      (DFunLike.congr_fun hl v)
    exact (h.external hi).trans ((K*X).le_opNorm v)
  have he : V.starProjection * K = K * V.starProjection := by
    unfold K centered
    rw [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,one_mul,mul_one,h.comm.eq]
  have hi : ‖X*K‖ ≤ ‖X‖*η := by
    have ha : X*K = X*(K*V.starProjection) := by rw [← he,← mul_assoc,hr]
    exact (congrArg norm ha).trans_le ((norm_mul_le ..).trans
      (mul_le_mul_of_nonneg_left h.internal (norm_nonneg _)))
  have hx := norm_sub_norm_le (K*X) (X*K)
  rw [← centered_action H X c,action]
  change _ ≤ ‖K*X-X*K‖
  linarith only [hx,hi,ho]

end Gap

end Resolution
end FCI.Flow
