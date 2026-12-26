module

public import FCI.RestrictedNorm

/-!
# The commutant and norm bounds for an invariant narrow band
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


structure Gap (V : Submodule ℂ E) (H : Obs E) (c η δ : ℝ) : Prop where
  positive : 0 < δ
  thin : η ≤ δ/128
  nn : 0 ≤ η
  self : star H = H
  stable : Stable V H
  band : Band V (centered H c) η δ

theorem stable_commute (h : Stable V H) (he : star H = H) : Commute V.starProjection H := by
  have hl : V.starProjection*H*V.starProjection = H*V.starProjection := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [mul_apply_eq_comp,Submodule.starProjection_eq_self_iff.mpr
      (h _ (V.starProjection_apply_mem v))]
  have hr := congrArg star hl
  rw [star_mul,star_mul,proj_star,he,star_mul,he,proj_star,← mul_assoc,hl] at hr
  exact hr.symm

namespace Gap
variable (h : Gap V H c η δ)
include h

theorem comm : Commute V.starProjection H := stable_commute h.stable h.self

theorem complement : Commute Vᗮ.starProjection H :=
  stable_commute (h.stable.ortho h.self) h.self

theorem internal : ‖centered H c * V.starProjection‖ ≤ η := by
  have he : centered H c * V.starProjection = block V H c := by
    have hi : V.starProjection * V.starProjection = V.starProjection := by
      apply ContinuousLinearMap.ext
      intro v
      exact Submodule.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem v)
    rw [centered,block,sub_mul,smul_mul_assoc,one_mul,h.comm.eq,mul_assoc,hi]
  rw [he]
  apply block_bound h.self h.nn
  intro v hv hn x hx
  rw [Submodule.starProjection_eq_self_iff.mpr (h.stable _ hv)] at hx
  have hr : Cooling.val H v = x := by
    rw [Cooling.val,hx,inner_smul_right,inner_self_eq_norm_sq_to_K,hn]
    simp
  have hl := h.band.lower v
  have hu := h.band.upper v hv
  rw [centered_val,hn,one_pow,mul_one,mul_one,hr] at hl hu
  exact abs_le.mpr ⟨hl,hu⟩

theorem external (hv : v ∈ Vᗮ) : δ*‖v‖ ≤ ‖centered H c v‖ := by
  by_cases hn : v = 0
  · simp [hn]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hn)
  have hi := h.band.outside v hv
  rw [show ‖v‖*(δ*‖v‖) = δ*‖v‖^2 by ring]
  exact hi.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm ..))

end Gap

end Resolution
end FCI.Flow
