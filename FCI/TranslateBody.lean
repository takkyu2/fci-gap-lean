module

public import FCI.GridLimit

/-!
# Transporting physical CAR support through a twisted permutation
-/

@[expose] public section
noncomputable section
open Finset
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Fock
open Cooling

variable {ι : Type} [Fintype ι] [DecidableEq ι] {σ : Equiv.Perm ι} {T : Op ι} {u : ι → ℂ}
    {S U : Finset ι} {d : ℤ} {A : Op ι} {X : BOp ι}

namespace Implements
variable (h : Implements T σ u)
include h

theorem inner_eq (v w : State ι) : ⟪T v,T w⟫_ℂ = ⟪v,w⟫_ℂ :=
  LinearIsometry.inner_map_map (⟨T,h.norm⟩ : State ι →ₗᵢ[ℂ] State ι) v w

theorem raise (i : ι) (v : State ι) : create i (T v) = conj (u i) • T (create (σ i) v) := by
  have hu : Function.Surjective T :=
    LinearMap.injective_iff_surjective.mp (⟨T,h.norm⟩ : State ι →ₗᵢ[ℂ] State ι).injective
  apply ext_inner_left ℂ
  intro y
  obtain ⟨w,rfl⟩ := hu y
  rw [← ann_inner,h.step,inner_smul_left,h.inner_eq,inner_smul_right,h.inner_eq,ann_inner]

theorem translate (hm : ∀ i ∈ S, σ i ∈ U) (ha : Body S d A) :
    ∃ B, Body U d B ∧ ∀ v, A (T v) = T (B v) := by
  induction ha with
  | zero => exact ⟨_,.zero _,by simp⟩
  | one => exact ⟨_,.one,fun _ => rfl⟩
  | @lower i hi =>
    exact ⟨_,.smul (u i) (.lower (hm _ hi)),fun v => by rw [h.step,LinearMap.smul_apply,map_smul]⟩
  | @raise i hi =>
    exact ⟨_,.smul (conj (u i)) (.raise (hm _ hi)),fun v => by rw [h.raise,LinearMap.smul_apply,map_smul]⟩
  | smul c _ ih =>
    obtain ⟨B,hb,he⟩ := ih
    exact ⟨_,.smul c hb,fun v => by rw [LinearMap.smul_apply,he,LinearMap.smul_apply,map_smul]⟩
  | add _ _ ih ig =>
    obtain ⟨B,hb,he⟩ := ih
    obtain ⟨D,hd,hf⟩ := ig
    exact ⟨_,hb.add hd,fun v => by rw [LinearMap.add_apply,he,hf,LinearMap.add_apply,map_add]⟩
  | comp _ _ ih ig =>
    obtain ⟨B,hb,he⟩ := ih
    obtain ⟨D,hd,hf⟩ := ig
    exact ⟨_,hb.comp hd,fun v => by rw [LinearMap.comp_apply,hf,he,LinearMap.comp_apply]⟩

theorem translate_test (hm : ∀ i ∈ S, σ i ∈ U) (ha : Supported S d X)
    (hn : ‖X‖ ≤ 1) (hs : star X = X) :
    ∃ Y, Supported U d Y ∧ ‖Y‖ ≤ 1 ∧ star Y = Y ∧ ∀ v, X (T v) = T (Y v) := by
  obtain ⟨B,hb,he⟩ := h.translate hm ha
  let Y := LinearMap.toContinuousLinearMap B
  have hy (v) : X (T v) = T (Y v) := he v
  refine ⟨Y,hb,?_,?_,hy⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [← h.norm (Y v),← hy,← h.norm v]
    exact (X.le_opNorm _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  · apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro w
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
      ← h.inner_eq,← hy,symmetric_of_star hs,hy,h.inner_eq]

end Implements
end FCI.Fock
