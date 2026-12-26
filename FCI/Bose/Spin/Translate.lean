module

public import FCI.Bose.Spin.Fit
public import FCI.CenterBox

/-!
# Transport of the local spin algebra through twisted monomial unitaries
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Fock Cooling

variable {ι : Type} [Fintype ι] [DecidableEq ι] {σ : Equiv.Perm ι} {T : Op ι} {u : ι → ℂ}
    {S U : Finset ι} {d : ℤ} {A : Op ι} {X : BOp ι}

variable (h : Net.Implements T σ u)
include h

theorem inner_eq (v w : State ι) : ⟪T v,T w⟫_ℂ = ⟪v,w⟫_ℂ :=
  LinearIsometry.inner_map_map (⟨T,h.norm⟩ : State ι →ₗᵢ[ℂ] State ι) v w

theorem lift_raise (i : ι) (v : State ι) : Bose.raise i (T v) = conj (u i) • T (Bose.raise (σ i) v) := by
  have hu : Function.Surjective T :=
    LinearMap.injective_iff_surjective.mp (⟨T,h.norm⟩ : State ι →ₗᵢ[ℂ] State ι).injective
  apply ext_inner_left ℂ
  intro y
  obtain ⟨w,rfl⟩ := hu y
  rw [← lower_inner,h.step,inner_smul_left,inner_eq h,inner_smul_right,inner_eq h,lower_inner]

theorem translate (hm : ∀ i ∈ S, σ i ∈ U) (ha : Body S d A) :
    ∃ B, Body U d B ∧ ∀ v, A (T v) = T (B v) := by
  induction ha with
  | zero => exact ⟨_,.zero _,by simp⟩
  | one => exact ⟨_,.one,fun _ => rfl⟩
  | @lower i hi =>
    exact ⟨_,.smul (u i) (.lower (hm _ hi)),fun v => by rw [h.step,LinearMap.smul_apply,map_smul]⟩
  | @raise i hi =>
    exact ⟨_,.smul (conj (u i)) (.raise (hm _ hi)),fun v => by rw [lift_raise h,LinearMap.smul_apply,map_smul]⟩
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
  obtain ⟨B,hb,he⟩ := translate h hm ha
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
      ← inner_eq h,← hy,symmetric_of_star hs,hy,inner_eq h]


end FCI.Bose.Spin
