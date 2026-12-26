module

public import FCI.PhysicalKernel

/-!
# Domination of a continuous family of forms in one fixed finite space

The constant comes from the orthogonal complement of a common kernel.
This proof by itself has no volume-uniform content.
-/

@[expose] public section
noncomputable section
open Metric
open scoped InnerProductSpace
namespace FCI
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]
variable {X : Type*} [TopologicalSpace X]

omit [FiniteDimensional ℂ E] in
theorem positive_off {W : Submodule ℂ E} {q : E → ℝ} (hq : 0 ≤ q)
    (hz : ∀ v, q v = 0 → v ∈ W) {v : E} (hv : v ∈ Wᗮ) (hne : v ≠ 0) : 0 < q v := by
  refine lt_of_le_of_ne (hq v) fun he => hne ?_
  have h : v ∈ W ⊓ Wᗮ := ⟨hz v he.symm,hv⟩
  rwa [W.inf_orthogonal_eq_bot, Submodule.mem_bot] at h

theorem compact_compare {W : Submodule ℂ E} {q : E → ℝ} {b : E → X → ℝ} {S : Set X}
    (hs : IsCompact S) (hc : Continuous q) (hq : 0 ≤ q)
    (hz : ∀ v, q v = 0 → v ∈ W)
    (hadd : ∀ u ∈ W, ∀ v, q (u+v) = q v)
    (hscale : ∀ (a : ℂ) v, q (a • v) = ‖a‖^2*q v)
    (hb : Continuous (Function.uncurry b))
    (hbadd : ∀ u ∈ W, ∀ v x, b (u+v) x = b v x)
    (hbscale : ∀ (a : ℂ) v x, b (a • v) x = ‖a‖^2*b v x) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ v x, x ∈ S → b v x ≤ C * q v := by
  let T := sphere (0:E) 1 ∩ (↑Wᗮ : Set E)
  have hcpt : IsCompact T := (isCompact_sphere _ _).inter_right W.isClosed_orthogonal
  have ht (v : E) (h : v ∈ T) : 0 < q v := by
    apply positive_off hq hz h.2
    rintro rfl
    simpa using h.1
  let F : E × X → ℝ := fun t => b t.1 t.2 / q t.1
  have hf : ContinuousOn F (T ×ˢ S) :=
    hb.continuousOn.div (hc.comp continuous_fst).continuousOn
      (fun t h => (ht t.1 h.1).ne')
  obtain ⟨C,hC⟩ := (hcpt.prod hs).bddAbove_image hf
  refine ⟨max 1 C, le_max_left _ _, fun u x hx => ?_⟩
  obtain ⟨w,hw,v,hv,rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := W) u
  rw [hadd _ hw, hbadd _ hw]
  by_cases hv0 : v = 0
  · subst v
    have h := hbscale 0 (0:E) x
    simp only [zero_smul, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul] at h
    rw [h]
    exact mul_nonneg (zero_le_one.trans (le_max_left _ _)) (hq _)
  let a := (‖v‖:ℂ)⁻¹
  have ha : 0 < ‖a‖^2 := by
    have : a ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv0))
    positivity
  have ht' : a • v ∈ T :=
    ⟨mem_sphere.mpr (by rw [dist_zero_right]; exact norm_smul_inv_norm hv0), Wᗮ.smul_mem a hv⟩
  have he : F (a • v,x) ≤ max 1 C :=
    (hC ⟨(a • v,x),⟨ht',hx⟩,rfl⟩).trans (le_max_right _ _)
  have hh := (div_le_iff₀ (ht _ ht')).mp he
  rw [hbscale, hscale, mul_left_comm (max 1 C)] at hh
  exact le_of_mul_le_mul_left hh ha

end FCI
