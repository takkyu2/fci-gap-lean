module

public import FCI.Bose.Spin.Between
public import FCI.DriverCompare
public import FCI.Bose.UniformGap

/-!
# Measuring an iterated average on one or two ground spaces
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Cooling Screen
open Box.Mesh (Clear readout CrossTest)
variable {L H N n : ℕ} [NeZero L] [NeZero H] {t s : Twist} {x : Cell L H}
    {A B : EndC L H} {r C μ m R ε δ : ℝ}
    {i j : Orb (Cell L H)} {u v w : Space L H}

open Flow Flow.Resolution
variable {K : EndC L H} {V W : Submodule ℂ (Space L H)}

omit [NeZero L] [NeZero H]

theorem filtered_action (hd : 0 < δ) (hu : K u = 0) (A : EndC L H) (n : ℕ) :
    smoothen K δ A n u - A u = K (driver K δ A n u) := by
  have h := DFunLike.congr_fun (driver_comm hd K A n) u
  rw [action,sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,hu,map_zero,sub_zero,sub_apply] at h
  exact h.symm

theorem filtered_readout (hg : Gap V K 0 0 δ) (hk : ∀ u ∈ V, K u = 0)
    (ha : ‖A‖ ≤ 1) (n : ℕ) (u : V) :
    ‖(readout V A u).val-smoothen K δ A n u.val‖ ≤ (4^n:ℝ)⁻¹ * ‖u.val‖ := by
  have h := filtered_action hg.positive (hk _ u.property) A n
  have he : V.starProjection (smoothen K δ A n u.val) = V.starProjection (A u.val) := by
    rw [← sub_eq_zero,← map_sub,h]
    exact (DFunLike.congr_fun hg.comm.eq _).trans
      (hk _ (V.starProjection_apply_mem _))
  rw [norm_sub_rev]
  change ‖smoothen K δ A n u.val - V.starProjection (A u.val)‖ ≤ _
  rw [← he,← Submodule.starProjection_orthogonal_val]
  have hi : ‖leak V (smoothen K δ A n)‖ ≤ (4^n:ℝ)⁻¹ := by
    rw [← one_div,le_div_iff₀' (by positivity)]
    exact (hg.suppressed A n).trans ha
  have ht := ((leak V (smoothen K δ A n)).le_opNorm u.val).trans
    (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
  rwa [Resolution.leak,mul_apply_eq_comp,Submodule.starProjection_eq_self_iff.mpr u.property,
    mul_apply_eq_comp] at ht

theorem filtered_cross (hg : Gap V K 0 0 δ) (hk : ∀ u ∈ V, K u = 0)
    (ha : ‖A‖ ≤ 1) (n : ℕ) (he : 0 ≤ ε)
    (hb : ∀ (u : V) (v : W), ‖u.val‖ ≤ 1 → ‖v.val‖ ≤ 1 →
      ∀ z ∈ Set.Icc 0 (n*duration δ), ‖⟪v.val,K (orbit K A z u.val)⟫_ℂ‖ ≤ ε) :
    CrossTest V W A (ε*(n*duration δ)+(4^n:ℝ)⁻¹) := by
  intro u v hu hv
  let F := (innerSL ℂ v.val).comp (K.comp (ContinuousLinearMap.apply ℂ (Space L H) u.val))
  have hi := driver_image (F := F) (H := K) (A := A) hg.positive n he (hb u v hu hv)
  refine (norm_sub_le_norm_sub_add_norm_sub _ ⟪v.val,smoothen K δ A n u.val⟫_ℂ _).trans ?_
  rw [norm_sub_rev _ ⟪v.val,smoothen K δ A n u.val⟫_ℂ,← inner_sub_right,← inner_sub_right,
    filtered_action hg.positive (hk _ u.property)]
  refine add_le_add hi ((norm_inner_le_norm ..).trans ?_)
  rw [norm_sub_rev]
  exact (mul_le_of_le_one_left (norm_nonneg _) hv).trans ((filtered_readout hg hk ha n u).trans
    (mul_le_of_le_one_right (by positivity) hu))

end FCI.Bose.Spin
