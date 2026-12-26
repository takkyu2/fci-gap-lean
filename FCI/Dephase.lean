module

public import FCI.Conjugation
public import FCI.Canonical

/-!
# Removing the two off-diagonal blocks of an observable
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Flow
open Cooling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {A B H K U : Obs E} {s t : ℝ}

variable (V : Submodule ℂ E)

def diagonal : Channel E :=
  sandwich V.starProjection V.starProjection + sandwich Vᗮ.starProjection Vᗮ.starProjection

def off : Channel E := 1 - diagonal V

def Stable (A : Obs E) : Prop := ∀ v ∈ V, A v ∈ V

theorem diagonal_apply (A : Obs E) :
    diagonal V A = V.starProjection * A * V.starProjection +
      Vᗮ.starProjection * A * Vᗮ.starProjection := by
  rw [diagonal,add_apply,sandwich_apply,sandwich_apply]

theorem off_apply (A : Obs E) : off V A = A - diagonal V A := by
  rw [off,sub_apply,one_apply_eq_self]

theorem proj_star : star V.starProjection = V.starProjection := by
  apply ContinuousLinearMap.ext
  intro w
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    V.inner_starProjection_left_eq_right]

theorem proj_norm : ‖V.starProjection‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]; exact V.norm_starProjection_apply_le v

theorem projection_sandwich (A : Obs E) : ‖V.starProjection * A * V.starProjection‖ ≤ ‖A‖ := by
  refine (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) (proj_norm V)).trans ?_)
  exact (norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) (proj_norm V))

theorem off_norm (A : Obs E) : ‖off V A‖ ≤ 3*‖A‖ := by
  rw [off_apply,diagonal_apply]
  refine (norm_sub_le ..).trans ((add_le_add le_rfl ((norm_add_le ..).trans
    (add_le_add (projection_sandwich V A) (projection_sandwich Vᗮ A)))).trans_eq ?_)
  ring

theorem diagonal_self (ha : star A = A) : star (diagonal V A) = diagonal V A := by
  simp only [diagonal_apply,star_add,star_mul,proj_star,ha,mul_assoc]

theorem diagonal_ortho : diagonal Vᗮ = diagonal V := by
  simp only [diagonal,Submodule.orthogonal_orthogonal,add_comm]

theorem diagonal_on (A : Obs E) {v : E} (hv : v ∈ V) :
    diagonal V A v = V.starProjection (A v) := by
  simp only [diagonal_apply,add_apply,mul_apply_eq_comp,Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_eq_self_iff.mpr hv,sub_self,map_zero,add_zero]

theorem diagonal_stable (A : Obs E) : Stable V (diagonal V A) := fun v hv => by
  rw [diagonal_on V A hv]
  exact V.starProjection_apply_mem _

theorem diagonal_val (A : Obs E) {v : E} (hv : v ∈ V) :
    Cooling.val (diagonal V A) v = Cooling.val A v := by
  rw [Cooling.val,Cooling.val,diagonal_on V A hv,← V.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr hv]

omit [FiniteDimensional ℂ E] in
theorem to_symm [CompleteSpace E] (ha : star A = A) : A.toLinearMap.IsSymmetric := by
  intro v w
  change ⟪A v,w⟫_ℂ = ⟪v,A w⟫_ℂ
  conv_lhs => rw [← ha,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]

variable {V}

theorem Stable.ortho (h : Stable V A) (ha : star A = A) : Stable Vᗮ A := by
  intro v hv
  rw [Submodule.mem_orthogonal]
  intro x hx
  exact ((to_symm ha) x v).symm.trans ((V.mem_orthogonal _).mp hv _ (h _ hx))

theorem Stable.off_zero (h : Stable V A) (ha : star A = A) : off V A = 0 := by
  rw [off_apply,sub_eq_zero]
  apply ContinuousLinearMap.ext
  intro v
  have he (W : Submodule ℂ E) (hw : Stable W A) :
      diagonal W A (W.starProjection v) = A (W.starProjection v) := by
    rw [diagonal_on W A (W.starProjection_apply_mem _),
      Submodule.starProjection_eq_self_iff.mpr (hw _ (W.starProjection_apply_mem _))]
  rw [← Submodule.starProjection_add_starProjection_orthogonal (K := V) v]
  rw [map_add,map_add,he V h,← diagonal_ortho V,he Vᗮ (h.ortho ha)]

theorem stable_of_off (he : off V A = 0) : Stable V A := by
  rw [off_apply,sub_eq_zero] at he
  rw [he]
  exact diagonal_stable V A

end FCI.Flow
