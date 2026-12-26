module

public import FCI.Bose.Number

/-!
# Local operator bounds without an exclusion bound on a general mode
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem lower_contract (i : ι) (ψ : State ι) : ‖lower i ψ‖ ≤ ‖ψ‖ := by
  have h : ‖lower i ψ‖^2 = ‖ann i ψ‖^2 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
      lower_inner,raise_lower,ann_inner]
    rfl
  exact (le_of_sq_le_sq h.le (norm_nonneg _)).trans (ann_contract i ψ)

theorem row_bound (v : ι → ℂ) (ψ : State ι) :
    ‖row v ψ‖ ≤ (∑ i, ‖v i‖) * ‖ψ‖ := by
  rw [row_apply,Finset.sum_mul]
  apply (norm_sum_le ..).trans
  refine sum_le_sum fun i _ => ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (lower_contract _ _) (norm_nonneg _)

theorem row_commutator (v w : ι → ℂ) (ψ : State ι) :
    row v (LinearMap.adjoint (row w) ψ) =
      LinearMap.adjoint (row w) (row v ψ) +
        ∑ i, (v i * conj (w i)) • (ψ - (2:ℂ) • occ i ψ) := by
  have one (i j : ι) : lower i (raise j ψ) =
      raise j (lower i ψ) + if j = i then ψ - (2:ℂ) • occ i ψ else 0 := by
    by_cases he : j = i
    · subst j
      rw [ite_eq_left rfl,raise_lower,lower_raise,two_smul]
      abel
    simp [he,lower_raise_ne (Ne.symm he)]
  simp only [row,map_sum,map_smulₛₗ,lower_adj,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_sum, RingHom.id_apply]
  rw [sum_comm]
  simp only [one,smul_add,sum_add_distrib,smul_ite,smul_zero,sum_ite_eq',
    mem_univ,ite_true]
  simp only [smul_smul,mul_comm]

end FCI.Bose
