module

public import FCI.Bose.Bridge.Binary

/-!
# Compressing observables to the binary subspace
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Bridge
open Fock Cooling Canonical Loss
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : ℕ}
    {S T : Finset ι} {d e : ℤ} {A B : Op ι} {i j : ι}
open Relax Cap
variable {X Y : Bounded ι}

abbrev put (ι : Type) [Fintype ι] [DecidableEq ι] : State ι →ₗ[ℂ] Room ι :=
  includeSpin design.buffer

abbrev get (ι : Type) [Fintype ι] [DecidableEq ι] : Room ι →ₗ[ℂ] State ι :=
  LinearMap.adjoint (put ι)

theorem get_inner (v : Room ι) (ψ : State ι) :
    ⟪ψ,get ι v⟫_ℂ = ⟪put ι ψ,v⟫_ℂ := LinearMap.adjoint_inner_right _ _ _

theorem put_norm (ψ : State ι) : ‖put ι ψ‖ = ‖ψ‖ := spin_norm _ _

theorem get_put (ψ : State ι) : get ι (put ι ψ) = ψ := by
  apply ext_inner_left ℂ
  intro φ
  rw [get_inner]
  exact spin_inner ..

theorem get_le (v : Room ι) : ‖get ι v‖ ≤ ‖v‖ := by
  by_cases h : get ι v = 0
  · rw [h,norm_zero]; exact norm_nonneg _
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr h)
  rw [←sq,← Hol.ip_self (get ι v),Hol.ip,get_inner]
  exact (Canonical.ip_bound (put ι (get ι v)) v).trans_eq (by rw [put_norm])

def read : Bounded ι →ₗ[ℂ] BOp ι where
  toFun X := LinearMap.toContinuousLinearMap ((get ι).comp (X.toLinearMap.comp (put ι)))
  map_add' X Y := by
    apply ContinuousLinearMap.ext
    intro v
    exact map_add (get ι) (X (put ι v)) (Y (put ι v))
  map_smul' c X := by
    apply ContinuousLinearMap.ext
    intro v
    exact map_smul (get ι) c (X (put ι v))

theorem read_apply (X : Bounded ι) (v : State ι) :
    read X v = get ι (X (put ι v)) := rfl

theorem read_le (X : Bounded ι) : ‖read X‖ ≤ ‖X‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  exact (get_le _).trans ((X.le_opNorm (put ι v)).trans_eq (by rw [put_norm]))

theorem read_inner (X : Bounded ι) (v w : State ι) :
    ⟪v,read X w⟫_ℂ = ⟪put ι v,X (put ι w)⟫_ℂ := get_inner ..

theorem read_one : read (1 : Bounded ι) = 1 := ContinuousLinearMap.ext get_put

theorem read_star (X : Bounded ι) : read (star X) = star (read X) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro w
  rw [read_inner,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm (read X w) v,read_inner,inner_conj_symm]

end FCI.Bose.Bridge
