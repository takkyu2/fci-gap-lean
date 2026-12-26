module

public import FCI.Laplace

/-!
# Resolvent equation for the exponentially damped orbit
-/

@[expose] public section
noncomputable section
open Real Finset Module MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Switch
open Cooling Level Flow Flow.Resolution Filtering


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {A B H K U : Obs E} {s t c a b M ε η δ : ℝ}
    {V W : Submodule ℂ E} {u v : E}

variable {α β ω γ ξ : ℝ} {X Y Z P Q : Obs E}

theorem spectral_ext (h : star H = H) (he : ∀ (u v : E) (α β : ℝ),
    H u = (α:ℂ) • u → H v = (β:ℂ) • v → ⟪u,A v⟫_ℂ = ⟪u,B v⟫_ℂ) : A = B := by
  have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (show IsSelfAdjoint H from h)
  let b := hs.eigenvectorBasis rfl
  apply ContinuousLinearMap.coe_injective
  apply b.toBasis.ext
  intro j
  apply b.repr.injective
  ext i
  rw [b.repr_apply_apply,b.repr_apply_apply,b.coe_toBasis]
  exact he _ _ _ _ (hs.apply_eigenvectorBasis rfl i) (hs.apply_eigenvectorBasis rfl j)

def shift (H : Obs E) (η : ℝ) : Obs E →L[ℂ] Obs E :=
  (η:ℂ) • 1 + Complex.I • adjointAction H

omit [FiniteDimensional ℂ E] in
theorem shift_apply (H : Obs E) (η : ℝ) (X : Obs E) :
    shift H η X = (η:ℂ) • X + Complex.I • adjointAction H X := by
  rw [shift,add_apply,smul_apply,smul_apply,one_apply_eq_self]

theorem shift_entry (h : star H = H) (hu : H u = (α:ℂ) • u)
    (hv : H v = (β:ℂ) • v) (A : Obs E) (η : ℝ) :
    ⟪u,shift H η A v⟫_ℂ = pole η (α-β) * ⟪u,A v⟫_ℂ := by
  have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (show IsSelfAdjoint H from h)
  have hu' : ⟪u,H (A v)⟫_ℂ = ⟪H u,A v⟫_ℂ := (hs u (A v)).symm
  rw [shift_apply,add_apply,smul_apply,smul_apply,action,sub_apply,mul_apply_eq_comp,
    mul_apply_eq_comp,hv,map_smul,inner_add_right,inner_smul_right,inner_smul_right,inner_sub_right,
    hu',hu,inner_smul_left,inner_smul_right,Complex.conj_ofReal,pole,Complex.ofReal_sub]
  ring

theorem shift_laplace (h : star H = H) (he : 0 < η) (A : Obs E) :
    shift H η (laplace H A η) = A := by
  apply spectral_ext h
  intro u v α β hu hv
  rw [shift_entry h hu hv,laplace_entry h he hu hv,mul_div_cancel₀ _ (pole_ne he _)]

theorem laplace_shift (h : star H = H) (he : 0 < η) (A : Obs E) :
    laplace H (shift H η A) η = A := by
  apply spectral_ext h
  intro u v α β hu hv
  rw [laplace_entry h he hu hv,shift_entry h hu hv,mul_div_cancel_left₀ _ (pole_ne he _)]

theorem shift_injective (h : star H = H) (he : 0 < η) : Function.Injective (shift H η) :=
  Function.LeftInverse.injective (g := fun A => laplace H A η) (laplace_shift h he)

theorem laplace_sub (h : star H = H) (he : 0 < η) (A B : Obs E) :
    laplace H (A-B) η = laplace H A η - laplace H B η := by
  apply shift_injective h he
  rw [map_sub,shift_laplace h he,shift_laplace h he,shift_laplace h he]

theorem laplace_smul (h : star H = H) (he : 0 < η) (z : ℂ) (A : Obs E) :
    laplace H (z • A) η = z • laplace H A η := by
  apply shift_injective h he
  rw [map_smul,shift_laplace h he,shift_laplace h he]

end FCI.Switch
