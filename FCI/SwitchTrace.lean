module

public import FCI.LaplaceBlock
public import FCI.Cancellation

/-!
# Exact trace of the time integral in an instantaneous energy basis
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

open Berry Matrix

theorem pole_prod (x y η : ℝ) :
    pole η (x-y) * pole η (y-x) = (↑((x-y)^2+η^2 : ℝ):ℂ) := by
  simp only [pole,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_pow]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem rate_factor (he : 0 < η) (x y : ℝ) (a b c d : ℂ) :
    a*(b/pole η (x-y)) - d/pole η (y-x)*c - (d*(c/pole η (x-y)) - a/pole η (y-x)*b) =
      2*(η:ℂ)*((a*b-d*c)/(↑((x-y)^2+η^2:ℝ):ℂ)) := by
  rw [← pole_prod]
  have h := pole_ne he (x-y)
  have h' := pole_ne he (y-x)
  field_simp
  simp only [pole,Complex.ofReal_sub]
  ring

variable {n : ℕ} (b₀ : OrthonormalBasis (Fin n) ℂ E)

def coords : Obs E →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.comp (LinearMap.toMatrix b₀.toBasis b₀.toBasis).toLinearMap
    (LinearMap.toContinuousLinearMap.symm.toLinearMap)

theorem coords_apply (A : Obs E) (i j : Fin n) :
    coords b₀ A i j = ⟪b₀ i,A (b₀ j)⟫_ℂ := by
  change (LinearMap.toMatrix _ _ A.toLinearMap) i j = _
  rw [LinearMap.toMatrix_apply,b₀.coe_toBasis_repr_apply,b₀.coe_toBasis,b₀.repr_apply_apply]
  rfl

theorem coords_mul (A B : Obs E) :
    coords b₀ (A*B) = coords b₀ A * coords b₀ B :=
  LinearMap.toMatrix_comp b₀.toBasis b₀.toBasis b₀.toBasis A.toLinearMap B.toLinearMap

theorem coords_trace (A : Obs E) :
    (coords b₀ A).trace = LinearMap.trace ℂ E A.toLinearMap :=
  (LinearMap.trace_eq_matrix_trace ℂ b₀.toBasis A.toLinearMap).symm

theorem coords_laplace (h : star H = H) (he : 0 < η) {e : Fin n → ℝ}
    (hb : ∀ i, H (b₀ i) = (e i:ℂ) • b₀ i) (A : Obs E) (i j : Fin n) :
    coords b₀ (laplace H A η) i j = coords b₀ A i j / pole η (e i-e j) := by
  rw [coords_apply,coords_apply,laplace_entry h he (hb i) (hb j)]

end FCI.Switch
