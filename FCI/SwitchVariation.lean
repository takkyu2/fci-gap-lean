module

public import FCI.SwitchBudget

/-!
# An even correction with a spatially uniform leading term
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

variable (w : Window (δ/2)) (g : Gap V H c ε δ)

variable {C : ℝ}
variable {w}
namespace Currents
variable (h : Currents w V H A B ε M C)
include h g

theorem center_cost :
    ‖V.starProjection*adjointAction H (bracket (transport w H A) (square w H B))*V.starProjection‖ ≤
      4*ε*M^5 := by
  have hw := w.mass_nn
  have hm := h.nn
  have hg := g.nn
  refine (compressed_action g _).trans ?_
  refine (mul_le_mul_of_nonneg_left (bracket_norm ..) (by positivity : 0 ≤ 2*ε)).trans ?_
  calc
    _ ≤ 2*ε*(2*(M*M)*(M*M^2)) := by
      gcongr
      · exact (primitive_mass w g.self _).trans (by gcongr; exact h.first; exact h.mass)
      exact (square_cost w g.self _).trans (by gcongr; exact h.second; exact h.mass)
    _ = _ := by ring

theorem even_cost (he : 0 < η) (hs : η ≤ small w) (hz : Solves w H B Z η) :
    ‖V.starProjection*bracket (highPass w H A) (square w H Z)*V.starProjection‖ ≤
      2*C*w.mass^4 + 4*ε*M^6 := by
  have hw := w.mass_nn
  have hm := h.nn
  have hg := g.nn
  obtain ⟨z,hz'⟩ := h.left
  rw [highPass_bracket w g]
  refine (norm_sub_le ..).trans (add_le_add ((compress_norm (proj_norm V) _).trans
    (remainder_bound w g.self he hs h.growth hz)) ?_)
  refine (bracket_scalar_bound (projection_sq V) (proj_norm V) A _ z).trans ?_
  have hx : ‖Z‖ ≤ 2*(M*M^2) := (hz.norm w g.self he hs).trans (by
    gcongr; exact h.second; exact h.mass)
  calc
    _ ≤ 2*(ε*M)*(2*(M*M^2)*M^2) := by
      gcongr
      exact (square_cost w g.self Z).trans (by gcongr; exact h.mass)
    _ = _ := by ring

theorem compare_curvature (he : 0 < η) (hs : η ≤ small w)
    (hv : Variation H V.starProjection A X) (hu : Variation H V.starProjection B Y)
    (hz : Solves w H B Z η) :
    let P := V.starProjection
    ‖P*bracket (highPass w H A) Z*P - P*bracket X Y*P‖ ≤
      4*ε*M^5 + η^2*(2*C*w.mass^4 + 4*ε*M^6) := by
  dsimp only
  rw [curvature_diff w g hv hu hz]
  apply (norm_sub_le ..).trans
  rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact add_le_add (h.center_cost g) (mul_le_mul_of_nonneg_left (h.even_cost g he hs hz) (sq_nonneg _))

end Currents

end FCI.Switch
