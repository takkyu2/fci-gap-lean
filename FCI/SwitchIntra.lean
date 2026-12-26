module

public import FCI.SwitchCurvature

/-!
# The contribution of all internal transitions at positive rate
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

variable {z : ℂ}
include g

theorem internal_pair (he : 0 < η) (A B : Obs E) :
    let P := V.starProjection
    P*bracket A (laplace H B η)*P - P*bracket (highPass w H A) (laplace H (highPass w H B) η)*P =
      bracket (P*A*P) (P*laplace H B η*P) := by
  dsimp only
  rw [show highPass w H B = B - filtered w H B from rfl,laplace_sub g.self he,bracket_right,
    mul_sub,sub_mul,highPass_zero w g A (laplace_comm g.self he g.comm (commute_filter w g B)),
    sub_zero,highPass_bracket w g]
  abel

theorem internal_norm (he : 0 < η) (ha : ‖A‖ ≤ M) (hb : ‖B‖ ≤ M)
    (hz : ‖V.starProjection*A*V.starProjection-z • V.starProjection‖ ≤ ε*M) :
    ‖V.starProjection*bracket A (laplace H B η)*V.starProjection -
       V.starProjection*bracket (highPass w H A) (laplace H (highPass w H B) η)*V.starProjection‖ ≤
      2*ε*M^2/η := by
  rw [internal_pair w g he]
  have hm := (norm_nonneg A).trans ha
  have hx := g.nn
  exact (bracket_scalar_bound (projection_sq V) (proj_norm V) A (laplace H B η) z).trans
    ((mul_le_mul (mul_le_mul_of_nonneg_left hz (by norm_num))
      ((laplace_bound g.self he B).trans (div_le_div_of_nonneg_right hb he.le)) (norm_nonneg _)
      (by positivity)).trans_eq (by ring))

theorem internal_error (he : 0 < η) (ha : ‖A‖ ≤ M) (hb : ‖B‖ ≤ M)
    (h₁ : ∃ z : ℂ, ‖V.starProjection*A*V.starProjection-z • V.starProjection‖ ≤ ε*M)
    (h₂ : ∃ z : ℂ, ‖V.starProjection*B*V.starProjection-z • V.starProjection‖ ≤ ε*M) :
    ‖V.starProjection*raw H A B η*V.starProjection -
      V.starProjection*raw H (highPass w H A) (highPass w H B) η*V.starProjection‖ ≤
      4*ε*M^2/η := by
  obtain ⟨z,hz⟩ := h₁
  obtain ⟨u,hu⟩ := h₂
  simp only [raw,mul_sub,sub_mul]
  rw [sub_sub_sub_comm]
  exact (norm_sub_le ..).trans ((add_le_add (internal_norm w g he ha hb hz)
    (internal_norm w g he hb ha hu)).trans_eq (by ring))

end FCI.Switch
