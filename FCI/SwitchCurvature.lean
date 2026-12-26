module

public import FCI.SwitchEven

/-!
# Exact second inverse comparison with the compressed many-body curvature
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

omit [FiniteDimensional ℂ E] in
theorem derivative_bracket (H A B : Obs E) :
    bracket (-adjointAction H A) B =
      bracket A (adjointAction H B) - adjointAction H (bracket A B) := by
  rw [derivation,show bracket (-adjointAction H A) B = -bracket (adjointAction H A) B by
    rw [bracket,bracket,neg_mul,mul_neg,neg_sub,neg_sub_neg]]
  abel

include g

theorem curvature_identity (hv : Variation H V.starProjection A X)
    (hu : Variation H V.starProjection B Y) :
    V.starProjection*bracket (highPass w H A) (square w H B)*V.starProjection =
      V.starProjection*bracket X Y*V.starProjection -
      V.starProjection*adjointAction H (bracket (transport w H A) (square w H B))*V.starProjection := by
  have hd : adjointAction H (square w H B) = filtered w H (transport w H B) - transport w H B := by
    rw [square,action,← transport_comm w (half_pos g.positive) g.self (transport w H B)]
    abel
  rw [transport_exact w g hv,transport_exact w g hu,bracket_compressed (projection_sq V),
    highPass_eq w g,derivative_bracket,hd,bracket_right,mul_sub,sub_mul,mul_sub,sub_mul,
    compress_right (projection_sq V) (commute_filter w g _),keep_filter w g]

theorem curvature_diff (hv : Variation H V.starProjection A X)
    (hu : Variation H V.starProjection B Y) (hz : Solves w H B Z η) :
    V.starProjection*bracket (highPass w H A) Z*V.starProjection -
      V.starProjection*bracket X Y*V.starProjection =
      -(V.starProjection*adjointAction H (bracket (transport w H A) (square w H B))*V.starProjection) -
      η^2 • (V.starProjection * bracket (highPass w H A) (square w H Z)*V.starProjection) := by
  conv_lhs =>
    lhs
    rw [hz.expand w g.self]
  rw [bracket_right,← Complex.coe_smul,bracket_scale',mul_sub,sub_mul,
    mul_smul_comm,smul_mul_assoc,curvature_identity w g hv hu,Complex.coe_smul]
  abel

end FCI.Switch
