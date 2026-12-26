module

public import FCI.SwitchFilter

/-!
# Subtracting the band-diagonal part of a commutator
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
theorem compress_left (hp : P*P = P) (hc : Commute P A) (B : Obs E) :
    P*bracket A B*P = bracket (P*A*P) (P*B*P) := by
  have h₁ : P*A*P = A*P := by rw [hc.eq,mul_assoc,hp]
  have h₂ : P*A*P = P*A := h₁.trans hc.eq.symm
  rw [bracket,mul_sub,sub_mul,bracket]
  congr 1
  · rw [h₂,← mul_assoc _ (P*B),← mul_assoc _ P B,h₂,mul_assoc P A B]
  rw [h₁,← mul_assoc P B A,mul_assoc (P*B) A P,mul_assoc (P*B) P (A*P),← mul_assoc P A P,h₁]

omit [FiniteDimensional ℂ E] in
theorem compress_right (hp : P*P = P) (hc : Commute P B) (A : Obs E) :
    P*bracket A B*P = bracket (P*A*P) (P*B*P) := by
  rw [bracket_flip A B,mul_neg,neg_mul,compress_left hp hc,bracket_flip (P*A*P)]

omit [FiniteDimensional ℂ E] in
theorem bracket_scalar_bound (hp : P*P = P) (hn : ‖P‖ ≤ 1) (A B : Obs E) (z : ℂ) :
    ‖bracket (P*A*P) (P*B*P)‖ ≤ 2*‖P*A*P-z • P‖*‖B‖ := by
  rw [bracket_cancel hp _ _ z]
  exact (bracket_norm ..).trans (mul_le_mul_of_nonneg_left (compress_norm hn _) (by positivity))

def highPass (H A : Obs E) := A-filtered w H A

include g

theorem no_band (A : Obs E) : V.starProjection * highPass w H A * V.starProjection = 0 := by
  rw [highPass,mul_sub,sub_mul,keep_filter w g,sub_self]

theorem highPass_eq (A : Obs E) : highPass w H A = -adjointAction H (transport w H A) := by
  have he := transport_comm w (half_pos g.positive) g.self A
  rw [highPass,action,← he]
  abel

theorem highPass_bracket (A B : Obs E) :
    V.starProjection*bracket (highPass w H A) B*V.starProjection =
      V.starProjection*bracket A B*V.starProjection -
      bracket (V.starProjection*A*V.starProjection) (V.starProjection*B*V.starProjection) := by
  rw [highPass,bracket_sub,mul_sub,sub_mul,compress_left (projection_sq V) (commute_filter w g _),
    keep_filter w g]

theorem highPass_zero (A : Obs E) (hc : Commute V.starProjection B) :
    V.starProjection*bracket (highPass w H A) B*V.starProjection = 0 := by
  rw [compress_right (projection_sq V) hc,no_band w g,bracket,zero_mul,mul_zero,sub_self]

end FCI.Switch
