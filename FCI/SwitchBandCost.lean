module

public import FCI.SwitchJacobi

/-!
# Coherence error controlled by the band width, without an internal energy denominator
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

theorem differential_bound (h : star H = H) (he : 0 < η) (A : Obs E) :
    ‖laplace H (adjointAction H A) η‖ ≤ 2*‖A‖ := by
  rw [laplace_diff h he,norm_smul,Complex.norm_I,one_mul,two_mul]
  refine (norm_sub_le ..).trans (add_le_add_left ?_ _)
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he]
  exact (mul_le_mul_of_nonneg_left (laplace_bound h he A) he.le).trans_eq
    (mul_div_cancel₀ _ he.ne')

include g

theorem compressed_action (A : Obs E) :
    ‖V.starProjection*adjointAction H A*V.starProjection‖ ≤ 2*ε*‖A‖ := by
  let P := V.starProjection
  let K := centered H c
  have hp : P*K = K*P := by
    rw [show K = H - (c:ℂ) • 1 from rfl,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,
      one_mul,mul_one]
    exact congrArg (· - (c:ℂ) • P) g.comm.eq
  rw [← centered_action H A c,action,mul_sub,sub_mul]
  change ‖P*(K*A)*P-P*(A*K)*P‖ ≤ _
  rw [← mul_assoc P K A,hp,← mul_assoc P A K,mul_assoc (P*A)]
  have hr (Z : Obs E) : ‖P*Z‖ ≤ ‖Z‖ :=
    (norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) (proj_norm V))
  have hs (Z : Obs E) : ‖Z*P‖ ≤ ‖Z‖ :=
    (norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) (proj_norm V))
  refine (norm_sub_le ..).trans ?_
  have hl : ‖K*P‖ ≤ ε := g.internal
  exact (add_le_add ((hs _).trans ((norm_mul_le ..).trans
    (mul_le_mul_of_nonneg_right hl (norm_nonneg _)))) ((norm_mul_le ..).trans
    (mul_le_mul (hr _) hl (norm_nonneg _) (norm_nonneg _)))).trans_eq (by ring)

theorem switched_forward (he : 0 < η) (A : Obs E) :
    ‖laplace H (highPass w H A) η‖ ≤ 2*(‖A‖*w.mass) := by
  rw [highPass_eq w g,laplace_neg g.self he,norm_neg]
  exact (differential_bound g.self he _).trans
    (mul_le_mul_of_nonneg_left (primitive_mass w g.self _) (by norm_num))

theorem switched_backward (he : 0 < η) (A : Obs E) :
    ‖laplace (-H) (highPass w H A) η‖ ≤ 2*(‖A‖*w.mass) := by
  have hh (B : Obs E) : -adjointAction H B = adjointAction (-H) B := by
    rw [action,action,neg_mul,mul_neg,neg_sub_neg,neg_sub]
  rw [highPass_eq w g,hh]
  exact (differential_bound (negative g.self) he _).trans
    (mul_le_mul_of_nonneg_left (primitive_mass w g.self _) (by norm_num))

end FCI.Switch
