module

public import FCI.SwitchNorm

/-!
# Low-rate control for coherent superpositions in the occupied space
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

open Box.Flux
variable {C : ℝ} {w}

theorem low_sum (he : 0 < η) (hu : η ≤ 1) (hm : 1 ≤ M) (hn : 0 ≤ ε) (C y : ℝ) :
    8*((4*ε*M^2/η + 16*ε*M^4)/(2*η) +
      (4*ε*M^5 + η^2*(2*C*y^4+4*ε*M^6))) ≤
      144*ε*M^6/η^2 + 16*C*y^4*η^2 := by
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm (by decide : 2 ≤ 6)) hn
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul
    (pow_le_pow_right₀ hm (by decide : 4 ≤ 6)) hu he.le (by positivity)) hn
  have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul
    (pow_le_pow_right₀ hm (by decide : 5 ≤ 6)) (show η^2 ≤ 1 from pow_le_one₀ he.le hu)
    (sq_nonneg _) (by positivity)) hn
  have h₄ := mul_le_mul_of_nonneg_left (show η^4 ≤ 1 from pow_le_one₀ he.le hu)
    (show 0 ≤ ε*M^6 by positivity)
  field_simp
  linarith only [h₁,h₂,h₃,h₄]

theorem Currents.slow (h : Currents w V H A B ε M C) (g : Gap V H c ε δ)
    (he : 0 < η) (hu : η ≤ 1) (hs : η ≤ small w)
    (hv : Variation H V.starProjection A X) (hy : Variation H V.starProjection B Y) :
    let P := V.starProjection
    ‖response H A B P η - unitHall • (P*bracket X Y*P)‖ ≤
      144*ε*M^6/η^2 + 16*C*w.mass^4*η^2 := by
  obtain ⟨Z,hz⟩ := solve w g.self he hs B
  exact (raw_norm he (h.raw_error g he hz) (h.compare_curvature g he hs hv hy hz)).trans
    (low_sum he hu h.one g.nn _ _)

end FCI.Switch
