module

public import FCI.SwitchSup
public import FCI.SwitchBandCost
public import FCI.SwitchIntra

/-!
# Bounds that separate the global current norm from crossing locality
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

/-- Only the crossing estimate C needs to be uniform in the volume. -/
structure Currents (V : Submodule ℂ E) (H A B : Obs E) (ε M C : ℝ) : Prop where
  one : 1 ≤ M
  mass : w.mass ≤ M
  first : ‖A‖ ≤ M
  second : ‖B‖ ≤ M
  left : ∃ z : ℂ, ‖V.starProjection*A*V.starProjection-z • V.starProjection‖ ≤ ε*M
  right : ∃ z : ℂ, ‖V.starProjection*B*V.starProjection-z • V.starProjection‖ ≤ ε*M
  growth : Growth w.κ H A B C

variable {C : ℝ}
variable {w}
namespace Currents
variable (h : Currents w V H A B ε M C)
include h

theorem nn : 0 ≤ M := zero_le_one.trans h.one

include g

theorem coherence (he : 0 < η) (hz : Solves w H B Z η) :
    let P := V.starProjection
    let R := highPass w H A
    let S := highPass w H B
    ‖P*raw H R S η*P - (2*(η:ℂ)) • (P*bracket R Z*P)‖ ≤ 16*ε*M^4 := by
  dsimp only
  rw [even_bracket w g he (residual w g hz),sub_right_comm,sub_self,zero_sub,
    norm_neg,norm_smul,Complex.norm_I,one_mul]
  refine (compressed_action g _).trans ?_
  have hw := w.mass_nn
  have hm := h.nn
  have hg := g.nn
  have h₁ := switched_forward w g he A
  have h₂ := switched_backward w g he B
  refine (mul_le_mul_of_nonneg_left (bracket_norm ..) (by positivity : 0 ≤ 2*ε)).trans ?_
  calc
    _ ≤ 2*ε*(2*(2*(M*M))*(2*(M*M))) := by
      gcongr
      · exact h₁.trans (by gcongr; exact h.first; exact h.mass)
      exact h₂.trans (by gcongr; exact h.second; exact h.mass)
    _ = _ := by ring

theorem raw_error (he : 0 < η) (hz : Solves w H B Z η) :
    let P := V.starProjection
    ‖P*raw H A B η*P - (2*(η:ℂ)) • (P*bracket (highPass w H A) Z*P)‖ ≤
      4*ε*M^2/η + 16*ε*M^4 := by
  dsimp only
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (internal_error w g he h.first h.second h.left h.right) (h.coherence g he hz))

end Currents

end FCI.Switch
