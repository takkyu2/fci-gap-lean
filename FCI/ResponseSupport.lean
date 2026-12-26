module

public import FCI.SwitchSector

/-!
# A response supported in the sector and the equality of the two traces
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

theorem crop_lift (hl : V.starProjection*A = A) (hr : A*V.starProjection = A) :
    A = V.subtypeL.comp ((crop V A).comp V.orthogonalProjectionOnto) := by
  show A = V.starProjection*A*V.starProjection
  rw [hl,hr]

theorem crop_trace (hl : V.starProjection*A = A) :
    LinearMap.trace ℂ E A.toLinearMap = LinearMap.trace ℂ V (crop V A).toLinearMap := by
  have he := LinearMap.trace_comp_comm' (V.orthogonalProjectionOnto.toLinearMap.comp A.toLinearMap)
    V.subtype
  change LinearMap.trace ℂ E (V.starProjection*A).toLinearMap = _ at he
  rw [hl] at he
  exact he

theorem keep_response (hl : V.starProjection*Q = Q) (hr : Q*V.starProjection = Q)
    (H A B : Obs E) (η : ℝ) :
    V.starProjection*response H A B Q η = response H A B Q η ∧
      response H A B Q η*V.starProjection = response H A B Q η := by
  unfold response
  constructor
  · rw [mul_smul_comm,← mul_assoc,← mul_assoc,hl]
  rw [smul_mul_assoc,mul_assoc _ Q,hr]

theorem supported_response (h : star H = H) (he : 0 < η) (hc : Commute V.starProjection H)
    (ha : Commute V.starProjection A) (hb : Commute V.starProjection B)
    (hl : V.starProjection*Q = Q) (hr : Q*V.starProjection = Q) :
    let T := response H A B Q η
    let J := response (crop V H) (crop V A) (crop V B) (crop V Q) η
    T = V.subtypeL.comp (J.comp V.orthogonalProjectionOnto) ∧
    LinearMap.trace ℂ E T.toLinearMap = LinearMap.trace ℂ V J.toLinearMap := by
  obtain ⟨h₁,h₂⟩ := keep_response hl hr H A B η
  dsimp only
  rw [← crop_response h he hc ha hb (show Commute V.starProjection Q from hl.trans hr.symm)]
  exact ⟨crop_lift h₁ h₂,crop_trace h₁⟩

end FCI.Switch
