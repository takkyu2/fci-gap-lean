module

public import FCI.ChargeCurrent

/-!
# The switched physical response in full Fock space and at fixed charge
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
namespace FCI.Box
open Cooling Fock Screen Flow Flow.Resolution


open Berry Level

/-- The measured operator including coherence lifts exactly from the fixed-charge
sector. Both normalized traces equal the full spectral sum at each positive rate. -/
theorem charge_response {L H N : ℕ} {K : Operators L H} {S : Family L H}
    (hs : OccupiedTriple N K S) (t : Twist) (ha : (K t).IsSymmetric) {η : ℝ} (he : 0 < η) :
    let T := LinearMap.toContinuousLinearMap (K t)
    let A := fun d => LinearMap.toContinuousLinearMap (current (fun u => matrixOf (K u)) d t).toEuclideanLin
    let Q := LinearMap.toContinuousLinearMap (S t).toEuclideanLin
    let V := chargeSpace L H N
    let f := fun Y : Space L H →L[ℂ] Space L H => LinearMap.toContinuousLinearMap (compress V Y.toLinearMap)
    let B := Switch.response T (A dx) (A dy) Q η
    let C := Switch.response (E := ↥V) (f T) (f (A dx)) (f (A dy)) (f Q) η
    B = V.subtypeL.comp (C.comp V.orthogonalProjectionOnto) ∧
    rateHall K t ha η = (3:ℂ)⁻¹ * LinearMap.trace ℂ (Space L H) B.toLinearMap ∧
    rateHall K t ha η = (3:ℂ)⁻¹ * LinearMap.trace ℂ (↥V) C.toLinearMap := by
  have hk : star (boundedOp (K t)) = boundedOp (K t) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr ha
  obtain ⟨hl,hr⟩ := Flux.sector_full hs t
  obtain ⟨hu,hv⟩ := Switch.supported_response hk he (Flux.sector_motion hs t)
    (Flux.sector_current hs dx t) (Flux.sector_current hs dy t) hl hr
  have hh := Flux.rate_trace hs t ha he
  rw [Flux.tr3_apply] at hh
  exact ⟨hu,hh,hh.trans (congrArg ((3:ℂ)⁻¹ * ·) hv)⟩

end FCI.Box
