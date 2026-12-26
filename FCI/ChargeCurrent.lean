module

public import FCI.ResponseSupport
public import FCI.SeamDiagonal
public import FCI.TraceIdentity

/-!
# Conservation of charge by the twist derivative and its switched response
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
namespace FCI.Box
open Cooling Fock Screen Flow Flow.Resolution
namespace Flux

open Berry
variable {L H N : ℕ} {K : Operators L H} {S : Family L H} {t d : Twist} {η : ℝ}

theorem Along.commutes {P A : EndC L H} {F : Field L H} (hd : Along F d t A)
    (hc : ∀ u, Commute P (F u)) : Commute P A := by
  apply (commutes_iff ..).mpr
  have hi := ((adjointAction P).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  change HasDerivAt (fun s : ℝ => adjointAction P (F (t+s • d))) (adjointAction P A) 0 at hi
  simp only [fun s => (commutes_iff ..).mp (hc s)] at hi
  exact hi.unique (hasDerivAt_const 0 (0 : EndC L H))

theorem sector_motion (hs : OccupiedTriple N K S) (t : Twist) :
    Commute (chargeSpace L H N).starProjection (boundedOp (K t)) := by
  obtain ⟨_,_,_,_,_,_,hc,ha,_⟩ := hs.2.2 t
  exact stable_commute (hc.sector N) (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr ha)

theorem sector_current (hs : OccupiedTriple N K S) (d t : Twist) :
    Commute (chargeSpace L H N).starProjection (act (current (fun s => matrixOf (K s)) d t)) := by
  rw [current,map_neg]
  exact ((op_along hs.2.1 d t).commutes (sector_motion hs)).neg_right

theorem sector_full (hs : OccupiedTriple N K S) (t : Twist) :
    (chargeSpace L H N).starProjection * act (S t) = act (S t) ∧
      act (S t) * (chargeSpace L H N).starProjection = act (S t) := by
  obtain ⟨_,_,ha,_,hv,_⟩ := hs.2.2 t
  have he : (chargeSpace L H N).starProjection * act (S t) = act (S t) := by
    apply ContinuousLinearMap.ext
    intro x
    exact Submodule.starProjection_eq_self_iff.mpr (hv x)
  refine ⟨he,?_⟩
  have hh := congrArg star he
  rwa [star_mul,act_star,ha,proj_star] at hh

theorem rate_trace (hs : OccupiedTriple N K S) (t : Twist) (ha : (K t).IsSymmetric)
    (he : 0 < η) :
    rateHall K t ha η = tr3 (Switch.response (boundedOp (K t))
      (act (current (fun s => matrixOf (K s)) dx t))
      (act (current (fun s => matrixOf (K s)) dy t)) (act (S t)) η) := by
  obtain ⟨_,_,_,_,_,_,_,_,hq⟩ := hs.2.2 t
  have hk : star (boundedOp (K t)) = boundedOp (K t) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr ha
  let b := ha.eigenvectorBasis rfl
  have hh : Switch.coords b (act (S t)) = Matrix.diagonal occupied := hq
  have hi (i) : boundedOp (K t) (b i) = (ha.eigenvalues rfl i:ℂ) • b i :=
    ha.apply_eigenvectorBasis rfl i
  let C := fun d => current (fun s => matrixOf (K s)) d t
  have hj := Switch.trace_identity b hk he hi hh (act (C dx)) (act (C dy))
  change rateSum (ha.eigenvalues rfl) (inBasis b (C dx)) (inBasis b (C dy)) η = _
  rw [tr3_apply]
  exact hj.symm

end Flux
end FCI.Box
