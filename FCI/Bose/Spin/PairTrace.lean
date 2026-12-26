module

public import FCI.Bose.Spin.Pointwise
public import FCI.ChargeResponse

/-!
# Physical positive-rate trace with a two-level occupation
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Cooling Screen Flow Flow.Resolution
open Box.Flux (Field Along Axis cell_bound phased Budget Terms total sum_bound total_bracket
    Square act field act_apply act_mul act_matrix field_along op_along along_variation
    Approximation approx_variation bracket_size curvature_scale propagation propagation_anti
    Control controls error_drop)
namespace Response
open Box.Flux (act_star)

section
open Switch Level Filtering
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {A B H K U : Obs E} {s t c a b M ε η δ : ℝ}
    {V W : Submodule ℂ E} {u v : E}

variable {α β ω γ ξ : ℝ} {X Y Z P Q : Obs E}

open Berry Matrix
variable {n : ℕ} (b₀ : OrthonormalBasis (Fin n) ℂ E)

theorem coords_diagonal (h : star H = H) (he : 0 < η) {e : Fin n → ℝ}
    (hb : ∀ i, H (b₀ i) = (e i:ℂ) • b₀ i) (hq : coords b₀ Q = Matrix.diagonal Short.filledTwo)
    (A B : Obs E) (i : Fin n) :
    coords b₀ (response H A B Q η) i i = 2*(π:ℂ)/Complex.I*
      ∑ j, Short.filledTwo i * antisym (coords b₀ A) (coords b₀ B) i j /
        (↑((e j-e i)^2+η^2:ℝ):ℂ) := by
  change coords b₀ ((2*(π:ℂ)/Complex.I/(2*(η:ℂ))) •
    (Q*(Resolution.bracket A (laplace H B η)-Resolution.bracket B (laplace H A η))*Q)) i i = _
  rw [map_smul,Matrix.smul_apply,smul_eq_mul,coords_mul,coords_mul,hq,mul_diagonal,
    diagonal_mul,coords_comm b₀ h he hb]
  simp only [mul_div_assoc,← Finset.mul_sum]
  have hu := Complex.ofReal_ne_zero.mpr he.ne'
  unfold Short.filledTwo
  split
  · field_simp
  simp

theorem trace_identity (h : star H = H) (he : 0 < η) {e : Fin n → ℝ}
    (hb : ∀ i, H (b₀ i) = (e i:ℂ) • b₀ i) (hq : coords b₀ Q = Matrix.diagonal Short.filledTwo) (A B : Obs E) :
    (2:ℂ)⁻¹ * LinearMap.trace ℂ E (response H A B Q η).toLinearMap =
      Short.pairSum e (coords b₀ A) (coords b₀ B) η := by
  rw [← coords_trace b₀,Matrix.trace,Short.pairSum]
  simp only [diag_apply,coords_diagonal b₀ h he hb hq,← Finset.mul_sum,Nat.cast_ofNat]
  ring
end

section
open Berry
variable {L H N : ℕ} {K : Operators L H} {S : Family L H} {t d : Twist} {η : ℝ}

theorem sector_motion (hs : Short.OccupiedPair N K S) (t : Twist) :
    Commute (chargeSpace L H N).starProjection (boundedOp (K t)) := by
  obtain ⟨_,_,_,_,_,_,hc,ha,_⟩ := hs.2.2 t
  exact stable_commute (hc.sector N) (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr ha)

theorem sector_current (hs : Short.OccupiedPair N K S) (d t : Twist) :
    Commute (chargeSpace L H N).starProjection (act (current (fun s => matrixOf (K s)) d t)) := by
  rw [current,map_neg]
  exact ((op_along hs.2.1 d t).commutes (sector_motion hs)).neg_right

theorem sector_full (hs : Short.OccupiedPair N K S) (t : Twist) :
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

theorem rate_trace (hs : Short.OccupiedPair N K S) (t : Twist) (ha : (K t).IsSymmetric)
    (he : 0 < η) :
    Short.pairRate K t ha η = tr2 (Switch.response (boundedOp (K t))
      (act (current (fun s => matrixOf (K s)) dx t))
      (act (current (fun s => matrixOf (K s)) dy t)) (act (S t)) η) := by
  obtain ⟨_,_,_,_,_,_,_,_,hq⟩ := hs.2.2 t
  have hk : star (boundedOp (K t)) = boundedOp (K t) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr ha
  let b := ha.eigenvectorBasis rfl
  have hh : Switch.coords b (act (S t)) = Matrix.diagonal Short.filledTwo := hq
  have hi (i) : boundedOp (K t) (b i) = (ha.eigenvalues rfl i:ℂ) • b i :=
    ha.apply_eigenvectorBasis rfl i
  let C := fun d => current (fun s => matrixOf (K s)) d t
  have hj := trace_identity b hk he hi hh (act (C dx)) (act (C dy))
  change Short.pairSum (ha.eigenvalues rfl) (inBasis b (C dx)) (inBasis b (C dy)) η = _
  rw [tr2_apply]
  exact hj.symm
end

section
open Berry Level

/-- The measured operator including coherence lifts exactly from the fixed-charge
sector. Both normalized traces equal the full spectral sum at each positive rate. -/
theorem charge_response {L H N : ℕ} {K : Operators L H} {S : Family L H}
    (hs : Short.OccupiedPair N K S) (t : Twist) (ha : (K t).IsSymmetric) {η : ℝ} (he : 0 < η) :
    let T := LinearMap.toContinuousLinearMap (K t)
    let A := fun d => LinearMap.toContinuousLinearMap (current (fun u => matrixOf (K u)) d t).toEuclideanLin
    let Q := LinearMap.toContinuousLinearMap (S t).toEuclideanLin
    let V := chargeSpace L H N
    let f := fun Y : Space L H →L[ℂ] Space L H => LinearMap.toContinuousLinearMap (compress V Y.toLinearMap)
    let B := Switch.response T (A dx) (A dy) Q η
    let C := Switch.response (E := ↥V) (f T) (f (A dx)) (f (A dy)) (f Q) η
    B = V.subtypeL.comp (C.comp V.orthogonalProjectionOnto) ∧
    Short.pairRate K t ha η = (2:ℂ)⁻¹ * LinearMap.trace ℂ (Space L H) B.toLinearMap ∧
    Short.pairRate K t ha η = (2:ℂ)⁻¹ * LinearMap.trace ℂ (↥V) C.toLinearMap := by
  have hk : star (boundedOp (K t)) = boundedOp (K t) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr ha
  obtain ⟨hl,hr⟩ := sector_full hs t
  obtain ⟨hu,hv⟩ := Switch.supported_response hk he (sector_motion hs t)
    (sector_current hs dx t) (sector_current hs dy t) hl hr
  have hh := rate_trace hs t ha he
  rw [tr2_apply] at hh
  exact ⟨hu,hh,hh.trans (congrArg ((2:ℂ)⁻¹ * ·) hv)⟩
end

end Response

end FCI.Bose.Spin
