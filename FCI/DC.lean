module

public import FCI.Static

/-!
# Taking the zero-switching-rate limit before the volume limit

Both signs of the switching frequency are present. The derivative of
the observable contributes to the numerator prior to division by the EMF.
-/

@[expose] public section
noncomputable section
open Matrix Real Filter Topology
namespace FCI.Berry
open Box

variable {U : Type*} [Fintype U] [DecidableEq U]
    {H P : Twist → Matrix U U ℂ}

theorem Bundle.regularPart_cont (h : Bundle H P) (d e t : Twist) :
    ContinuousAt (regularPart H P d e t) 0 :=
  continuousAt_const.mul ((h.kernel t).regular_cont.mul continuousAt_const)

theorem Bundle.lag_cont (h : Bundle H P) (t : Twist) :
    ContinuousAt (lag H P t) 0 := by
  apply (h.regularPart_cont dx dy t).sub
  exact (h.regularPart_cont dy dx t).comp_of_eq (continuousAt_id.neg) neg_zero

theorem Bundle.dc (h : Bundle H P) (t : Twist) {ρ : Matrix U U ℂ}
    (hl : P t * ρ = ρ) (hr : ρ * P t = ρ) :
    Tendsto (switchedHall H P t ρ) (𝓝[>] 0) (𝓝 (kubo H P t ρ)) := by
  let f := fun η => (2*(π:ℂ)/Complex.I) * (ρ * lag H P t η).trace
  have hc : ContinuousAt f 0 := continuousAt_const.mul
    ((continuous_id.matrix_trace.continuousAt).comp (continuousAt_const.mul (h.lag_cont t)))
  have he : f 0 = kubo H P t ρ := by
    simp only [f,lag_zero,trace_supported hl hr,kubo,Nat.cast_ofNat]
  rw [← he]
  apply (tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto).congr'
  have hp := (h.kernel t).nearby
  have hn : Tendsto (fun η : ℝ => -η) (𝓝[>] 0) (𝓝 0) := by
    have hc' : ContinuousAt (fun η : ℝ => -η) 0 := by fun_prop
    simpa only [neg_zero] using
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0:ℝ)) hc'.tendsto)
  filter_upwards [self_mem_nhdsWithin, hp.filter_mono nhdsWithin_le_nhds,
    hn.eventually hp] with η hη hp' hm'
  have hne : η ≠ 0 := ne_of_gt hη
  have hne' : (η:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
  unfold f switchedHall
  push_cast
  rw [h.cancel t hne hp' hm',Matrix.mul_smul,trace_smul,smul_eq_mul]
  field_simp
  ring_nf
  simp [Complex.I_sq]

theorem Bundle.equal_dc (h : Bundle H P) (t : Twist) :
    Tendsto (switchedHall H P t ((1/((3:ℕ):ℂ):ℂ) • P t)) (𝓝[>] 0) (𝓝 (equalKubo H P t)) :=
  h.dc t (by rw [Matrix.mul_smul,(h.kernel t).idem])
    (by rw [Matrix.smul_mul,(h.kernel t).idem])

end FCI.Berry

namespace FCI.Box
open Berry

theorem GroundTriple.bundle {L H N : ℕ} {K : Twist → Module.End ℂ (Space L H)}
    {P : Family L H} {δ : ℝ} (hg : GroundTriple N K P δ)
    (hh : Smooth (fun t => matrixOf (K t))) :
    Bundle (fun t => matrixOf (K t)) P := ⟨hh,hg.1,hg.kernel⟩

/-- Zero-rate limit and exact twist-averaged equal-weight current response
at finite volume. No pointwise quantization is claimed. -/
theorem parent_hall {L H N : ℕ} [NeZero L] [NeZero H]
    (hm : L*H = 3*N) (hs : 36 < L*H) :
    ∃ (P : Family L H) (μ₀ d : ℝ), 0 < μ₀ ∧ 0 < d ∧ chern P = 1 ∧
      ∀ μ ∈ Set.Ioc 0 μ₀, let A := fun t => matrixOf (parent L H t μ N)
        GroundTriple N (fun t => parent L H t μ N) P (μ*d) ∧ Smooth A ∧
        (∀ t ρ, P t * ρ = ρ → ρ * P t = ρ →
          Tendsto (switchedHall A P t ρ) (𝓝[>] 0) (𝓝 (kubo A P t ρ))) ∧
        avg (equalKubo A P) = 1/3 := by
  obtain ⟨P,μ₀,d,hμ₀,hd,hg,hc,ha⟩ := parent_chern hm hs
  refine ⟨P,μ₀,d,hμ₀,hd,hc,fun μ hμ => ?_⟩
  have hf := (hg μ hμ).bundle (parent_smooth L H μ N)
  exact ⟨hg μ hμ,hf.hamiltonian,fun t _ => hf.dc t,by rw [hf.equal_current,ha]⟩

end FCI.Box
