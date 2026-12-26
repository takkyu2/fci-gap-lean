module

public import FCI.Bose.Chern
public import FCI.DC

/-!
# Exact half-integer twist average after the physical zero-rate limit
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock
open Box Matrix Berry

theorem GroundPair.kernel {L H N : ℕ} {K : Twist → Module.End ℂ (Space L H)}
    {P : Family L H} {δ : ℝ} (hg : GroundPair N K P δ)
    (t : Twist) : Kernel (matrixOf (K t)) (P t) := by
  obtain ⟨_,_,hp,hi,hv,_,_,⟨ha,_⟩,_⟩ := hg.2 t
  refine ⟨matrixOf_adj ?_,hp,hi,fun v => ?_⟩
  · exact LinearMap.IsSymmetric.adjoint_eq ha
  · have he := hv (WithLp.toLp 2 v)
    rw [← show ⇑(WithLp.toLp 2 v : Space L H) = v from rfl,matrixOf_apply]
    exact he.trans ⟨fun h => by rw [h]; rfl,fun h => PiLp.ext (congrFun h)⟩

variable {U : Type*} [Fintype U] [DecidableEq U]
    {H P : Twist → Matrix U U ℂ}

theorem equal_current (h : Bundle H P) :
    equalKubo H P = equalHall P := by
  funext t
  have hl : P t * ((1/2:ℂ) • P t) = (1/2:ℂ) • P t := by
    rw [Matrix.mul_smul,(h.kernel t).idem]
  have hr : (1/2:ℂ) • P t * P t = (1/2:ℂ) • P t := by
    rw [Matrix.smul_mul,(h.kernel t).idem]
  rw [equalKubo]
  push_cast
  rw [h.kubo_response t hl hr,Matrix.smul_mul,trace_smul,smul_eq_mul,
    equalHall,curvature]
  push_cast
  ring

theorem GroundPair.bundle {L H N : ℕ} {K : Twist → Module.End ℂ (Space L H)}
    {P : Family L H} {δ : ℝ} (hg : GroundPair N K P δ)
    (hh : Smooth (fun t => matrixOf (K t))) :
    Bundle (fun t => matrixOf (K t)) P := ⟨hh,hg.1,hg.kernel⟩

/-- Zero-rate limit and exact twist-averaged equal-weight current response
at finite volume. No pointwise quantization is claimed. -/
theorem parent_hall {L H N : ℕ} [NeZero L] [NeZero H]
    (hm : L*H = 2*N) (hs : 3 ≤ N) :
    ∃ (P : Family L H) (μ₀ d : ℝ), 0 < μ₀ ∧ 0 < d ∧ chern P = 1 ∧
      ∀ μ ∈ Set.Ioc 0 μ₀, let A := fun t => matrixOf (hard L H t μ N)
        GroundPair N (fun t => hard L H t μ N) P (μ*d) ∧ Smooth A ∧
        (∀ t ρ, P t * ρ = ρ → ρ * P t = ρ →
          Tendsto (switchedHall A P t ρ) (𝓝[>] 0) (𝓝 (kubo A P t ρ))) ∧
        avg (equalKubo A P) = 1/2 := by
  obtain ⟨P,μ₀,d,hμ₀,hd,hg,hc,ha⟩ := parent_chern hm hs
  refine ⟨P,μ₀,d,hμ₀,hd,hc,fun μ hμ => ?_⟩
  have hf := (hg μ hμ).bundle (hard_smooth L H μ N)
  exact ⟨hg μ hμ,hf.hamiltonian,fun t _ => hf.dc t,by rw [equal_current hf,ha]⟩

end FCI.Bose
