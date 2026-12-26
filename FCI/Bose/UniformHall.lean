module

public import FCI.Bose.UniformGap

/-!
# Uniform gap and Hall response in the two-orbital hopping-only parent
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock

open Box Matrix Berry Level

/-- The gap scale and the open chemical potential interval are fixed before
both lengths. The exact response here is the twist average of the doublet. -/
theorem uniform_parent_hall :
    ∃ μ₀ d : ℝ, 0 < μ₀ ∧ 0 < d ∧ ∃ m : ℕ, ∀ (L H : ℕ) [NeZero L] [NeZero H],
      m ≤ L → m ≤ H → ∀ N : ℕ, L*H = 2*N →
      ∃ P : Family L H, chern P = 1 ∧
      ∀ μ ∈ Set.Ioc 0 μ₀, let A := fun t => matrixOf (hard L H t μ N)
        GroundPair N (fun t => hard L H t μ N) P (μ*d) ∧ Smooth A ∧
        (∀ t ρ, P t * ρ = ρ → ρ * P t = ρ →
          Tendsto (switchedHall A P t ρ) (𝓝[>] 0) (𝓝 (kubo A P t ρ))) ∧
        avg (equalKubo A P) = 1/2 := by
  obtain ⟨μ₀,d,hμ₀,hd,m,h⟩ := uniform_gap
  refine ⟨μ₀,d,hμ₀,hd,m+3,fun L H _ _ hL hH N hm => ?_⟩
  have hs : 3 ≤ N := by nlinarith
  let b := basis₂ hm
  have hf := columns_frame b
  obtain ⟨hc,ha⟩ := columns_flux b hm
  refine ⟨proj (columns b),hc,fun μ hμ => ?_⟩
  have hg : GroundPair N (fun t => hard L H t μ N) (proj (columns b)) (μ*d) := by
    refine ⟨hf.smooth_proj,fun t => ?_⟩
    obtain ⟨hp,hk,hr,ho,_⟩ := h L H (by omega) (by omega) N hm hs μ hμ t
    have hv (v : Space L H) : v ∈ ground L H t N ↔ hard L H t μ N v = 0 := by
      rw [← hk,LinearMap.mem_ker]
    refine ⟨proj_periodic b hm (gridX L H t),proj_periodic b hm (gridY L H t),
      Berry.Frame.adj _ _,hf.idem t,fun v => (columns_fixed hm b t v).trans (hv v),
      fun v he => ground_sector L H N t ((hv v).mpr he),hr,?_⟩
    have ha := Level.symm (hard_hermitian (L := L) (H := H) t μ N)
    have hd' := charge_dimension hm hs
    have hg (v) := (hv v).mp
    have hzero : (0 : Module.End ℂ (Space L H)).IsSymmetric := by intro x y; simp
    have h₁ := perturbed ha (hd'.trans_le (chargeSpace L H N).finrank_le)
      (ground_two hm t) hp hg ho hzero small_zero
    have h₂ := subspace_cluster ha (ground_sector L H N t) hd' (ground_two hm t)
      (fun v _ => hp v) hg (fun v h' _ => ho v h') hzero small_zero
    simpa only [add_zero,mul_zero,sub_zero] using And.intro h₁ h₂
  have hb := hg.bundle (hard_smooth L H μ N)
  exact ⟨hg,hb.hamiltonian,fun t _ => hb.dc t,by rw [equal_current hb,ha]⟩

end FCI.Bose
