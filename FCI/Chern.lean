module

public import FCI.TripletFrame

/-!
# Chern number and equal-weight twist average of the physical ground sector

At each finite volume the gap and chemical-potential interval here are
common to all twists. The claim concerns the untruncated parent.
-/

@[expose] public section
noncomputable section
open Module Matrix
namespace FCI.Box
open Fock Level Berry

variable {L H N : ℕ} [NeZero L] [NeZero H]

theorem columns_fixed (hm : L*H = 3*N) (b : Basis₃ L H N) (t : Twist)
    (v : Space L H) :
    proj (columns b) t *ᵥ ⇑v = ⇑v ↔ v ∈ ground L H t N := by
  rw [(columns_frame b).fixed,columns_range _ hm]
  rfl

/-- The same smooth projector works throughout a chemical potential interval.
The Chern integral uses the two physical derivatives in the occupation basis. -/
theorem parent_chern (hm : L*H = 3*N) (hs : 36 < L*H) :
    ∃ (P : Family L H) (μ₀ d : ℝ), 0 < μ₀ ∧ 0 < d ∧
      (∀ μ ∈ Set.Ioc 0 μ₀, GroundTriple N (fun t => parent L H t μ N) P (μ*d)) ∧
      chern P = 1 ∧ avg (equalHall P) = 1/3 := by
  obtain ⟨μ₀,d,hμ₀,hd,h⟩ := parent_gap hm hs
  let b := basis₃ hm
  have hf := columns_frame b
  refine ⟨proj (columns b),μ₀,d,hμ₀,hd,?_,columns_flux b hm hs⟩
  intro μ hμ
  refine ⟨hf.smooth_proj,fun t => ?_⟩
  obtain ⟨hp,hk,hr,ho⟩ := h μ hμ t
  have hv (v : Space L H) : v ∈ ground L H t N ↔ parent L H t μ N v = 0 := by
    rw [← hk,LinearMap.mem_ker]
  refine ⟨proj_periodic b hm hs (gridX L H t),proj_periodic b hm hs (gridY L H t),
    Berry.Frame.adj _ _,hf.idem t,fun v => (columns_fixed hm b t v).trans (hv v),
    fun v he => ground_sector L H N t ((hv v).mpr he),hr,?_⟩
  have ha := Level.symm (parent_hermitian (L := L) (H := H) t μ N)
  have hd' := charge_dimension hm hs
  have hg (v) := (hv v).mp
  have hzero : (0 : Module.End ℂ (Space L H)).IsSymmetric := by intro x y; simp
  have h₁ := perturbed ha (hd'.trans_le (chargeSpace L H N).finrank_le)
    (ground_three hm t) hp hg ho hzero small_zero
  have h₂ := subspace_cluster ha (ground_sector L H N t) hd' (ground_three hm t)
    (fun v _ => hp v) hg (fun v h' _ => ho v h') hzero small_zero
  simpa only [add_zero,mul_zero,sub_zero] using And.intro h₁ h₂

end FCI.Box
