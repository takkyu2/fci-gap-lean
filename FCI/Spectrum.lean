module

public import FCI.Canonical

/-!
# Bottom four physical eigenvalues at fixed volume
-/

@[expose] public section
noncomputable section
open Module
namespace FCI.Box
open Fock Level

variable {L H N : ℕ} [NeZero L] [NeZero H]

omit [NeZero L] [NeZero H] in
theorem charge_dimension (hm : L*H = 3*N) (hs : 36 < L*H) :
    3 < finrank ℂ (chargeSpace L H N) := by
  apply sector_dimension _ (by omega)
  simp only [Orb,Cell,Fintype.card_prod,Fintype.card_fin]
  omega

omit [NeZero L] [NeZero H] in
theorem ground_sector (L H N : ℕ) (θ : Twist) : ground L H θ N ≤ chargeSpace L H N :=
  fun _ h => mem_sector.mpr (show ZeroMode θ N _ from h).sector

omit [NeZero L] [NeZero H] in
theorem canonical_action {A : Module.End ℂ (Space L H)} (ha : Conserves A)
    (ψ : chargeSpace L H N) :
    (compress (chargeSpace L H N) A ψ).val = A ψ.val :=
  compress_apply (ha.sector N) ψ

/-- The same positive μ and δ work at every twist of a fixed box.
The perturbation bound is in *total* quadratic-form norm. -/
theorem finite_spectrum (hm : L*H = 3*N) (hs : 36 < L*H) :
    ∃ μ δ : ℝ, 0 < μ ∧ 0 < δ ∧ ∀ (θ : Twist) (B : Module.End ℂ (Space L H)) (ε : ℝ),
      B.IsSymmetric → Small B ε →
      Cluster (parent L H θ μ N + B) ε (δ-2*ε) ∧
      Cluster (E := ↥(chargeSpace L H N)) (compress (chargeSpace L H N) (parent L H θ μ N + B)) ε (δ-2*ε) ∧
      (Conserves B → ∀ ψ : chargeSpace L H N,
        (compress (chargeSpace L H N) (parent L H θ μ N + B) ψ).val =
          (parent L H θ μ N + B) ψ.val) := by
  obtain ⟨μ,d,hμ,hd,h⟩ := parent_gap hm hs
  refine ⟨μ,μ*d,hμ,mul_pos hμ hd,fun θ B ε hb he => ?_⟩
  obtain ⟨hp,_,_,ho⟩ := h μ ⟨hμ,le_rfl⟩ θ
  have ha := Level.symm (parent_hermitian (L := L) (H := H) θ μ N)
  have hr := ground_three hm θ
  have hd' := charge_dimension hm hs
  have hg (v) (hv : v ∈ ground L H θ N) := parent_kills hm hs hv μ
  exact ⟨perturbed ha (hd'.trans_le (chargeSpace L H N).finrank_le) hr hp hg ho hb he,
    subspace_cluster ha (ground_sector _ _ _ _) hd' hr (fun v _ => hp v) hg
      (fun v hv _ => ho v hv) hb he,fun hc =>
        canonical_action ((physical_conserves _ _ _).add hc)⟩

theorem exact_spectrum (hm : L*H = 3*N) (hs : 36 < L*H) :
    ∃ μ δ : ℝ, 0 < μ ∧ 0 < δ ∧ ∀ θ : Twist,
      Cluster (parent L H θ μ N) 0 δ ∧
      Cluster (E := ↥(chargeSpace L H N)) (compress (chargeSpace L H N) (parent L H θ μ N)) 0 δ := by
  obtain ⟨μ,δ,hμ,hδ,h⟩ := finite_spectrum hm hs
  refine ⟨μ,δ,hμ,hδ,fun θ => ?_⟩
  obtain ⟨h₁,h₂,_⟩ := h θ 0 0 (by intro x y; simp) small_zero
  simpa only [add_zero,mul_zero,sub_zero] using And.intro h₁ h₂

omit [NeZero L] [NeZero H] in
/-- On the canonical space, changing the chemical potential changes
no matrix element or eigenvalue. -/
theorem neutral_shift (θ : Twist) (μ ν : ℝ) (N : ℕ) :
    compress (chargeSpace L H N) (parent L H θ μ N) =
    compress (chargeSpace L H N) (parent L H θ ν N) := by
  apply LinearMap.ext
  intro ψ
  have hn := mem_sector.mp ψ.property
  change (chargeSpace L H N).orthogonalProjectionOnto (parent L H θ μ N ψ.val) =
    (chargeSpace L H N).orthogonalProjectionOnto (parent L H θ ν N ψ.val)
  rw [parent,parent,hn.fixed,hn.fixed]

end FCI.Box
