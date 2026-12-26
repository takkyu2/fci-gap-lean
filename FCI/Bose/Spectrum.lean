module

public import FCI.Bose.PairCluster
public import FCI.Spectrum

/-!
# The full and canonical hard-core gaps, uniformly in twist at each fixed volume
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock
open Box Level

variable {L H N : ℕ} [NeZero L] [NeZero H]

omit [NeZero L] [NeZero H] in
theorem charge_dimension (hm : L*H = 2*N) (hs : 3 ≤ N) :
    2 < finrank ℂ (chargeSpace L H N) := by
  apply lt_trans (by decide : 2 < 3)
  apply sector_dimension _ (by omega)
  simp only [Orb,Cell,Fintype.card_prod,Fintype.card_fin]
  omega

omit [NeZero L] [NeZero H] in
theorem ground_sector (L H N : ℕ) (θ : Twist) : ground L H θ N ≤ chargeSpace L H N :=
  fun _ h => mem_sector.mpr (show Dark θ N _ from h).sector

/-- The same positive μ and δ work at every twist of a fixed box.
The perturbation bound is in *total* quadratic-form norm. -/
theorem finite_spectrum (hm : L*H = 2*N) (hs : 3 ≤ N) :
    ∃ μ δ : ℝ, 0 < μ ∧ 0 < δ ∧ ∀ (θ : Twist) (B : Module.End ℂ (Space L H)) (ε : ℝ),
      B.IsSymmetric → Small B ε →
      PairCluster (hard L H θ μ N + B) ε (δ-2*ε) ∧
      PairCluster (E := ↥(chargeSpace L H N)) (compress (chargeSpace L H N) (hard L H θ μ N + B)) ε (δ-2*ε) ∧
      (Conserves B → ∀ ψ : chargeSpace L H N,
        (compress (chargeSpace L H N) (hard L H θ μ N + B) ψ).val =
          (hard L H θ μ N + B) ψ.val) := by
  obtain ⟨μ,d,hμ,hd,h⟩ := parent_gap hm hs
  refine ⟨μ,μ*d,hμ,mul_pos hμ hd,fun θ B ε hb he => ?_⟩
  obtain ⟨hp,_,_,ho⟩ := h μ ⟨hμ,le_rfl⟩ θ
  have ha := Level.symm (hard_hermitian (L := L) (H := H) θ μ N)
  have hr := ground_two hm θ
  have hd' := charge_dimension hm hs
  have hg (v) (hv : v ∈ ground L H θ N) := parent_kills hv μ
  exact ⟨perturbed ha (hd'.trans_le (chargeSpace L H N).finrank_le) hr hp hg ho hb he,
    subspace_cluster ha (ground_sector _ _ _ _) hd' hr (fun v _ => hp v) hg
      (fun v hv _ => ho v hv) hb he,fun hc =>
        canonical_action ((spin_conserves _ _ _).add hc)⟩

theorem exact_spectrum (hm : L*H = 2*N) (hs : 3 ≤ N) :
    ∃ μ δ : ℝ, 0 < μ ∧ 0 < δ ∧ ∀ θ : Twist,
      PairCluster (hard L H θ μ N) 0 δ ∧
      PairCluster (E := ↥(chargeSpace L H N)) (compress (chargeSpace L H N) (hard L H θ μ N)) 0 δ := by
  obtain ⟨μ,δ,hμ,hδ,h⟩ := finite_spectrum hm hs
  refine ⟨μ,δ,hμ,hδ,fun θ => ?_⟩
  obtain ⟨h₁,h₂,_⟩ := h θ 0 0 (by intro x y; simp) small_zero
  simpa only [add_zero,mul_zero,sub_zero] using And.intro h₁ h₂

omit [NeZero L] [NeZero H] in
/-- On the canonical space, changing the chemical potential changes
no matrix element or eigenvalue. -/
theorem neutral_shift (θ : Twist) (μ ν : ℝ) (N : ℕ) :
    compress (chargeSpace L H N) (hard L H θ μ N) =
    compress (chargeSpace L H N) (hard L H θ ν N) := by
  apply LinearMap.ext
  intro ψ
  have hn := mem_sector.mp ψ.property
  change (chargeSpace L H N).orthogonalProjectionOnto (hard L H θ μ N ψ.val) =
    (chargeSpace L H N).orthogonalProjectionOnto (hard L H θ ν N ψ.val)
  rw [hard,hard,spin_fixed hn,spin_fixed hn]


end FCI.Bose
