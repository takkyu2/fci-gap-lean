module

public import FCI.Bose.Chemical
public import FCI.Canonical

/-!
# Reading the three lowest eigenvalues in both ensembles
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock
open Level
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {A B : Module.End ℂ E} {ε δ : ℝ}

theorem cluster_of_bounds (ha : A.IsSymmetric) (hd : 2 < finrank ℂ E)
    {W : Submodule ℂ E} (hr : finrank ℂ W = 2)
    (hp : ∀ v, -ε * ‖v‖^2 ≤ form A v)
    (hg : ∀ v ∈ W, form A v ≤ ε * ‖v‖^2)
    (ho : ∀ v ∈ Wᗮ, (δ+ε)*‖v‖^2 ≤ form A v) : PairCluster A ε δ := by
  let e := fun i : Fin (finrank ℂ E) => ha.eigenvalues rfl i.rev
  have hm : Monotone e := fun _ _ h => ha.eigenvalues_antitone rfl (Fin.rev_le_rev.mpr h)
  have h₂ : e ⟨1,by omega⟩ ≤ ε :=
    upper ha rfl _ (W := W) (by simp [hr]) hg
  have h₃ : δ+ε ≤ e ⟨2,hd⟩ :=
    Level.lower ha rfl _ (W := W) (by simp [hr]) ho
  refine ⟨ha,hd,?_,hm ?_,h₂,?_⟩
  · apply Level.lower ha rfl _ (W := ⊥) (by simp)
    exact fun v _ => hp v
  · exact show (0:ℕ) ≤ 1 by decide
  · exact le_sub_iff_add_le.mpr ((add_le_add le_rfl h₂).trans h₃)

theorem perturbed (ha : A.IsSymmetric) (hd : 2 < finrank ℂ E)
    {W : Submodule ℂ E} (hr : finrank ℂ W = 2)
    (hp : ∀ v, 0 ≤ form A v) (hg : ∀ v ∈ W, A v = 0)
    (ho : ∀ v ∈ Wᗮ, δ*‖v‖^2 ≤ form A v)
    (hb : B.IsSymmetric) (hs : Small B ε) : PairCluster (A+B) ε (δ-2*ε) := by
  apply cluster_of_bounds (ha.add hb) hd hr
  · intro v
    rw [form_add,neg_mul]
    exact (abs_le.mp (hs v)).1.trans (le_add_of_nonneg_left (hp v))
  · intro v hv
    rw [form_add,form,hg v hv,inner_zero_right,Complex.zero_re,zero_add]
    exact (abs_le.mp (hs v)).2
  · intro v hv
    rw [form_add]
    linarith [ho v hv,(abs_le.mp (hs v)).1]

theorem unperturbed (ha : A.IsSymmetric) (hd : 2 < finrank ℂ E)
    {W : Submodule ℂ E} (hr : finrank ℂ W = 2)
    (hp : ∀ v, 0 ≤ form A v) (hg : ∀ v ∈ W, A v = 0)
    (ho : ∀ v ∈ Wᗮ, δ*‖v‖^2 ≤ form A v) : PairCluster A 0 δ := by
  have h0 : (0 : Module.End ℂ E).IsSymmetric := by intro x y; simp
  simpa using perturbed ha hd hr hp hg ho h0 small_zero

theorem subspace_cluster (ha : A.IsSymmetric)
    {V W : Submodule ℂ E} (hVW : V ≤ W) (hd : 2 < finrank ℂ W)
    (hr : finrank ℂ V = 2)
    (hp : ∀ v ∈ W, 0 ≤ form A v) (hg : ∀ v ∈ V, A v = 0)
    (ho : ∀ v ∈ Vᗮ, v ∈ W → δ*‖v‖^2 ≤ form A v)
    (hb : B.IsSymmetric) (hs : Small B ε) :
    PairCluster (compress W (A+B)) ε (δ-2*ε) := by
  let U := LinearMap.range (Submodule.inclusion hVW)
  have hu : finrank ℂ U = 2 :=
    (LinearMap.finrank_range_of_inj (Submodule.inclusion_injective hVW)).trans hr
  have ha' : compress W (A+B) = compress W A + compress W B := by
    apply LinearMap.ext
    intro v
    exact map_add W.orthogonalProjectionOnto (A v.val) (B v.val)
  rw [ha']
  apply perturbed (compress_symm W ha) hd hu _ _ _ (compress_symm W hb) (compress_small W hs)
  · intro v
    rw [form_compress]
    exact hp _ v.property
  · rintro v ⟨x,rfl⟩
    change W.orthogonalProjectionOnto (A x.val) = 0
    rw [hg _ x.property,map_zero]
  · intro v hv
    have hv' : v.val ∈ Vᗮ := by
      rw [Submodule.mem_orthogonal]
      intro z hz
      let y := (⟨z,hz⟩ : V)
      exact (U.mem_orthogonal v).mp hv _ ⟨y,rfl⟩
    rw [form_compress]
    exact ho _ hv' v.property

end FCI.Bose
