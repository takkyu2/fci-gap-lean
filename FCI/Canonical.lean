module

public import FCI.ParentGap
public import FCI.Cluster

/-!
# The canonical space is a physical charge sector

Compression to a charge sector is exact for charge-preserving maps.
There is no compression of the physical Hamiltonian to a one-body band.
-/

@[expose] public section
noncomputable section
open Module Finset
open scoped InnerProductSpace
namespace FCI.Level

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {A B : Module.End ℂ E} {ε δ : ℝ}

theorem form_compress (W : Submodule ℂ E) (A : Module.End ℂ E) (v : W) :
    form (compress W A) v = form A v.val := by
  exact congrArg Complex.re (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left v (A v.val))

theorem compress_symm (W : Submodule ℂ E) (ha : A.IsSymmetric) :
    (compress W A).IsSymmetric := by
  intro v w
  exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right w (A v.val)).trans
    ((ha _ _).trans (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left v (A w.val)).symm)

theorem compress_small (W : Submodule ℂ E) (hs : Small B ε) : Small (compress W B) ε := by
  intro v
  rw [form_compress]
  exact hs v.val

theorem compress_apply {W : Submodule ℂ E} (h : ∀ v ∈ W, A v ∈ W) (v : W) :
    (compress W A v).val = A v.val := by
  let w := (⟨A v.val,h _ v.property⟩ : W)
  exact congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self w)

theorem subspace_cluster (ha : A.IsSymmetric)
    {V W : Submodule ℂ E} (hVW : V ≤ W) (hd : 3 < finrank ℂ W)
    (hr : finrank ℂ V = 3)
    (hp : ∀ v ∈ W, 0 ≤ form A v) (hg : ∀ v ∈ V, A v = 0)
    (ho : ∀ v ∈ Vᗮ, v ∈ W → δ*‖v‖^2 ≤ form A v)
    (hb : B.IsSymmetric) (hs : Small B ε) :
    Cluster (compress W (A+B)) ε (δ-2*ε) := by
  let U := LinearMap.range (Submodule.inclusion hVW)
  have hu : finrank ℂ U = 3 :=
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

end FCI.Level

namespace FCI.Fock

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem mem_sector {N : ℕ} {v : State ι} : v ∈ sectorSpace ι N ↔ Sector N v := by
  rw [sectorSpace,LinearMap.mem_ker,Box.charge_iff]

theorem sector_dimension (N : ℕ) (hn : 3 ≤ N) (hc : N+1 ≤ Fintype.card ι) :
    3 < finrank ℂ (sectorSpace ι N) := by
  let S := powersetCard N (univ : Finset ι)
  have hm (s : S) : EuclideanSpace.single s.val (1:ℂ) ∈ sectorSpace ι N := by
    rw [mem_sector]
    intro t ht
    by_cases h : t = s.val
    · exact h.symm ▸ (mem_powersetCard.mp s.property).2
    · exact False.elim (ht (by simp [EuclideanSpace.single,h]))
  let b := fun s : S => (⟨_,hm s⟩ : sectorSpace ι N)
  have ho : Orthonormal ℂ b := by
    rw [orthonormal_iff_ite]
    intro i j
    exact (orthonormal_iff_ite.mp
      ((EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Finset ι)).comp
        (fun k : S => k.val) (fun _ _ h => Subtype.ext h))) i j
  have hf := ho.linearIndependent.fintype_card_le_finrank
  rw [Fintype.card_coe] at hf
  unfold S at hf
  rw [card_powersetCard,card_univ] at hf
  have he := Nat.choose_le_choose N hc
  rw [Nat.choose_succ_self_right] at he
  omega

theorem Conserves.sector {A : Op ι} (h : Conserves A) (N : ℕ) :
    ∀ v ∈ sectorSpace ι N, A v ∈ sectorSpace ι N := by
  intro v hv
  have hh := (mem_sector.mp hv).charge_eq
  rw [sectorSpace,LinearMap.mem_ker,LinearMap.sub_apply,h,hh,map_smul,LinearMap.smul_apply,
    LinearMap.id_apply,sub_self]

theorem Conserves.add {A B : Op ι} (ha : Conserves A) (hb : Conserves B) :
    Conserves (A+B) := fun v => by rw [LinearMap.add_apply,map_add,ha,hb,LinearMap.add_apply]

theorem charge_sum (v : State ι) :
    charge ι v = ∑ n ∈ range (Fintype.card ι + 1), (n:ℂ) • mask (· = n) v := by
  apply PiLp.ext
  intro s
  conv_rhs => rw [← observe_at]
  rw [charge_at,map_sum,sum_eq_single s.card]
  · simp [mask_at]
  · intro n _ hn
    simp [mask_at,Ne.symm hn]
  · intro he
    exact False.elim (he (mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _))))

theorem physical_conserves {X : Type} [Fintype X] [DecidableEq X] (h : Hopping X) (μ : ℝ)
    (N : ℕ) : Conserves (physical h μ N) := by
  intro v
  rw [charge_sum,charge_sum]
  simp only [map_sum,map_smul,mask_physical]

end FCI.Fock
