module

public import FCI.Monomial
public import FCI.FullCAR
public import Mathlib.Logic.Equiv.Fintype

/-!
# Separating a finite family of fermionic modes by a signed permutation
-/

@[expose] public section
noncomputable section
open Finset
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Fock

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def remaining (f : ι ↪ κ) := {t : Finset κ // ∀ i, f i ∉ t}
noncomputable instance (f : ι ↪ κ) : Fintype (remaining f) := by
  unfold remaining
  infer_instance

namespace remaining
variable (f : ι ↪ κ)

def merge (t : remaining f) (s : Finset ι) := s.map f ∪ t.val

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
@[simp] theorem mem_merge (t : remaining f) (s : Finset ι) (i : ι) :
    f i ∈ merge f t s ↔ i ∈ s := by simp [merge,t.property]

omit [DecidableEq ι] [Fintype κ] in
theorem split_equiv : Function.Bijective (fun u : remaining f × Finset ι => merge f u.1 u.2) := by
  constructor
  · rintro ⟨t,s⟩ ⟨t',s'⟩ he
    change merge f t s = merge f t' s' at he
    have hs : s = s' := by
      ext i
      rw [← mem_merge f t s i,he,mem_merge]
    subst s'
    have ht : t = t' := by
      apply Subtype.ext
      ext k
      by_cases hk : k ∈ s.map f
      · obtain ⟨i,_,rfl⟩ := mem_map.mp hk
        simp [t.property,t'.property]
      have hv := congrArg (fun w => k ∈ w) he
      simpa [merge,hk] using hv
    rw [ht]
  · intro w
    let t : remaining f := ⟨w \ univ.map f,fun i hi => (mem_sdiff.mp hi).2 ((mem_map' f).mpr (mem_univ _))⟩
    let s := univ.filter fun i => f i ∈ w
    refine ⟨(t,s),?_⟩
    change s.map f ∪ (w \ univ.map f) = w
    ext k
    by_cases hk : k ∈ univ.map f
    · obtain ⟨i,_,rfl⟩ := mem_map.mp hk
      simp [s]
    · have : k ∉ s.map f := fun he => hk (map_subset_map.mpr (subset_univ _) he)
      simp [this,hk]

def part (t : remaining f) : State κ →ₗ[ℂ] State ι where
  toFun v := WithLp.toLp 2 fun s => v (merge f t s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem part_at (t : remaining f) (v : State κ) (s : Finset ι) :
    part f t v s = v (merge f t s) := rfl

theorem part_norm (v : State κ) : ∑ t, ‖part f t v‖^2 = ‖v‖^2 := by
  let e := Equiv.ofBijective _ (split_equiv f)
  simp only [PiLp.norm_sq_eq_of_L2,part_at]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun _ => rfl

variable (hf : ∀ i, key (f i) = key i)
include hf

omit [DecidableEq ι] in
theorem part_phase (t : remaining f) (s : Finset ι) (i : ι) :
    phase (f i) (merge f t s) = phase i s := by
  have h (j : κ) (hj : j ∈ t.val) : ¬key j < key i := by
    intro he
    let a : Fin (Fintype.card ι) := ⟨key j,he.trans (Fin.isLt ((Fintype.equivFin ι) i))⟩
    let k := (Fintype.equivFin ι).symm a
    have hk : key k = key j := by simp [key,k,a]
    exact t.property k (by rwa [key_inj ((hf k).trans hk)])
  have ht : t.val.filter (key · < key i) = ∅ := filter_eq_empty_iff.mpr h
  unfold phase merge
  rw [hf,filter_union,ht,union_empty,filter_map,card_map]
  simp only [Function.comp_def,hf]

theorem part_ann (t : remaining f) (v : State κ) (i : ι) :
    part f t (ann (f i) v) = ann i (part f t v) := by
  apply PiLp.ext
  intro s
  rw [part_at,ann_at,ann_at,part_phase f hf,part_at]
  have he : merge f t (insert i s) = insert (f i) (merge f t s) := by simp [merge]
  simp only [mem_merge,he]

theorem part_create (t : remaining f) (v : State κ) (i : ι) :
    part f t (create (f i) v) = create i (part f t v) := by
  apply PiLp.ext
  intro s
  rw [part_at,create_at,create_at,part_phase f hf,part_at]
  have he : merge f t (s.erase i) = (merge f t s).erase (f i) := by
    unfold merge
    rw [map_erase]
    ext j
    by_cases he : j = f i <;> simp [he,t.property]
  simp only [mem_merge,he]

end remaining

structure Fibres (f : ι ↪ κ) where
  J : Type
  [finite : Fintype J]
  read : J → State κ →ₗ[ℂ] State ι
  inner : ∀ v w, ∑ t, ⟪read t v,read t w⟫_ℂ = ⟪v,w⟫_ℂ
  lower : ∀ t i v, read t (ann (f i) v) = ann i (read t v)
  raise : ∀ t i v, read t (create (f i) v) = create i (read t v)

attribute [instance] Fibres.finite

theorem fibres (f : ι ↪ κ) : Nonempty (Fibres f) := by
  let g := ((Fintype.equivFin ι).toEmbedding.trans
    (Fin.castLEEmb (Fintype.card_le_of_embedding f))).trans (Fintype.equivFin κ).symm.toEmbedding
  have hg (i) : key (g i) = key i := by simp [key,g]
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair g f g.injective f.injective
  obtain ⟨T,ht,ha⟩ := implement σ
  let U : State κ →ₗᵢ[ℂ] State κ := ⟨T,ht⟩
  have hu : Function.Surjective T := LinearMap.injective_iff_surjective.mp U.injective
  have hi (v w) : ⟪T v,T w⟫_ℂ = ⟪v,w⟫_ℂ := U.inner_map_map v w
  have hc (i) (v : State κ) : create i (T v) = T (create (σ i) v) := by
    apply ext_inner_left ℂ
    intro w
    obtain ⟨w,rfl⟩ := hu w
    rw [← ann_inner,ha,hi,hi,ann_inner]
  refine ⟨⟨remaining g,fun t => (remaining.part g t).comp T,?_,?_,?_⟩⟩
  · intro v w
    rw [← hi v w]
    simp only [LinearMap.comp_apply,PiLp.inner_apply,remaining.part_at]
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (Equiv.ofBijective _ (remaining.split_equiv g)) _ _ fun _ => rfl
  · intro t i v
    rw [LinearMap.comp_apply,LinearMap.comp_apply,← hσ,← ha,remaining.part_ann g hg]
  · intro t i v
    rw [LinearMap.comp_apply,LinearMap.comp_apply,← hσ,← hc,remaining.part_create g hg]

end FCI.Fock
