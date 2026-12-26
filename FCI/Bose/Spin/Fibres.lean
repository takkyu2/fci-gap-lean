module

public import FCI.Bose.Spin.Relative
public import FCI.Replace

/-!
# Unsigned restriction to the fibres of a hard-core subsystem
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Fock Cooling remaining
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem Body.unit (s t : Finset ι) : Body univ ((t.card:ℤ)-s.card) (matrixUnit s t) := by
  apply Bridge.global_body
  intro v
  apply PiLp.ext
  intro u
  by_cases hu : u = s
  · subst u
    simp [unit_at,charge_at]
    ring
  simp [unit_at,charge_at,hu]

section
variable (f : ι ↪ κ)
theorem part_ann (t : remaining f) (v : State κ) (i : ι) :
    part f t (Bose.lower (f i) v) = Bose.lower i (part f t v) := by
  apply PiLp.ext
  intro s
  rw [part_at,lower_at,lower_at,part_at]
  have he : merge f t (insert i s) = insert (f i) (merge f t s) := by simp [merge]
  simp only [mem_merge,he]

theorem part_create (t : remaining f) (v : State κ) (i : ι) :
    part f t (Bose.raise (f i) v) = Bose.raise i (part f t v) := by
  apply PiLp.ext
  intro s
  rw [part_at,raise_at,raise_at,part_at]
  have he : merge f t (s.erase i) = (merge f t s).erase (f i) := by
    unfold merge
    rw [map_erase]
    ext j
    by_cases he : j = f i <;> simp [he,t.property]
  simp only [mem_merge,he]

end

structure Fibres (f : ι ↪ κ) where
  J : Type
  [finite : Fintype J]
  read : J → State κ →ₗ[ℂ] State ι
  inner : ∀ v w, ∑ t, ⟪read t v,read t w⟫_ℂ = ⟪v,w⟫_ℂ
  lower : ∀ t i v, read t (Bose.lower (f i) v) = Bose.lower i (read t v)
  raise : ∀ t i v, read t (Bose.raise (f i) v) = Bose.raise i (read t v)

attribute [instance] Fibres.finite

theorem fibres (f : ι ↪ κ) : Nonempty (Fibres f) := by
  refine ⟨⟨remaining f,part f,?_,fun t i v => part_ann f t v i,fun t i v => part_create f t v i⟩⟩
  intro v w
  simp only [PiLp.inner_apply,part_at]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.ofBijective _ (split_equiv f)) _ _ fun _ => rfl

end FCI.Bose.Spin
