module

public import FCI.Fock

/-!
# Hard-core bosons with one spin at each physical orbital
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem lower_at (i : ι) (ψ : State ι) (s : Finset ι) :
    lower i ψ s = if i ∈ s then 0 else ψ (insert i s) := rfl

theorem raise_at (i : ι) (ψ : State ι) (s : Finset ι) :
    raise i ψ s = if i ∈ s then ψ (s.erase i) else 0 := rfl

theorem lower_inner (i : ι) (ψ φ : State ι) :
    ⟪lower i ψ, φ⟫_ℂ = ⟪ψ, raise i φ⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  apply Fintype.sum_equiv (Function.Involutive.toPerm _ (flip_flip i))
  intro s
  change ⟪lower i ψ s, φ s⟫_ℂ = ⟪ψ (flip i s), raise i φ (flip i s)⟫_ℂ
  by_cases hi : i ∈ s
  · simp [Fock.flip,hi,lower_at,raise_at]
  · simp [Fock.flip,hi,lower_at,raise_at,erase_insert hi]

theorem lower_lower (i j : ι) (ψ : State ι) :
    lower i (lower j ψ) = lower j (lower i ψ) := by
  apply PiLp.ext
  intro s
  by_cases hij : i = j
  · rw [hij]
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
    simp [lower_at,hij,Ne.symm hij,hi,hj,insert_comm j i]

theorem lower_sq (i : ι) (ψ : State ι) : lower i (lower i ψ) = 0 := by
  ext s
  simp [lower_at]

theorem raise_lower (i : ι) (ψ : State ι) : raise i (lower i ψ) = occ i ψ := by
  apply PiLp.ext
  intro s
  rw [raise_at,occ_at]
  split
  · rename_i hi
    simp [lower_at,insert_erase hi]
  rfl

theorem lower_raise (i : ι) (ψ : State ι) : lower i (raise i ψ) = ψ - occ i ψ := by
  apply PiLp.ext
  intro s
  rw [lower_at,PiLp.sub_apply,occ_at]
  split
  · simp
  rename_i hi
  simp [raise_at,erase_insert hi]

theorem lower_raise_ne {i j : ι} (hij : i ≠ j) (ψ : State ι) :
    lower i (raise j ψ) = raise j (lower i ψ) := by
  apply PiLp.ext
  intro s
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
    simp [lower_at,raise_at,hij,Ne.symm hij,hi,hj,erase_insert_of_ne hij]

end FCI.Bose
