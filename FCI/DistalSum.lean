module

public import FCI.Network

/-!
# Incidence bounds for sums of local generators
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Cooling

variable {I α : Type*} [Fintype I] [Fintype α] [DecidableEq α]

def touching (S : I → Finset α) (u : Finset α) := univ.filter fun i => ¬ Disjoint (S i) u
def withinSet (S : I → Finset α) (u : Finset α) := univ.filter fun i => S i ⊆ u
def around (S : I → Finset α) (x : α) := univ.filter fun i => x ∈ S i

theorem inside_compl (S : I → Finset α) (u : Finset α) :
    withinSet S uᶜ = univ.filter (fun i => Disjoint (S i) u) := by
  ext i
  simp [withinSet,Finset.disjoint_left,subset_iff]

theorem disjoint_sum {M : Type*} [AddCommMonoid M] (S : I → Finset α) (u : Finset α)
    (f : I → M) : ∑ i ∈ withinSet S uᶜ, f i + ∑ i ∈ touching S u, f i = ∑ i, f i := by
  rw [inside_compl,touching]
  exact sum_filter_add_sum_filter_not _ _ _

omit [Fintype α] in
theorem incidence {S : I → Finset α} {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (u : Finset α) :
    ∑ i ∈ touching S u, w i ≤ ∑ y ∈ u, ∑ i ∈ around S y, w i := by
  classical
  simp only [touching,around,sum_filter]
  rw [sum_comm (s := u)]
  refine sum_le_sum fun i _ => ?_
  have hn (x : α) (_ : x ∈ u) : 0 ≤ if x ∈ S i then w i else 0 := by
    split
    · exact hw i
    · exact le_rfl
  split
  next h =>
    obtain ⟨x,hx,hu⟩ := not_disjoint_iff.mp h
    simpa only [ite_eq_left hx] using single_le_sum hn hu
  next => exact sum_nonneg hn

end FCI.Cooling
