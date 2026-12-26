module

public import FCI.DistalSum

/-!
# Local truncations of a finite generator
-/

@[expose] public section
noncomputable section
open Finset Real
namespace FCI.Cooling

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {I α : Type*} [Fintype I] [Fintype α] [DecidableEq α]

def withinOp (K : I → Obs X) (S : I → Finset α) (u : Finset α) :=
  ∑ i ∈ withinSet S u, K i

structure LocalDynamics (G : Obs X) (K : I → Obs X) (S : I → Finset α) : Prop where
  total : G = ∑ i, K i
  comm : ∀ i j, Disjoint (S i) (S j) → Commute (K i) (K j)
  contract : ∀ u, Contractive (withinOp K S u)

namespace LocalDynamics
variable {G : Obs X} {K : I → Obs X} {S : I → Finset α}

theorem split (h : LocalDynamics G K S) (u : Finset α) :
    G - withinOp K S uᶜ = ∑ j ∈ touching S u, K j := by
  rw [h.total,← disjoint_sum S u K,withinOp,add_sub_cancel_left]

theorem full (h : LocalDynamics G K S) : Contractive G := by
  have he := h.contract univ
  rw [h.total]
  simpa [withinOp,withinSet] using he

theorem system (h : LocalDynamics G K S) :
    Network G K (fun i => withinOp K S (S i)ᶜ) (fun i => touching S (S i)) := by
  refine ⟨h.full,fun i => h.contract _,fun i => h.split _,fun i => ?_⟩
  rw [withinOp,inside_compl]
  apply Commute.sum_right
  intro j hj
  exact h.comm i j (mem_filter.mp hj).2.symm

end LocalDynamics
end FCI.Cooling
