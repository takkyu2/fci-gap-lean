module

public import FCI.PulseExpand
public import FCI.LocalDynamics

/-!
# Partial sums in a region generate contraction semigroups
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Cooling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem dissipator_zero_left (B : Obs E) : dissipator 0 B = 0 := by
  apply ContinuousLinearMap.ext
  intro X
  simp [dissipator_apply]

theorem dissipator_zero_right (A : Obs E) : dissipator A 0 = 0 := by
  apply ContinuousLinearMap.ext
  intro X
  simp [dissipator_apply]

namespace Pieces
variable {p : Pulse E} {α : Type*} [DecidableEq α]
  (b : Pieces p) (S : ∀ i, b.J i → Finset α)

def region (u : b.Index) := S u.1 u.2.1 ∪ S u.1 u.2.2

def part (V : Finset α) (i : p.I) (j : b.J i) :=
  if S i j ⊆ V then b.op i j else 0

def restricted (V : Finset α) : Pulse E where
  I := p.I
  finite := p.finite
  a := p.a
  pos := p.pos
  op i := ∑ j, b.part S V i j

theorem truncation (V : Finset α) :
    withinOp b.increment (b.region S) V = (b.restricted S V).gen := by
  rw [withinOp,withinSet,sum_filter,Pulse.expand]
  change (∑ u : b.Index, if b.region S u ⊆ V then b.increment u else 0) =
    ∑ i, (p.a i:ℂ) • dissipator (∑ j, b.part S V i j) (∑ j, b.part S V i j)
  simp only [Index,Fintype.sum_sigma,Fintype.sum_prod_type,dissipator_sum,smul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  by_cases hj : S i j ⊆ V <;> by_cases hk : S i k ⊆ V <;>
    simp [region,union_subset_iff,increment,part,hj,hk,dissipator_zero_left,dissipator_zero_right]
  apply ContinuousLinearMap.ext
  intro Y
  rw [smul_apply,smul_apply,Complex.coe_smul]

theorem contract (V : Finset α) : Contractive (withinOp b.increment (b.region S) V) := by
  rw [truncation]
  exact Pulse.contractive _

end Pieces
end FCI.Cooling
