module

public import FCI.FourScale

/-!
# Identity between the signed physical crossed cost and scaledC
-/

@[expose] public section
noncomputable section
open Finset Real
namespace FCI.Box
open Hol
open Cert (orders dim Index₂ triples centerMass Row Block Good unitScale fourScale)
open Cert (acc acc_left acc_right acc_congr scaledTerm scaledC rows triples_mem)

variable {L H : ℕ} (t : Deformation) (v : Space L H)

def matrixCost (d : ℕ) := ∑ h ∈ range (dim d), ∑ g ∈ range (dim d),
    fourScale d * (scaledC rows d h g:ℝ) * relGram t v d h g

variable [NeZero L] [NeZero H]

theorem block_matrix {r : Row} (hr : Good r) {b c : Block}
    (hb : b ∈ r.blocks) (hc : c ∈ r.blocks) :
    unitScale r.t * crossed t v r.t b c =
      ∑ l ∈ triples 26, fourScale l.1 * (scaledTerm l.1 l.2.1 l.2.2 r.t b c:ℝ) *
        relGram t v l.1 l.2.1 l.2.2 := by
  let T := r.t+b.i+c.i
  have ht : T ≤ 26 := by
    unfold T
    have := hr.bound; have := hr.sizes _ hb; have := hr.sizes _ hc; omega
  have hi : triples T ⊆ triples 26 := by
    intro l hl
    rw [triples_mem] at hl ⊢
    exact ⟨hl.1.trans ht,hl.2⟩
  rw [crossed_eq t v hr hb hc (T := T) rfl,mul_sum,← sum_subset hi]
  · refine sum_congr rfl fun l hl => ?_
    rw [Cert.scaledTerm_eq ht (triples_mem.mp hl).1 _ _ _ _ _ rfl]
    ring
  · intro l hl hn
    have he : ¬l.1 ≤ T := fun h => hn (triples_mem.mpr ⟨h,(triples_mem.mp hl).2⟩)
    unfold T at he
    simp only [scaledTerm,ite_eq_right he,Int.cast_zero,mul_zero,zero_mul]

theorem row_matrix {r : Row} (hr : Good r) :
    unitScale r.t * rowCross t v r =
      ∑ l ∈ triples 26, fourScale l.1 * acc r.blocks (fun b => acc r.blocks fun c =>
          (scaledTerm l.1 l.2.1 l.2.2 r.t b c:ℝ)) *
        relGram t v l.1 l.2.1 l.2.2 := by
  rw [rowCross,acc_left]
  simp only [acc,mul_sum,sum_mul]
  rw [sum_comm (s := triples 26)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := triples 26)]
  exact sum_congr rfl fun j _ => block_matrix t v hr (r.blocks.get_mem i) (r.blocks.get_mem j)

theorem crossCost_eq :
    crossCost t v = ∑ d ∈ range 27, matrixCost t v d := by
  trans ∑ l ∈ triples 26, fourScale l.1 * (scaledC rows l.1 l.2.1 l.2.2:ℝ) *
      relGram t v l.1 l.2.1 l.2.2
  · simp only [Cert.scaledC_acc,crossCost,acc,mul_sum,sum_mul]
    rw [sum_comm (s := triples 26)]
    refine sum_congr rfl fun i _ => ?_
    simpa only [acc,mul_sum,sum_mul] using row_matrix t v (Cert.good (rows.get_mem i))
  rw [Cert.triples_sum]
  rfl

end FCI.Box
