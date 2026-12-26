module

public import FCI.Bose.Canonical.Crossed

/-!
# Summing the raw row labels in degrees zero through seventeen
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Twist} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Twist) (v : Full L H K)
open Cert (Good Row Block acc acc_congr acc_left acc_right unitScale)
open EvenCert (triples rotation vector scaledTerm scaledC rows triples_mem)
open Cert (K₄ mix fourScale)

def crossCost := acc rows fun r => unitScale r.t * rowCross t v r

variable [NeZero L] [NeZero H]

theorem block_matrix {r : Row} (hr' : r ∈ rows) {b c : Block}
    (hb : b ∈ r.blocks) (hc : c ∈ r.blocks) :
    unitScale r.t * crossed t v r.t b c =
      ∑ l ∈ triples 17, fourScale l.1 * (scaledTerm l.1 l.2.1 l.2.2 r.t b c:ℝ) *
        relGram t v l.1 l.2.1 l.2.2 := by
  let T := r.t+b.i+c.i
  have hr := EvenCert.good hr'
  have ht : T ≤ 17 := by
    unfold T
    have := (EvenCert.bounds hr').1
    have := ((EvenCert.bounds hr').2.2 b hb).1
    have := ((EvenCert.bounds hr').2.2 c hc).1
    omega
  have hi : triples T ⊆ triples 17 := by
    intro l hl
    rw [triples_mem] at hl ⊢
    exact ⟨hl.1.trans ht,hl.2⟩
  rw [crossed_eq t v hr hb hc (T := T) rfl,mul_sum,← sum_subset hi]
  · refine sum_congr rfl fun l hl => ?_
    rw [EvenCert.scaledTerm_eq (show T ≤ 26 by omega) (triples_mem.mp hl).1 _ _ _ _ _ rfl]
    ring
  · intro l hl hn
    have he : ¬l.1 ≤ T := fun h => hn (triples_mem.mpr ⟨h,(triples_mem.mp hl).2⟩)
    unfold T at he
    simp only [scaledTerm,ite_eq_right he,Int.cast_zero,mul_zero,zero_mul]

theorem row_matrix {r : Row} (hr' : r ∈ rows) :
    unitScale r.t * rowCross t v r =
      ∑ l ∈ triples 17, fourScale l.1 * acc r.blocks (fun b => acc r.blocks fun c =>
          (scaledTerm l.1 l.2.1 l.2.2 r.t b c:ℝ)) *
        relGram t v l.1 l.2.1 l.2.2 := by
  rw [rowCross,acc_left]
  simp only [acc,mul_sum,sum_mul]
  rw [sum_comm (s := triples 17)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := triples 17)]
  exact sum_congr rfl fun j _ => block_matrix t v hr' (r.blocks.get_mem i) (r.blocks.get_mem j)

theorem crossCost_eq :
    crossCost t v = ∑ d ∈ range 18, matrixCost t v d := by
  trans ∑ l ∈ triples 17, fourScale l.1 * (scaledC rows l.1 l.2.1 l.2.2:ℝ) *
      relGram t v l.1 l.2.1 l.2.2
  · simp only [EvenCert.scaledC_acc,crossCost,acc,mul_sum,sum_mul]
    rw [sum_comm (s := triples 17)]
    refine sum_congr rfl fun i _ => ?_
    simpa only [acc,mul_sum,sum_mul] using row_matrix t v (rows.get_mem i)
  rw [EvenCert.triples_sum]
  rfl

end FCI.Bose.Canonical
