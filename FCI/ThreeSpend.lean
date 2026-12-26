module

public import FCI.RowMix

/-!
# Summed three-body contribution including the Gram-matrix remainder
-/

@[expose] public section
noncomputable section
open Finset Real
namespace FCI.Box
open Hol
open Cert (Good Row Block Fits acc acc_congr acc_left acc_right unitScale)

variable {L H m : ℕ} (t : Deformation) (v : Space L H) (ε : ℝ)

def blockSpend (r : Row) (b : Block) :=
  pairWeight * (2 * r.ell * ip (blockCloud t v r.t b) (threeColumn t v (r.t+b.i) r.t)
    + ((b.i.factorial:ℝ)⁻¹+ε) * ‖blockCloud t v r.t b‖^2)

def threeSpend := acc Cert.rows fun r =>
  unitScale r.t * acc r.blocks (blockSpend t v ε r)

variable [NeZero L] [NeZero H]

theorem blockSpend_eq {r : Row} (hr : Good r) {b : Block} (hb : b ∈ r.blocks) :
    unitScale r.t * blockSpend t v ε r b =
      ∑ z ∈ range 18, Cert.blockPrice r b z ε * threeMass t v z := by
  have hu : r.t+b.i ≤ 17 := by have := hr.bound; have := hr.sizes b hb; omega
  rw [← sum_subset (range_mono (Nat.succ_le_succ hu)) (by
    intro z hz hn
    simp only [mem_range] at hn
    simp only [Cert.blockPrice,ite_eq_right (show ¬ z ≤ r.t+b.i by omega),zero_mul])]
  rw [blockSpend,mul_add pairWeight,mul_left_comm pairWeight,
    mix_three t v hr hb (Nat.le_add_right _ _),mul_left_comm pairWeight,norm_three t v hr hb]
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun z hz => ?_
  rw [Cert.blockPrice,ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hz))]
  ring

theorem threeSpend_eq :
    threeSpend t v ε = ∑ z ∈ range 18, Cert.threePrice z ε * threeMass t v z := by
  unfold threeSpend
  trans acc Cert.rows (fun r => acc r.blocks (fun b =>
    ∑ z ∈ range 18, Cert.blockPrice r b z ε * threeMass t v z))
  · refine acc_congr fun r hr => ?_
    rw [acc_left]
    exact acc_congr fun b hb => blockSpend_eq t v ε (Cert.good hr) hb
  simp only [acc,sum_comm (s := univ) (t := range 18),Cert.threePrice,Cert.rowPrice,sum_mul]

theorem threeSpend_bound (he : Cert.Fits ε) (hl : m ≤ L) (hh : m ≤ H) :
    threeSpend t v ε ≤
      singleCost t v + 301/65536 * ((1+windingError m 0 0)*mContact t v) := by
  rw [threeSpend_eq]
  exact he.three t v hl hh

end FCI.Box
