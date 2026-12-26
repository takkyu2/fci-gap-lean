module

public import FCI.Bose.Canonical.Gaussian
public import FCI.Bose.Canonical.Forbidden

/-!
# All high relative angular momenta paid by a single spectator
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

open EvenCert
variable [NeZero L] [NeZero H]

theorem tail :
    ∑ n ∈ range 12, EvenCert.signedCoeff n * threeMass t v n ≤
      singleCost t v + EvenCert.tripleCost * third t v := by
  have ht := (singleCost_series t v).tendsto_sum_nat.add_const (EvenCert.tripleCost * third t v)
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop 12] with N hN
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left
    (third_lower t v N) price_three.1) _)
  rw [mul_sum,← sum_add_distrib]
  have hw (n : ℕ) : 0 ≤ w₃ n := by unfold w₃ EvenCert.t; norm_num
  refine (sum_le_sum (s := range 12) (fun n _ => le_add_of_nonneg_right
    (mul_nonneg price_three.1 (mul_nonneg (hw n) (threeMass_nn t v n))))).trans ?_
  apply sum_le_sum_of_subset_of_nonneg (range_mono hN)
  intro n _ hn
  rw [← mul_assoc,← add_mul]
  exact mul_nonneg (neg_le_iff_add_nonneg'.mp (tri_tail n (le_of_not_gt (mt mem_range.mpr hn))))
    (threeMass_nn ..)

theorem price_bound {ε : ℝ} (hf : Fits ε) :
    ∑ n ∈ range 12, EvenCert.threePrice n ε * threeMass t v n ≤
      singleCost t v + EvenCert.tripleCost * third t v := by
  refine le_trans ?_ (tail t v)
  apply sum_le_sum
  intro n hn
  by_cases he : n = 1
  · simp [he,threeMass_absent]
  exact mul_le_mul_of_nonneg_right (hf n ⟨Nat.le_of_lt_succ (mem_range.mp hn),he⟩)
    (threeMass_nn ..)

end FCI.Bose.Canonical
