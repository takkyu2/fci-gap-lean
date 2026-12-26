module

public import FCI.ExchangeSeries

/-!
# Discarding even terms and charging the complete odd tail
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Finset
namespace FCI.Box
open _root_.FCI.Frame Hol

variable {L H m : ℕ} (t : Deformation) (v : Space L H)

theorem threeMass_nn (n : ℕ) : 0 ≤ threeMass t v n :=
  mul_nonneg (by unfold pairWeight; positivity) (mass_nn (by norm_num) ..)

variable [NeZero L] [NeZero H]

theorem threeMass_le (hl : m ≤ L) (hh : m ≤ H) {n : ℕ} (hn : 8 ≤ n) :
    threeMass t v n ≤ ((n:ℝ)+1) * ((1+windingError m 0 0)*mContact t v) := by
  have hi := growth_three t v hl hh
  refine (mul_le_mul_of_nonneg_left (mass_upper (fThree_diff t v)
    (by norm_num : (0:ℝ) < 2/3) hi.1 hi.2 hn) (by unfold pairWeight; positivity :
      0 ≤ pairWeight)).trans ?_
  refine le_trans (b := (n:ℝ) * ((1+windingError m 0 0)*mContact t v)) (by
    unfold pairWeight mContact; exact le_of_eq (by ring)) ?_
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (mul_nonneg (add_nonneg zero_le_one (windingError_nn ..)) (mContact_nonneg ..))

omit [NeZero L] [NeZero H] in
theorem even_cost_nn (j : ℕ) :
    0 ≤ signedCoeff (2*j+18) * threeMass t v (2*j+18) := by
  refine mul_nonneg ?_ (threeMass_nn ..)
  rw [signedCoeff,show 2*j+18 = 2*(j+9) by omega,pow_mul]
  push_cast
  have h : 0 ≤ 3 * (2*((j:ℝ)+9)) - 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  positivity

theorem odd_cost_le (hl : m ≤ L) (hh : m ≤ H) (j : ℕ) :
    -(Tail.term 19 1 j * ((1+windingError m 0 0)*mContact t v)) ≤
      signedCoeff (2*j+1+18) * threeMass t v (2*j+1+18) := by
  let n := 19+2*j
  have hn : 8 ≤ n := by unfold n; omega
  have h₂ : (8:ℝ) ≤ n := by exact_mod_cast hn
  have ho : (-1/2:ℝ)^n = -1 / 2^n := by
    have h : (-1:ℝ)^n = -1 := by
      unfold n
      rw [pow_add,pow_mul]
      norm_num
    rw [div_pow,h]
  rw [show 2*j+1+18 = n by unfold n; omega,signedCoeff,ho]
  have hp : 0 ≤ 3*(n:ℝ)-1 := by linarith
  have hu := mul_le_mul_of_nonneg_left (threeMass_le t v hl hh hn)
    (by positivity : 0 ≤ (3/2:ℝ) * (3*n-1) / 2^n)
  change -(3/2 * (3*(n:ℝ)-1) * ((n:ℝ)+1)^1 / 2^n * _) ≤ _
  simp only [pow_one,div_eq_mul_inv] at hu ⊢
  linarith only [hu]

theorem exchange_tail (hl : m ≤ L) (hh : m ≤ H) :
    ∑ n ∈ range 18, signedCoeff n * threeMass t v n ≤
      singleCost t v + 301/65536 * ((1+windingError m 0 0)*mContact t v) := by
  let f := fun n => signedCoeff n * threeMass t v n
  let g := fun j => f (j+18)
  have hs : HasSum f (singleCost t v) := singleCost_series t v
  have hg : Summable g := (summable_nat_add_iff 18).mpr hs.summable
  have he : Summable (fun j => g (2*j)) := hg.comp_injective (fun i j hij => by omega)
  have ho : Summable (fun j => g (2*j+1)) := hg.comp_injective (fun i j hij => by omega)
  have hr : ∑' j, g (2*j) + ∑' j, g (2*j+1) = ∑' j, g j :=
    (HasSum.even_add_odd (f := g) he.hasSum ho.hasSum).tsum_eq.symm
  have hc : 0 ≤ ∑' j, g (2*j) := tsum_nonneg (even_cost_nn t v)
  have ha := hasSum_le (odd_cost_le t v hl hh)
    (Tail.odd19.mul_right ((1+windingError m 0 0)*mContact t v)).neg ho.hasSum
  have hu : ∑ n ∈ range 18, f n + ∑' j, g j = singleCost t v :=
    (hs.summable.sum_add_tsum_nat_add 18).trans hs.tsum_eq
  change ∑ n ∈ range 18, f n ≤ _
  linarith only [ha,hc,hr,hu]

end FCI.Box
