module

public import FCI.MarginScale

/-!
# Uniform slack for the winding remainder

A sufficiently small constant times every squared three-body row can be
absorbed simultaneously in the strictly positive integer margins.
-/

@[expose] public section
noncomputable section
open Finset Real Filter Topology
namespace FCI.Cert
open Box Hol

def active (z : ℕ) := z ≤ 17 ∧ z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 3

theorem margin_pos {z : ℕ} (hz : active z) : threePrice z 0 < signedCoeff z := by
  obtain ⟨hu,h0,h1,h3⟩ := hz
  have hl : 1 ≤ z := by omega
  have hm := three_margins z (by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega)
  have hp : (0:ℤ) < threeDen := by decide
  have he : (0:ℝ) < (margin rows z:ℝ) := by
    have h : (0:ℤ) < margin rows z := by omega
    exact_mod_cast h
  rw [margin_eq hl hu] at he
  exact sub_pos.mp (pos_of_mul_pos_right he threeDen_pos.le)

theorem threePrice_cont (z : ℕ) : Continuous (threePrice z) := by
  unfold threePrice
  refine acc_cont (f := fun r => rowPrice r z) fun r _ => ?_
  unfold rowPrice
  refine acc_cont (f := fun b => blockPrice r b z) fun b _ => ?_
  unfold blockPrice
  by_cases h : z ≤ r.t+b.i <;> simp only [h,ite_true,ite_false] <;> fun_prop

def Fits (ε : ℝ) := ∀ z, active z → threePrice z ε ≤ signedCoeff z

theorem slack : ∃ ε : ℝ, 0 < ε ∧ Fits ε := by
  have ht : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ z ∈ range 18, active z → threePrice z ε ≤ signedCoeff z := by
    rw [eventually_all_finset]
    intro z _
    by_cases hz : active z
    · filter_upwards [(threePrice_cont z).continuousAt.eventually
        (gt_mem_nhds (margin_pos hz))] with ε he
      exact fun _ => (show threePrice z ε < signedCoeff z from he).le
    · exact Eventually.of_forall fun _ h => False.elim (hz h)
  obtain ⟨ε,hε,he⟩ := (eventually_mem_nhdsWithin.and
    (ht.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0)))).exists
  exact ⟨ε,hε,fun z hz => he z (mem_range.mpr (Nat.lt_succ_of_le hz.1)) hz⟩

variable {L H m : ℕ} (t : Deformation) (v : Space L H)

theorem Fits.three [NeZero L] [NeZero H] {ε : ℝ} (h : Fits ε) (hl : m ≤ L) (hh : m ≤ H) :
    ∑ z ∈ range 18, threePrice z ε * threeMass t v z ≤
      singleCost t v + 301/65536 * ((1+windingError m 0 0)*Box.mContact t v) := by
  refine le_trans (sum_le_sum fun z hz => ?_) (exchange_tail t v hl hh)
  by_cases ha : active z
  · exact mul_le_mul_of_nonneg_right (h z ha) (threeMass_nn t v z)
  · have := mem_range.mp hz
    unfold active at ha
    rw [threeMass_absent t v z (by omega),mul_zero,mul_zero]

end FCI.Cert
