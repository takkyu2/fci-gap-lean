module

public import FCI.KernelCharge
public import FCI.Terminal

/-!
# Extending an observable bound on the hole sectors to the entire kernel

The reference sector itself is included with zero right hand side.
Only the tested observable needs to conserve charge.
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Box
open Fock Cooling

variable {L H n N : ℕ} {t : Twist} {v : Space L H} {A : EndC L H} {C : ℝ}

/-- Defect estimate for one observable, possibly a sum over local terms. -/
def DefectBound (t : Twist) (N : ℕ) (A : EndC L H) (C : ℝ) : Prop :=
  ∀ n ≤ N, ∀ v ∈ ground L H t n, |Cooling.val A v| ≤ C*(N-(n:ℝ))*‖v‖^2

theorem cost_bound (t : Twist) (L H N : ℕ) :
    DefectBound t N (costOp L H N) 1 := by
  intro n hn w hw
  have h : ZeroMode t n w := hw
  rw [costOp_val,signed_sector N h.sector,one_mul,abs_of_nonneg]
  exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hn)) (sq_nonneg _)

theorem signed_slices (N : ℕ) (v : Space L H) :
    signed N v = ∑ n ∈ range (Fintype.card (Orb (Cell L H))+1), signed N (slice n v) := by
  simpa only [debt_energy] using (debt_conserves L H N).energy_sum v

variable [NeZero L] [NeZero H]

theorem DefectBound.kernel (h : DefectBound t N A C) (hm : L*H = 3*N)
    (ha : Conserves A.toLinearMap) (hv : aux t v = 0) :
    |Cooling.val A v| ≤ C*signed N v := by
  change |energy A.toLinearMap v| ≤ _
  rw [ha.energy_sum,signed_slices,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
  have hn := ground_slice hv n
  by_cases he : slice n v = 0
  · rw [he,← debt_energy]
    simp [energy]
  rw [signed_sector N (slice_sector n v),← mul_assoc]
  exact h _ (ground_index hm hn he) _ hn

theorem signed_kernel (hm : L*H = 3*N) (hv : aux t v = 0) : 0 ≤ signed N v := by
  have h := (cost_bound t L H N).kernel hm (debt_conserves L H N) hv
  rw [one_mul] at h
  exact (abs_nonneg _).trans h

end FCI.Box
