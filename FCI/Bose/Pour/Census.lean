module

public import FCI.Bose.Mode
public import FCI.CensusCost
public import FCI.GridGain

/-!
# A first derivative is charged only on occupied branches
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Pour
open Fock
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem lower_sq (i : ι) (ψ : State ι) : ‖Bose.lower i ψ‖^2 = ‖ann i ψ‖^2 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
    InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
    lower_inner,raise_lower,ann_inner]
  rfl

def order (i : ι) (s : Finset ι) := if i ∈ s then 2 else 1

def cost (i : ι) (f : ℂ → State ι) (z : ℂ) :=
  ‖f z‖^2 + ‖Bose.lower i (deriv f z)‖^2

theorem order_credit (i : ι) (f : ℂ → State ι) (c : ℂ) :
    Repair.credit (branch f) (order i) c = ‖f c‖^2 + ‖ann i (f c)‖^2 := by
  rw [← part_eq,PiLp.norm_sq_eq_of_L2,← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : i ∈ s <;> simp [part,order,h,branch,two_mul]

theorem order_expense (i : ι) {f : ℂ → State ι} (hf : Differentiable ℂ f) (z : ℂ) :
    Repair.expense (branch f) (order i) z = cost i f z := by
  rw [cost,lower_sq,← part_eq,PiLp.norm_sq_eq_of_L2,← sum_add_distrib]
  unfold Repair.expense
  simp_rw [branch_jet hf]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : i ∈ s <;>
    simp [order,h,part,sum_range_succ,branch,iteratedDeriv_one]

open Grid MeasureTheory
open _root_.FCI.Frame

variable {c : ℂ} {R B : ℝ}

theorem count (hr : 0 < R) (hb : 1 ≤ B) :
    ∃ K ≥ (0:ℝ), ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (y : Site → ι)
      (f : ℂ → State ι), Differentiable ℂ f →
      (∑ s ∈ disk c R, logWeight c R (Z s) * ‖ann (y s) (f c)‖^2) ≤
        (B - ∑ s ∈ disk c R, logWeight c R (Z s)) * ‖f c‖^2 +
          4 * exp (-(2*B)) * circleAverage (fun z => ‖f z‖^2) c R +
          K * ∑ s ∈ disk c R, cost (y s) f (Z s) := by
  have hz (s) (h : s ∈ disk c R) : Z s ∈ Metric.closedBall c |R| := by
    rw [Metric.mem_closedBall,dist_comm,abs_of_pos hr]
    exact mem_disk.mp h
  obtain ⟨K,hK,h⟩ := Repair.census hr hb Z_injective hz 2
  refine ⟨K,hK,fun {ι} _ _ y f hf => ?_⟩
  have hu := h (branch f) (fun s => order (y s)) (fun s => logWeight c R (Z s))
    (branch_diff hf) (by intros; unfold order; split <;> norm_num) (by intros; exact le_rfl)
  simp_rw [order_credit,branch_total,order_expense _ hf,mul_add] at hu
  rw [sum_add_distrib,← sum_mul] at hu
  linarith only [hu]

end FCI.Bose.Pour
