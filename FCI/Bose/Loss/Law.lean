module

public import FCI.Bose.Loss.Valve

/-!
# Trace preservation and monotonicity for all increasing onsite costs
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Loss
open Canonical Cap Hol
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : ℕ}
    {i j : ι} {v w : Ket ι K} {s u : Config ι K} {S T : Finset ι}
    {d e : ℤ} {A B : Act ι K} {a b : ℝ}

theorem valve_prob (ha : a ∈ Set.Icc (0:ℝ) 1) (i : ι) (l : Digit K) (v : Ket ι K)
    (s : Config ι K) : ‖valve i a l v s‖^2 =
      prob a ((s+stepAt i l) i).val l.val * ‖v (s+stepAt i l)‖^2 := by
  rw [valve,shift_at,norm_mul,mul_pow,amp_sq ha,step_eq]

theorem valve_law (ha : a ∈ Set.Icc (0:ℝ) 1) (i : ι) (l : Digit K) (v : Ket ι K) :
    ‖valve i a l v‖^2 = ∑ s, prob a (s i).val l.val * ‖v s‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Fintype.sum_equiv (Equiv.addRight (stepAt i l)) _ _ (valve_prob ha i l v)

theorem valve_total (ha : a ∈ Set.Icc (0:ℝ) 1) (i : ι) (v : Ket ι K) :
    ∑ l, ‖valve i a l v‖^2 = ‖v‖^2 := by
  simp only [valve_law ha]
  rw [sum_comm,PiLp.norm_sq_eq_of_L2]
  refine sum_congr rfl fun s _ => ?_
  rw [←sum_mul,prob_total a (Nat.le_of_lt_succ (s i).isLt),one_mul]

theorem no_growth (i j : ι) (a : ℝ) (l : Digit K) (v : Ket ι K) (s : Config ι K)
    (he : valve i a l v s ≠ 0) : (s j).val ≤ ((s+stepAt i l) j).val := by
  by_cases hh : j = i
  · subst j
    rw [valve,shift_at,mul_ne_zero_iff] at he
    have ht := legal he.1
    rw [step_eq,Fin.val_add_eq_ite]
    split <;> omega
  rw [step_ne _ _ hh]

theorem valve_cost (ha : a ∈ Set.Icc (0:ℝ) 1) (i j : ι) (l : Digit K) (v : Ket ι K) (b : ℝ) :
    ‖mark K j (gate b) (valve i a l v)‖^2 ≤ ‖valve i a l (mark K j (gate b) v)‖^2 := by
  rw [marked_sq,PiLp.norm_sq_eq_of_L2]
  refine sum_le_sum fun s _ => ?_
  by_cases he : valve i a l v s = 0
  · rw [he,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact sq_nonneg _
  have hm := gate_mono b (no_growth i j a l v s he)
  rw [valve_prob ha,valve_prob ha,mark_at,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (gate_nn ..) hm 2) (sq_nonneg _))
    (prob_nn ha ..)

end FCI.Bose.Loss
