module

public import FCI.Bose.Cap.Mark

/-!
# Factorial moments and the cost of removing a particle above unit occupancy
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Cap
open Canonical Hol
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K n : ℕ}
    {i j : ι} {v w : Ket ι K} {f : ι → ℂ}

def excess (n : ℕ) : ℝ := ↑(n-1)
def factorial2 (n : ℕ) : ℝ := n * excess n

theorem down_cost (i : ι) (v : Ket ι K) :
    ‖down K i v‖^2 = ∑ s, (s i).val * ‖v s‖^2 := by
  have he : up K i (down K i v) = mark K i Nat.cast v := by
    apply PiLp.ext
    intro s
    rw [up_down_at,mark_at,Complex.ofReal_natCast]
  rw [← ip_self,ip,down_inner,he]
  exact marked i _ v

theorem pair_cost (i : ι) (v : Ket ι K) :
    ‖down K i (down K i v)‖^2 = ∑ s, factorial2 (s i).val * ‖v s‖^2 := by
  rw [down_cost]
  refine Fintype.sum_equiv (Equiv.addRight (tick K i)) _ _ fun s => ?_
  simp only [Equiv.coe_addRight,down_at,norm_mul,rootN,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs,sq_sqrt (Nat.cast_nonneg _),factorial2,excess]
  by_cases h : s i = Fin.last K
  · simp [tick,h]
  simp only [Pi.add_apply,tick,Pi.single_eq_same,Fin.val_add_one,h,ite_false,Nat.add_sub_cancel]
  ring

theorem excess_le (i : ι) (v : Ket ι K) :
    ‖mark K i excess v‖ ≤ ‖down K i (down K i v)‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [marked_sq,pair_cost]
  refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [factorial2,excess,sq]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le ..)) (Nat.cast_nonneg _)

theorem diff_le (i : ι) (v : Ket ι K) :
    ‖down K i (mark K i (diff excess) v)‖ ≤ ‖down K i (down K i v)‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [down_cost,pair_cost]
  refine sum_le_sum fun s _ => ?_
  rw [mark_at,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,← mul_assoc,factorial2]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) (sq_nonneg _)
  generalize (s i).val = n
  match n with
  | 0 | 1 => norm_num [excess,diff]
  | n+2 => simp [excess,diff]

theorem height (i : ι) (v : Ket ι K) :
    ‖down K i v‖^2 ≤ ‖v‖^2 + ip (mark K i excess v) v := by
  rw [down_cost,ip_swap,marked,PiLp.norm_sq_eq_of_L2,← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  nth_rw 2 [← one_mul (‖v s‖^2)]
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by unfold excess; exact_mod_cast
    (show (s i).val ≤ 1 + ((s i).val-1) by omega)) (sq_nonneg _)

end FCI.Bose.Cap
