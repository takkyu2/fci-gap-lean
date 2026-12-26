module

public import FCI.Bose.Cap.Encoding

/-!
# A two-body detector costs one localized row times its absolute sum
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Cap
open Canonical Hol
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K n : ℕ}
    {i j : ι} {v w : Ket ι K} {f : ι → ℂ}
variable {p q : Word ι} {s : Config ι K} {c : ℕ} {a : ℝ}
variable {X Y : Word ι → ℂ} {far : Bool}

omit [DecidableEq ι] in
theorem size_two (f : ι → ℂ) : size (twoWord f) ≤ (∑ i, ‖f i‖)^2 := by
  simp only [size,Fintype.sum_sum_type,twoWord,Sum.elim_inl,Sum.elim_inr,norm_zero,
    sum_const_zero,zero_add,Fintype.sum_prod_type,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  rw [sq,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  exact sum_le_sum fun j _ => mul_le_of_le_one_left (by positivity) coeff_abs

omit [Fintype ι] in
theorem touch_pair (i j k : ι) : touches i (Sum.inr (j,k)) ≤
    (if j = i then (1:ℝ) else 0) + (if k = i then (1:ℝ) else 0) := by
  simp only [touches,legs,Sum.elim_inr,mem_insert,mem_singleton]
  split_ifs <;> grind

theorem load_two (f : ι → ℂ) (i : ι) :
    loadAt (twoWord f) i ≤ 2*(∑ j, ‖f j‖)*‖f i‖ := by
  simp only [loadAt,Fintype.sum_sum_type,twoWord,Sum.elim_inl,Sum.elim_inr,norm_zero,
    zero_mul,sum_const_zero,zero_add,Fintype.sum_prod_type,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hh (j k) := mul_le_mul (mul_le_of_le_one_left
    (by positivity : 0 ≤ ‖f j‖ * ‖f k‖) coeff_abs) (touch_pair i j k)
    (touches_nn ..) (by positivity)
  refine (sum_le_sum (fun j _ => sum_le_sum (fun k _ => hh j k))).trans_eq ?_
  simp only [mul_add,sum_add_distrib]
  conv_lhs => lhs; rw [sum_comm]
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true,←sum_mul,←mul_sum]
  ring

end FCI.Bose.Cap
