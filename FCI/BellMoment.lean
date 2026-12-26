module

public import FCI.Circular
public import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Radial moments and their neighboring orders
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
namespace FCI.Radial

def moment (b : ℝ) (n : ℕ) (r : ℝ) := r^(2*n+1) * exp (-b*r^2)
def amount (b : ℝ) (n : ℕ) := (n.factorial:ℝ) / (2*b^(n+1))

theorem moment_nn (b : ℝ) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ moment b n r := by
  unfold moment; positivity

theorem amount_pos {b : ℝ} (hb : 0 < b) (n : ℕ) : 0 < amount b n := by
  unfold amount; positivity

theorem moment_eq {b : ℝ} (hb : 0 < b) (n : ℕ) :
    ∫ r in Ioi (0:ℝ), moment b n r = amount b n := by
  have he := integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0:ℝ) < 2)
    (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n] : -1 < ((2*n+1:ℕ):ℝ)) hb
  simp only [rpow_natCast,rpow_two,neg_div,
    show (((2*n+1:ℕ):ℝ)+1)/2 = (n:ℝ)+1 by push_cast; ring,rpow_neg hb.le,
    rpow_add hb,rpow_one,Gamma_nat_eq_factorial] at he
  unfold moment amount
  rw [he,pow_succ]
  ring

theorem moment_int {b : ℝ} (hb : 0 < b) (n : ℕ) : IntegrableOn (moment b n) (Ioi 0) :=
  Integrable.of_integral_ne_zero ((moment_eq hb n).trans_ne (amount_pos hb n).ne')

theorem amount_up {b : ℝ} (hb : 0 < b) (n : ℕ) :
    amount b (n+1) = ((n:ℝ)+1) / b * amount b n := by
  rw [amount,amount,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ b (n+1)]
  field_simp

theorem amount_down {b : ℝ} (hb : 0 < b) (n : ℕ) :
    (n:ℝ)^2 * amount b (n-1) = b * n * amount b n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [amount_up hb,Nat.cast_succ,Nat.add_sub_cancel]
    field_simp

def combination (n : ℕ) (r : ℝ) :=
  (4/3 - 4/3*n) * moment (4/3) n r -
    (n:ℝ)^2 * moment (4/3) (n-1) r - 4/9 * moment (4/3) (n+1) r

theorem combination_identity {r : ℝ} (hr : 0 < r) (n : ℕ) :
    combination n r = r * exp (-(4/3)*r^2) * r^(2*n) *
      (4/3 - (n+2/3*r^2)^2/r^2) := by
  cases n with
  | zero =>
    norm_num [combination,moment]
    field_simp
    ring
  | succ n =>
    simp only [combination,moment,Nat.add_sub_cancel,Nat.cast_succ,Nat.mul_add,
      pow_add,pow_one,Nat.mul_one]
    field_simp
    ring

theorem combination_int (n : ℕ) : IntegrableOn (combination n) (Ioi 0) :=
  (((moment_int (by norm_num : (0:ℝ) < 4/3) n).const_mul _).sub
    ((moment_int (by norm_num : (0:ℝ) < 4/3) (n-1)).const_mul _)).sub
    ((moment_int (by norm_num : (0:ℝ) < 4/3) (n+1)).const_mul _)

theorem combination_eq (n : ℕ) :
    ∫ r in Ioi (0:ℝ), combination n r = (1 - 3*(n:ℝ)) * amount (4/3) n := by
  have hb : (0:ℝ) < 4/3 := by norm_num
  have h₁ := (moment_int hb n).const_mul (4/3 - 4/3*n)
  have h₂ := (moment_int hb (n-1)).const_mul ((n:ℝ)^2)
  have h₃ := (moment_int hb (n+1)).const_mul (4/9:ℝ)
  unfold combination
  rw [integral_sub (f := fun r => (4/3 - 4/3*n) * moment (4/3) n r -
    (n:ℝ)^2 * moment (4/3) (n-1) r) (h₁.sub h₂) h₃,integral_sub h₁ h₂]
  simp only [integral_const_mul,moment_eq hb,amount_down hb,amount_up hb]
  ring

end FCI.Radial
