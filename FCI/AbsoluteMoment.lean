module

public import FCI.BellMoment
public import FCI.FactorialBound

/-!
# Absolute radial convergence before taking any alternating sum
-/

@[expose] public section
noncomputable section
open Filter Real MeasureTheory Set
namespace FCI.Radial

theorem combination_abs (n : ℕ) :
    ∫ r in Ioi (0:ℝ), ‖combination n r‖ ≤ (2+3*(n:ℝ))*amount (4/3) n := by
  have hb : (0:ℝ) < 4/3 := by norm_num
  have h₁ := (moment_int hb n).const_mul (4/3 + 4/3*n)
  have h₂ := (moment_int hb (n-1)).const_mul ((n:ℝ)^2)
  have h₃ := (moment_int hb (n+1)).const_mul (4/9:ℝ)
  refine (integral_mono_ae (combination_int n).norm ((h₁.add h₂).add h₃) ?_).trans ?_
  · filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with r hr
    have ha := moment_nn (4/3) n (le_of_lt (mem_Ioi.mp hr))
    have hd := moment_nn (4/3) (n-1) (le_of_lt (mem_Ioi.mp hr))
    have he := moment_nn (4/3) (n+1) (le_of_lt (mem_Ioi.mp hr))
    simp only [Pi.add_apply,combination,norm_eq_abs]
    rw [abs_le]
    constructor
    · linarith only [ha]
    · linarith only [he,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ha,
        mul_nonneg (sq_nonneg (n:ℝ)) hd]
  · simp only [Pi.add_apply]
    rw [integral_add (f := fun r => (4/3 + 4/3*n) * moment (4/3) n r +
      (n:ℝ)^2 * moment (4/3) (n-1) r) (h₁.add h₂) h₃,integral_add h₁ h₂]
    simp only [integral_const_mul,moment_eq hb,amount_down hb,amount_up hb]
    linarith only [amount_pos hb n]

end FCI.Radial
namespace FCI.Hol
open Radial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem amount_mass (F : ℂ → E) (n : ℕ) :
    ‖tay F n‖^2 * amount (4/3) n = 3/8 * (1/2)^n * mass (2/3) F n := by
  rw [amount,mass,pow_succ,show (4/3:ℝ) = 2*(2/3) by norm_num,mul_pow,div_pow 1 2 n,one_pow]
  field_simp
  ring

def Growth (F : ℂ → E) (C : ℝ) :=
  0 ≤ C ∧ ∀ z, ‖F z‖^2 ≤ exp (2/3*‖z‖^2)*C

theorem Growth.summable [CompleteSpace E] {F : ℂ → E} {C : ℝ}
    (h : Growth F C) (hf : Differentiable ℂ F) :
    Summable (fun n : ℕ => (2 + 3*(n:ℝ)) * ‖tay F n‖^2 * amount (4/3) n) := by
  have ht := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2
    (r := 1/2) (by norm_num)
  refine (ht.mul_right (2*C)).of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop 8] with n hn
  have hn' : (8:ℝ) ≤ n := by exact_mod_cast hn
  have ha := amount_pos (by norm_num : (0:ℝ) < 4/3) n
  rw [norm_eq_abs,abs_of_nonneg (by positivity),mul_assoc,amount_mass]
  have hu := mass_upper hf (by norm_num : (0:ℝ) < 2/3) h.1 h.2 hn
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
  have hs := mul_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)*(1/2)^n) h.1
  linarith only [mul_le_mul_of_nonneg_right hn' hs,hs]

end FCI.Hol
