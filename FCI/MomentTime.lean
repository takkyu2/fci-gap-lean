module

public import FCI.TransientTail

/-!
# Absorbing the growth of the support radius into the time exponential
-/

@[expose] public section
noncomputable section
open Real
namespace FCI.Box

def momentTime (ν k : ℝ) (n : ℕ) := (1+k+2*n/ν)^n

variable {ν k t l : ℝ} {n : ℕ}

theorem momentTime_nn (hν : 0 < ν) (hk : 0 ≤ k) (n : ℕ) :
    0 ≤ momentTime ν k n := by unfold momentTime; positivity

theorem grow_shift (hν : 0 < ν) (hk : 0 ≤ k) (hl : 1 ≤ l) (ht : 0 ≤ t) (hn : 0 < n) :
    l+k+t ≤ l*(1+k+2*n/ν)*exp (ν/2*t/n) := by
  have he : 1 ≤ exp (ν/2*t/n) := one_le_exp_iff.mpr (by positivity)
  have hh : l+k ≤ l*(1+k) := by linarith only [le_mul_of_one_le_left hk hl]
  have h₁ := hh.trans (le_mul_of_one_le_right
    (mul_nonneg (zero_le_one.trans hl) (by positivity)) he)
  have h₂ : t ≤ 2*n/ν * exp (ν/2*t/n) := by
    have hs : ν/2*t/n ≤ exp (ν/2*t/n) := by linarith only [add_one_le_exp (ν/2*t/n)]
    exact le_trans (le_of_eq (by field_simp)) (mul_le_mul_of_nonneg_left hs
      (by positivity : 0 ≤ 2*n/ν))
  have h₃ := h₂.trans (le_mul_of_one_le_left (by positivity) hl)
  linarith only [h₁,h₃]

theorem momentTime_bound (hν : 0 < ν) (hk : 0 ≤ k) (hl : 1 ≤ l) (ht : 0 ≤ t) (hn : 0 < n) :
    (l+k+t)^n * attenuation ν t ≤ l^n * momentTime ν k n * attenuation (ν/2) t := by
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith)
    (grow_shift hν hk hl ht hn) n) (attenuation_pos ..).le).trans_eq ?_
  rw [mul_pow,mul_pow,← exp_nat_mul,mul_assoc _ (exp _),attenuation,← exp_add,
    momentTime,attenuation]
  congr 2
  field_simp
  ring

end FCI.Box
