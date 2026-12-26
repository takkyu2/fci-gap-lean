module

public import FCI.SqrtTail

/-!
# Common decay rate for spatial errors and cooling
-/

@[expose] public section
noncomputable section
open Real
namespace FCI.Box

def mixScale : ℝ := 12800^4

theorem mixScale_pos : 0 < mixScale := by unfold mixScale; positivity

variable {ν l z r D t : ℝ}

theorem slow_power (hν : ν ≤ 1/3200) (ht : 0 ≤ t) :
    (1+t)^4 * timeFactor t ≤ mixScale * attenuation ν t := by
  have he : 1+t ≤ 12800 * exp (t/12800) := by linarith [add_one_le_exp (t/12800)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he 4)
    (timeFactor_pos t).le).trans ?_
  rw [mul_pow,mul_assoc,timeFactor,← exp_nat_mul,← exp_add,mixScale]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [attenuation,exp_le_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hν ht]

theorem stretch_time (hν : ν ≤ 1/3200) (hl : 1 ≤ l) (ht : 0 ≤ t) :
    ((l+t)^2)^2 * timeFactor t ≤ (l^4*mixScale)*attenuation ν t := by
  have he : l+t ≤ l*(1+t) := by linarith [le_mul_of_one_le_left ht hl]
  have h0 := zero_le_one.trans hl
  rw [← pow_mul,show (2:ℕ)*2 = 4 by decide]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he 4)
    (timeFactor_pos _).le).trans ?_
  rw [mul_pow,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (slow_power hν ht) (by positivity)

def shiftRadius (r D : ℝ) := 1+2*speed r D

theorem shiftRadius_ge (hr : 0 < r) (hd : 0 ≤ D) : 1 ≤ shiftRadius r D :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (speed_nn hr hd))

theorem window_square (hr : 0 < r) (hd : 0 ≤ D) (hl : 1 ≤ l)
    (hz : l+shiftRadius r D ≤ z) :
    window r D ((z-shiftRadius r D)^2) z ≤ z^2 := by
  have hp := shiftRadius_ge hr hd
  have he : 1 ≤ z := by linarith
  have hn : 0 ≤ z-shiftRadius r D := by linarith
  have hs := speed_nn hr hd
  have h₁ : speed r D * (z+1) ≤ shiftRadius r D * z := by
    unfold shiftRadius
    nlinarith
  unfold window
  nlinarith only [h₁,mul_nonneg (zero_le_one.trans hp) hn]

theorem stretch_space (hv : 0 < ν) (hν : ν ≤ 1/3200)
    (hr : 0 < r) (hd : 0 ≤ D) (hl : 1 ≤ l) (hz : l+shiftRadius r D ≤ z) :
    ((z-shiftRadius r D)^2)^2 * timeFactor z ≤
      mixScale * attenuation ν (z-shiftRadius r D-l) := by
  have hp := shiftRadius_ge hr hd
  have ht : 0 ≤ z := by linarith
  rw [← pow_mul,show (2:ℕ)*2 = 4 by decide]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith)
    (show z-shiftRadius r D ≤ 1+z by linarith) 4) (timeFactor_pos _).le).trans ?_
  exact (slow_power hν ht).trans (mul_le_mul_of_nonneg_left
    (attenuation_mono hv.le (by linarith)) mixScale_pos.le)

end FCI.Box
