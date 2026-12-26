module

public import FCI.Model
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.LinearCombination

/-!
# Uniform bounds on the two leading nonconstant Fourier shells of (O3)

The signed shell at squared length three and the shell at four cannot both
take their individual minima. The proof uses a trigonometric identity on
the whole dual torus.
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Frame

theorem q_bounds : 16/100 < q ∧ q < 1631/10000 := by
  have hs := Real.sq_sqrt (by norm_num : 0 ≤ (3:ℝ))
  have hlo : (1732:ℝ)/1000 < √3 := by nlinarith [Real.sqrt_nonneg 3]
  have hhi : √3 < 17321/10000 := by nlinarith
  have hn : 0 < √3 := by positivity
  have ha : -(907:ℝ)/1000 < -(π / √3)/2 := by
    have : π / √3 < 1814/1000 := (div_lt_iff₀ hn).2 (by linarith [Real.pi_lt_d4])
    linarith
  have hb : -(π / √3)/2 < -(9068:ℝ)/10000 := by
    have : 18136/10000 < π / √3 := (lt_div_iff₀ hn).2 (by linarith [Real.pi_gt_d4])
    linarith
  have el := Real.exp_bound (by norm_num : |-(907:ℝ)/1000| ≤ 1) (by decide : 0 < 9)
  have eu := Real.exp_bound (by norm_num : |-(9068:ℝ)/10000| ≤ 1) (by decide : 0 < 9)
  norm_num [sum_range_succ, Nat.factorial, abs_le] at el eu
  have eh : q = exp (-(π / √3)/2)^2 := by
    rw [q, sq, ← Real.exp_add, add_halves]
  rw [eh]
  have le : 4/10 < exp (-(π / √3)/2) := by linarith [Real.exp_lt_exp.mpr ha]
  have lt : exp (-(π / √3)/2) < 40385/100000 := by linarith [Real.exp_lt_exp.mpr hb]
  constructor <;> nlinarith

theorem cubic_neg {u v w : ℝ} (hu : u ≤ 0) (hv : v ≤ 0) (hw : w ≤ 1) :
    3*u*v*w ≤ (u+v+w)^2 - (u+v+w) + 1 := by
  have h := mul_le_mul_of_nonneg_left hw (mul_nonneg_of_nonpos_of_nonpos hu hv)
  have h' : (u+v)^2 ≤ (1-(u+v+w))^2 := by
    nlinarith [mul_nonneg (show 0 ≤ -(u+v) by linarith) (sub_nonneg.mpr hw)]
  nlinarith [sq_nonneg (u-v), sq_nonneg (u+v+w+1)]

theorem cubic {u v w : ℝ} (hu : u ≤ 1) (hv : v ≤ 1) (hw : w ≤ 1) :
    3*u*v*w ≤ (u+v+w)^2 - (u+v+w) + 1 := by
  by_cases h : u*v*w ≤ 0
  · nlinarith [sq_nonneg (u+v+w-1/2)]
  by_cases a : u ≤ 0
  · by_cases b : v ≤ 0
    · exact cubic_neg a b hw
    have c : w ≤ 0 := by
      by_contra! c
      exact h (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg a (le_of_not_ge b)) c.le)
    linarith [cubic_neg a c hv]
  by_cases b : v ≤ 0
  · have c : w ≤ 0 := by
      by_contra! c
      exact h (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (le_of_not_ge a) b) c.le)
    linarith [cubic_neg b c hu]
  have a' := le_of_not_ge a
  have b' := le_of_not_ge b
  have c : 0 ≤ w := by
    by_contra! c
    exact h (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg a' b') c.le)
  have h1 := mul_le_mul_of_nonneg_left hu (mul_nonneg b' c)
  have h2 := mul_le_mul_of_nonneg_left hv (mul_nonneg a' c)
  have h3 := mul_le_mul_of_nonneg_left hw (mul_nonneg a' b')
  nlinarith [sq_nonneg (u-v), sq_nonneg (v-w), sq_nonneg (w-u),
    sq_nonneg (u+v+w-3/4)]

def shell3 (x y : ℝ) := cos (x+y) - cos (2*x-y) - cos (x-2*y)
def shell4 (x y : ℝ) := cos (2*x) + cos (2*y) + cos (2*(x-y))

theorem shell4_range (x y : ℝ) : -3/2 ≤ shell4 x y ∧ shell4 x y ≤ 3 := by
  constructor
  · unfold shell4
    rw [mul_sub, Real.cos_sub]
    nlinarith [sq_nonneg (1+cos (2*x)+cos (2*y)), sq_nonneg (sin (2*x)+sin (2*y)),
      sin_sq_add_cos_sq (2*x), sin_sq_add_cos_sq (2*y)]
  · unfold shell4
    linarith [cos_le_one (2*x), cos_le_one (2*y), cos_le_one (2*(x-y))]

theorem shell3_ub (x y : ℝ) : shell3 x y ≤ 3 := by
  unfold shell3
  linarith [cos_le_one (x+y), neg_one_le_cos (2*x-y), neg_one_le_cos (x-2*y)]

theorem shell_relation (x y : ℝ) : -7/4 ≤ shell3 x y - shell4 x y / 4 := by
  have ht : cos x ^ 2 + cos y ^ 2 + cos (x-y) ^ 2 =
      1+2*cos x*cos y*cos (x-y) := by
    rw [Real.cos_sub]
    linear_combination (1 - cos y ^ 2) * sin_sq_add_cos_sq x +
      sin x ^ 2 * sin_sq_add_cos_sq y
  have e1 : cos (x+y) = 2*cos x*cos y - cos (x-y) := by
    rw [Real.cos_add, Real.cos_sub]
    ring
  have e2 : cos (2*x-y) = 2*cos x*cos (x-y) - cos y := by
    have h := Real.cos_add_cos (2*x-y) y
    rw [show (2*x-y+y)/2=x by ring, show (2*x-y-y)/2=x-y by ring] at h
    linarith
  have e3 : cos (x-2*y) = 2*cos y*cos (x-y) - cos x := by
    have h := Real.cos_add_cos x (x-2*y)
    rw [show (x+(x-2*y))/2=x-y by ring, show (x-(x-2*y))/2=y by ring] at h
    linarith
  unfold shell3 shell4
  rw [e1, e2, e3, cos_two_mul, cos_two_mul, cos_two_mul]
  linarith [cubic (neg_le.mpr (neg_one_le_cos x)) (neg_le.mpr (neg_one_le_cos y))
    (cos_le_one (x-y))]

def core (x y : ℝ) := 4*q^3 * shell3 x y - 6*q^4 * shell4 x y

theorem limits (x y : ℝ) :
    -(178:ℝ)/100 * (4*q^3) ≤ core x y ∧ core x y ≤ 12*q^3 + 9*q^4 := by
  obtain ⟨ha,hb⟩ := q_bounds
  have hq : 0 < q := by linarith
  have h3 : 0 < 4*q^3 := by positivity
  have h4 : 0 < 6*q^4 := by positivity
  unfold core
  constructor
  · have h : -178/100 ≤ shell3 x y - 3*q/2 * shell4 x y := by
      have lo := mul_le_mul_of_nonneg_left (shell4_range x y).1
        (show 0 ≤ 1/4 - 3*q/2 by linarith)
      linarith [shell_relation x y]
    linarith [mul_le_mul_of_nonneg_left h h3.le]
  · linarith [mul_le_mul_of_nonneg_left (shell3_ub x y) h3.le,
      mul_le_mul_of_nonneg_left (shell4_range x y).1 h4.le]

end FCI.Frame
