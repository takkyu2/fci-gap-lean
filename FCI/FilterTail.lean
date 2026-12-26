module

public import FCI.FilterLimit

/-!
# Square-root exponential decay from an explicit block of factors
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Finset Filter Topology
open scoped ComplexConjugate
namespace FCI.Filtering

variable {d t : ℝ} {n : ℕ}

def decline := (1+cos (1/36))/2

theorem decline_lt : decline < 1 := by
  have h := cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (show 1/36 ≤ π by linarith [pi_gt_three])
    (by norm_num)
  rw [cos_zero] at h
  unfold decline
  linarith

theorem decline_pos : 0 < decline := by
  have h := cos_pos_of_mem_Ioo (show (1:ℝ)/36 ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith [pi_gt_three],by linarith [pi_gt_three]⟩)
  unfold decline
  positivity

theorem pinch_small (a t : ℝ) (ha : |a*t| ∈ Set.Icc (1/36:ℝ) 1) :
    pinch a t ≤ decline := by
  have he := cos_le_cos_of_nonneg_of_le_pi (by norm_num)
    (ha.2.trans (by linarith [pi_gt_three])) ha.1
  rw [cos_abs] at he
  unfold pinch decline
  linarith

theorem window_step (hd : 0 < d) (h₁ : 1 ≤ (n:ℝ))
    (h₂ : d*|t| ≤ (n:ℝ)^2) (h₃ : (n:ℝ)^2 ≤ 4*(d*|t|))
    {k : ℕ} (hk : k ∈ range n) : |step d (n+k)*t| ∈ Set.Icc (1/36:ℝ) 1 := by
  have hi : (k:ℝ)+1 ≤ n := by exact_mod_cast (mem_range.mp hk : k+1 ≤ n)
  rw [step,abs_mul,abs_of_pos (by positivity),Nat.cast_add,div_mul_eq_mul_div]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have hu := mul_le_mul (show (n:ℝ)+k+1 ≤ 3*n by linarith)
      (show (n:ℝ)+k+2 ≤ 3*n by linarith) (by positivity) (by positivity)
    linarith only [hu,h₃]
  · rw [div_le_iff₀ (by positivity),one_mul]
    refine h₂.trans ?_
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

theorem damping_large (hd : 0 < d) (ht : 1 ≤ d*|t|) :
    damping d t ≤ exp (log decline * √(d*|t|)) := by
  let n : ℕ := ⌈√(d*|t|)⌉₊
  have hr : 1 ≤ √(d*|t|) := by simpa only [sqrt_one] using sqrt_le_sqrt ht
  have hn : √(d*|t|) ≤ (n:ℝ) := Nat.le_ceil _
  have hu : (n:ℝ) ≤ 2*√(d*|t|) := (Nat.ceil_lt_add_one (sqrt_nonneg (d*|t|))).le.trans
    (by linarith)
  have h₂ := pow_le_pow_left₀ (sqrt_nonneg _) hn 2
  have h₃ := pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2
  rw [sq_sqrt (by positivity)] at h₂
  rw [mul_pow,sq_sqrt (by positivity),show (2:ℝ)^2 = 4 by norm_num] at h₃
  refine (damping_le d t (n+n)).trans ?_
  rw [attenuationSeq,prod_range_add]
  have he := (attenuate_range d n t).2
  have hl : ∏ k ∈ range n, pinch (step d (n+k)) t ≤ ∏ _ ∈ range n, decline :=
    prod_le_prod₀ (fun _ _ => (pinch_range ..).1) fun k hk =>
      pinch_small _ _ (window_step hd (hr.trans hn) h₂ h₃ hk)
  refine (mul_le_of_le_one_left (prod_nonneg fun _ _ => (pinch_range ..).1) he).trans
    (hl.trans ?_)
  rw [prod_const,card_range,← exp_log decline_pos,← exp_nat_mul,log_exp,exp_le_exp,mul_comm]
  exact mul_le_mul_of_nonpos_left hn (log_nonpos decline_pos.le decline_lt.le)

def rate (d : ℝ) := -(log decline) * √d

theorem rate_pos (hd : 0 < d) : 0 < rate d :=
  mul_pos (neg_pos.mpr (log_neg decline_pos decline_lt)) (sqrt_pos.mpr hd)

theorem damping_bound (hd : 0 < d) (t : ℝ) :
    damping d t * exp (rate d * √|t|) ≤ decline⁻¹ := by
  have he : rate d * √|t| = -(log decline) * √(d*|t|) := by
    rw [rate,sqrt_mul hd.le,mul_assoc]
  rw [he]
  rcases le_total 1 (d*|t|) with ht|ht
  · refine (mul_le_mul_of_nonneg_right (damping_large hd ht) (exp_pos _).le).trans ?_
    rw [← exp_add,neg_mul,add_neg_cancel,exp_zero]
    exact one_le_inv₀ decline_pos |>.mpr decline_lt.le
  · refine (mul_le_of_le_one_left (exp_pos _).le (damping_range ..).2).trans ?_
    refine (exp_le_exp.mpr (mul_le_of_le_one_right
      (neg_nonneg.mpr (log_nonpos decline_pos.le decline_lt.le))
      (by simpa only [sqrt_one] using sqrt_le_sqrt ht))).trans_eq ?_
    rw [exp_neg,exp_log decline_pos]

end FCI.Filtering
