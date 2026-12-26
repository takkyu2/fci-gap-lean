module

public import FCI.GridGrowth

/-!
# A volume-independent choice of the decay rate
-/

@[expose] public section
noncomputable section
open Filter Real
namespace FCI.Box.Mesh

theorem poly_exp (C : ℝ) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ m : ℝ in atTop, C*m^k ≤ exp (r*m) := by
  filter_upwards [eventually_ge_atTop (C*(k+1).factorial/r^(k+1)),eventually_ge_atTop (0:ℝ)]
    with m hm hn
  apply le_trans _ (pow_div_factorial_le_exp (r*m) (by positivity) (k+1))
  rw [le_div_iff₀ (by positivity),mul_pow,pow_succ m]
  have ht := (div_le_iff₀ (by positivity)).mp hm
  linarith only [mul_le_mul_of_nonneg_right ht (pow_nonneg hn k)]

theorem poly_drop (C : ℝ) (k : ℕ) {r s : ℝ} (hs : s < r) :
    ∀ᶠ m : ℝ in atTop, C*m^k*exp (-r*m) ≤ exp (-s*m) := by
  filter_upwards [poly_exp C k (sub_pos.mpr hs)] with m hm
  refine (mul_le_mul_of_nonneg_right hm (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

theorem precision (P : LocalRates) {r : ℝ} (hr : 0 < r) (C : ℝ) :
    ∃ a > 0, ∀ᶠ m : ℝ in atTop, Precision P r C m (exp (-(4*a)*m)) := by
  let a := min (min r P.r) (1/1600) / 8
  have hh := P.pos
  have ha : 0 < a := by unfold a; positivity
  have hl : 4*a < min (min r P.r) (1/1600) := by unfold a at *; linarith only [ha]
  have h := lt_min_iff.mp hl
  have hi := lt_min_iff.mp h.1
  refine ⟨a,ha,?_⟩
  filter_upwards [poly_drop P.leak 2 h.2,poly_drop C 0 hi.1,eventually_ge_atTop (0:ℝ)]
    with m hm hn ht
  have he : timeFactor m = exp (-(1/1600)*m) := by rw [timeFactor]; ring_nf
  refine ⟨exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hi.2.le) ht),?_,?_⟩
  · rwa [he]
  · simpa only [pow_zero,mul_one] using hn

end FCI.Box.Mesh
