module

public import FCI.Bose.Cap.Barrier

/-!
# Gradients of a high-occupation penalty on every one- and two-body move
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Cap

variable {a x y : ℝ} {n m : ℕ}

theorem sixth (hx : 0 ≤ x) (hy : x ≤ y) (h : y ≤ x+2) :
    y^6-x^6 ≤ 12*y^5 := by
  have h₀ := hx.trans hy
  have h₁ : 0 ≤ 5*y^4+4*y^3*x+3*y^2*x^2+2*y*x^3+x^4 := by positivity
  linarith only [mul_nonneg (sq_nonneg (y-x)) h₁,
    mul_le_mul_of_nonneg_right h (show 0 ≤ y^5 by positivity)]

theorem climb (ha : 2 ≤ a) (hm : m ≤ n+2) (hn : n ≤ m+2) :
    a^6 * |gate a m - gate a n| ≤ 49152*price a n := by
  have hp : 0 < a := by linarith
  have he : |rise m ^ 6 - rise n ^ 6| ≤ 12 * excess n ^ 5 := by
    rcases le_total n m with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (rise_nn _) (rise_mono h) _))]
      have hg : rise m ≤ rise n + 2 := by
        unfold rise
        exact_mod_cast (show m-3 ≤ n-3+2 by omega)
      exact (sixth (rise_nn _) (rise_mono h) hg).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rise_nn _) (rise_le hm) _) (by norm_num))
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (rise_nn _) (rise_mono h) _))]
    have hg : rise n ≤ rise m + 2 := by
      unfold rise
      exact_mod_cast (show n-3 ≤ m-3+2 by omega)
    exact (sixth (rise_nn _) (rise_mono h) hg).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rise_nn _) (rise_le (by omega)) _) (by norm_num))
  rw [gate,gate,← sub_div,abs_div,abs_of_pos (show 0 < a^22 by positivity),
    ← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ a^6 by positivity),
    mul_le_mul_of_nonneg_left (fifth ha n) (show 0 ≤ a^6 by positivity)]

def budget (a : ℝ) (n : ℕ) := factorial2 n + (penalty a n)^2
def tax (a : ℝ) := 2^40/a^2

theorem budget_nn (a : ℝ) (n : ℕ) : 0 ≤ budget a n :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg _) (excess_nn _)) (sq_nonneg _)
theorem tax_nn (a : ℝ) : 0 ≤ tax a := by unfold tax; positivity

theorem toll (ha : 2 ≤ a) (hm : m ≤ n+2) (hn : n ≤ m+2) :
    a^10 * (gate a m - gate a n)^2 * 16 ≤ tax a * budget a n := by
  have hp : 0 < a := by linarith
  have hi := pow_le_pow_left₀ (by positivity) (climb ha hm hn) 2
  rw [mul_pow,sq_abs] at hi
  rw [tax,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  change _ ≤ 2^40 * (factorial2 n + (penalty a n)^2)
  linarith only [hi,price_sq a n,sq_nonneg (price a n)]

end FCI.Bose.Cap
