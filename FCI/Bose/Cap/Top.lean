module

public import FCI.Bose.Cap.Slope

/-!
# The occupation ceiling and the cost of its boundary layer
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Cap

variable {a : ℝ} {n m : ℕ}

theorem toll_self (ha : 2 ≤ a) (n : ℕ) :
    16 * penalty a n ≤ tax a * budget a n := by
  have hp : 0 < a := by linarith
  have h := low_cost hp n
  have he : a^2 ≤ a^4 := pow_le_pow_right₀ (by linarith) (by decide)
  rw [tax,div_mul_eq_mul_div,le_div_iff₀ (by positivity),budget]
  linarith only [h,price_sq a n,sq_nonneg (price a n),
    mul_le_mul_of_nonneg_right he (penalty_nn a n)]

theorem toll_other (ha : 2 ≤ a) (hm : m ≤ n+2) (hn : n ≤ m+2) :
    4 * penalty a m ≤ tax a * budget a n := by
  have hi := toll ha hm hn
  have hh := toll_self ha n
  have he : 1 ≤ a^10 := one_le_pow₀ (by linarith)
  rw [penalty] at hh ⊢
  linarith only [hi,hh,sq_nonneg (gate a m-2*gate a n),
    mul_le_mul_of_nonneg_right he (sq_nonneg (gate a m-gate a n))]

theorem boundary (ha : 2 ≤ a) (ht : a^5 ≤ (n:ℝ)+2) :
    (a^5+2)^4 ≤ tax a * budget a n := by
  have hp : 0 < a := by linarith
  have hl : (2:ℝ)^5 ≤ a^5 := pow_le_pow_left₀ (by norm_num) ha _
  have he : a^5 ≤ 2*rise n := by
    have hh : (n:ℝ) ≤ rise n + 3 := by
      unfold rise
      exact_mod_cast (show n ≤ n-3+3 by omega)
    linarith
  have hf : a^16 ≤ 4096*penalty a n := by
    rw [penalty_power,← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (by positivity) he 12]
  have hw : (a^5+2)^4 ≤ 16*a^20 := by
    refine (pow_le_pow_left₀ (by positivity) (show a^5+2 ≤ 2*a^5 by linarith) 4).trans_eq ?_
    ring
  refine hw.trans ?_
  rw [tax,div_mul_eq_mul_div,le_div_iff₀ (by positivity),budget]
  have hh : 0 ≤ factorial2 n := mul_nonneg (Nat.cast_nonneg _) (excess_nn _)
  have ht' : a^22 ≤ a^32 := pow_le_pow_right₀ (by linarith) (by decide)
  linarith only [hh,ht',pow_le_pow_left₀ (by positivity) hf 2,sq_nonneg (penalty a n)]

theorem toll_zero (ha : 2 ≤ a) (n : ℕ) (hn : n ≤ 3) : gate a n = 0 := by
  have : 0 < a := by linarith
  simp [gate,rise,Nat.sub_eq_zero_of_le hn]

end FCI.Bose.Cap
