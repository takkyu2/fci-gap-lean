module

public import FCI.Bose.Cap.Crowding

/-!
# A soft on-site penalty protecting a fixed occupation cutoff
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Cap

def rise (n : ℕ) : ℝ := ↑(n-3)
def gate (a : ℝ) (n : ℕ) := (rise n)^6/a^22
def penalty (a : ℝ) (n : ℕ) := (gate a n)^2
def price (a : ℝ) (n : ℕ) := excess n + penalty a n

variable {a : ℝ} {n m : ℕ}

theorem rise_nn (n : ℕ) : 0 ≤ rise n := Nat.cast_nonneg _
theorem gate_nn (a : ℝ) (n : ℕ) : 0 ≤ gate a n :=
  div_nonneg (by positivity) (by positivity)
theorem penalty_nn (a : ℝ) (n : ℕ) : 0 ≤ penalty a n := sq_nonneg _
theorem excess_nn (n : ℕ) : 0 ≤ excess n := Nat.cast_nonneg _
theorem price_nn (a : ℝ) (n : ℕ) : 0 ≤ price a n := add_nonneg (excess_nn _) (penalty_nn ..)

theorem excess_le_price (a : ℝ) (n : ℕ) : excess n ≤ price a n :=
  le_add_of_nonneg_right (penalty_nn ..)

theorem penalty_le_price (a : ℝ) (n : ℕ) : penalty a n ≤ price a n :=
  le_add_of_nonneg_left (excess_nn _)

theorem rise_le (h : m ≤ n+2) : rise m ≤ excess n :=
  Nat.cast_le.mpr (by omega)

theorem rise_mono (h : n ≤ m) : rise n ≤ rise m := Nat.cast_le.mpr (by omega)
theorem gate_mono (a : ℝ) (h : n ≤ m) : gate a n ≤ gate a m :=
  div_le_div_of_nonneg_right (pow_le_pow_left₀ (rise_nn n) (rise_mono h) _) (by positivity)
theorem penalty_mono (a : ℝ) (h : n ≤ m) : penalty a n ≤ penalty a m :=
  pow_le_pow_left₀ (gate_nn a _) (gate_mono a h) _

theorem price_sq (a : ℝ) (n : ℕ) :
    (price a n)^2 ≤ 2 * (factorial2 n + (penalty a n)^2) := by
  have he : (excess n)^2 ≤ factorial2 n := by
    rw [factorial2,sq]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le ..)) (excess_nn _)
  unfold price
  linarith only [he,sq_nonneg (excess n-penalty a n)]

theorem penalty_power (a : ℝ) (n : ℕ) : penalty a n = (rise n)^12/a^44 := by
  unfold penalty gate
  rw [div_pow,← pow_mul,← pow_mul]

theorem low_cost (ha : 0 < a) (n : ℕ) : a^4 * penalty a n ≤ (price a n)^2 := by
  rcases le_total (excess n) (a^4) with h|h
  · refine le_trans ?_ (pow_le_pow_left₀ (excess_nn n) (excess_le_price a _) 2)
    rw [penalty_power,← mul_div_assoc,div_le_iff₀ (by positivity)]
    have h₁ := pow_le_pow_left₀ (rise_nn n) (rise_le (show n ≤ n+2 by omega)) 12
    have h₂ := pow_le_pow_left₀ (excess_nn n) h 10
    exact le_trans (mul_le_mul_of_nonneg_left h₁ (by positivity)) (by
      linarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ a^4*(excess n)^2 by positivity)])
  rw [sq]
  exact mul_le_mul (h.trans (excess_le_price a n)) (penalty_le_price a n)
    (penalty_nn a n) (price_nn a n)

theorem fifth (ha : 2 ≤ a) (n : ℕ) :
    (excess n)^5 ≤ 4096*a^16*price a n := by
  have hp : 0 < a := by linarith
  have he := excess_nn n
  rcases le_total (excess n) (a^4) with h|h
  · have h' : (excess n)^4 ≤ a^16 := by
      simpa only [← pow_mul] using pow_le_pow_left₀ he h 4
    rw [pow_succ]
    exact mul_le_mul (by linarith [show 0 ≤ a^16 by positivity]) (excess_le_price a n)
      he (by positivity)
  have ht : excess n ≤ 2*rise n := by
    have ht := (show (2:ℝ)^4 ≤ a^4 from pow_le_pow_left₀ (by norm_num) ha _).trans h
    norm_num [excess] at ht
    unfold excess rise
    exact_mod_cast (show n-1 ≤ 2*(n-3) by omega)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (penalty_le_price a n) (by positivity))
  rw [penalty_power,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have h₁ := pow_le_pow_left₀ he ht 12
  have h₂ := pow_le_pow_left₀ (by positivity) h 7
  linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ a^16 by positivity),
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ a^16*(excess n)^5 by positivity)]

end FCI.Bose.Cap
