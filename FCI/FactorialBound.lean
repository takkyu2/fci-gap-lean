module

public import FCI.Angular
public import FCI.Tail

/-!
# An elementary factorial inequality sufficient for the exchange tail

n! exp(n) / n^(n+1) decreases for positive integer n. Starting at
n = 8 suffices, without an asymptotic form of Stirling's formula.
-/

@[expose] public section
noncomputable section
open Real Metric
namespace FCI.Hol

theorem exponential_step {n : ℕ} (hn : 0 < n) :
    exp 1 * (n:ℝ)^(n+1) ≤ ((n:ℝ)+1)^(n+1) := by
  have h : (0:ℝ) < n := by exact_mod_cast hn
  have hu := one_sub_inv_le_log_of_pos (div_pos (by positivity : 0 < (n:ℝ)+1) h)
  have ht : (1:ℝ) ≤ ((n+1:ℕ):ℝ) * log (((n:ℝ)+1)/n) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
    rw [Nat.cast_add,Nat.cast_one,inv_div]
    field_simp
    linarith
  have he := exp_le_exp.mpr ht
  rw [exp_nat_mul,exp_log (by positivity),div_pow,le_div_iff₀ (by positivity)] at he
  exact he

theorem factorial_ratio (n : ℕ) (hn : 8 ≤ n) :
    (n.factorial:ℝ) * exp n ≤ (n:ℝ)^(n+1) := by
  induction n,hn using Nat.le_induction with
  | base =>
    have he := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 8
    have h : exp (8:ℕ) = exp 1 ^ 8 := by rw [← exp_nat_mul,mul_one]
    rw [h]
    norm_num [Nat.factorial] at *
    linarith
  | succ n hn ih =>
    have he := exponential_step (show 0 < n by omega)
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,exp_add,pow_succ]
    calc
      _ = (n+1:ℝ) * (exp 1 * ((n.factorial:ℝ)*exp n)) := by ring
      _ ≤ (n+1:ℝ) * (exp 1 * (n:ℝ)^(n+1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih (exp_pos _).le) (by positivity)
      _ ≤ _ := by rw [mul_comm _ ((n:ℝ)+1)]; exact mul_le_mul_of_nonneg_left he (by positivity)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {F : ℂ → E} {b C : ℝ}

def mass (b : ℝ) (F : ℂ → E) (n : ℕ) := (n.factorial:ℝ) / b^n * ‖tay F n‖^2

omit [CompleteSpace E] in
theorem mass_nn (hb : 0 < b) (F : ℂ → E) (n : ℕ) : 0 ≤ mass b F n := by
  unfold mass; positivity

theorem mass_upper (hf : Differentiable ℂ F) (hb : 0 < b) (hc : 0 ≤ C)
    (h : ∀ z, ‖F z‖^2 ≤ exp (b*‖z‖^2)*C) {n : ℕ} (hn : 8 ≤ n) :
    mass b F n ≤ n*C := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let R := √((n:ℝ)/b)
  have hR : 0 < R := by unfold R; positivity
  have hr : R^2 = (n:ℝ)/b := sq_sqrt (by positivity)
  have hk (z : ℂ) (hz : z ∈ sphere 0 R) : ‖F z‖ ≤ √(exp n*C) := by
    have ht := h z
    rw [mem_sphere_zero_iff_norm.mp hz,hr,mul_div_cancel₀ _ hb.ne'] at ht
    exact (le_sqrt (norm_nonneg _) (by positivity)).mpr ht
  unfold mass
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (tay_le hf hR hk n) 2) (by positivity)) ?_
  rw [div_pow,sq_sqrt (by positivity),pow_right_comm R n 2,hr,div_pow]
  have hm := mul_le_mul_of_nonneg_right (factorial_ratio n hn) hc
  rw [pow_succ] at hm
  field_simp
  linarith

end FCI.Hol
