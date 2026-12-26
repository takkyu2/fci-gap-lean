module

public import FCI.Bose.Loss.Shift
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Binomial loss at both endpoints of the transmission interval
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Loss

variable {K n l : ℕ} {a : ℝ}

def prob (a : ℝ) (n l : ℕ) := (1-a^2)^l * (a^2)^(n-l) * (n.choose l:ℝ)

theorem prob_nn (ha : a ∈ Set.Icc (0:ℝ) 1) (n l : ℕ) : 0 ≤ prob a n l := by
  have he : 0 ≤ 1-a^2 := by nlinarith only [ha.1,ha.2]
  unfold prob
  positivity

theorem prob_zero (a : ℝ) (h : n < l) : prob a n l = 0 := by
  simp [prob,Nat.choose_eq_zero_of_lt h]

theorem prob_total (a : ℝ) (hn : n ≤ K) :
    ∑ l : Digit K, prob a n l.val = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun l => prob a n l)]
  have he : (∑ l ∈ range (n+1), prob a n l) = 1 := by
    unfold prob
    rw [← add_pow,sub_add_cancel,one_pow]
  refine Eq.trans ?_ he
  symm
  refine sum_subset (range_mono (Nat.add_le_add_right hn 1)) fun i _ hi => ?_
  exact prob_zero _ (by simp at hi; omega)

theorem prob_reset (n l : ℕ) (h : l < n) : prob 0 n l = 0 := by
  have hn : n-l ≠ 0 := by omega
  simp [prob,hn]

theorem prob_recur (a : ℝ) (h : l ≤ n) :
    ((n-l:ℕ)+1:ℝ)*prob a (n+1) l = a^2 * prob a n l * (n+1:ℝ) := by
  have he : (n.choose l:ℝ)*(n+1:ℝ) =
      ((n+1).choose l:ℝ)*((n-l:ℕ)+1:ℝ) := by
    have hh := Nat.choose_mul_succ_eq n l
    rw [show n+1-l = n-l+1 by omega] at hh
    exact_mod_cast hh
  rw [prob,prob,show n+1-l = n-l+1 by omega,pow_succ]
  linear_combination (-(1-a^2)^l*(a^2)^(n-l)*a^2) * he

theorem amp_recur (ha : a ∈ Set.Icc (0:ℝ) 1) (h : l ≤ n) :
    √((n-l:ℕ)+1:ℝ)*√(prob a (n+1) l) = a*√(prob a n l)*√(n+1:ℝ) := by
  have hb := ha.1
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (prob_nn ha _ _),
    Real.sq_sqrt (prob_nn ha _ _),Real.sq_sqrt (by positivity)]
  exact prob_recur a h

end FCI.Bose.Loss
