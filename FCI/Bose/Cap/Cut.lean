module

public import FCI.Bose.Cap.Ledger

/-!
# Near and far scalar bounds for the mixed terms
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Cap
structure Cut (a : ℝ) (c : ℕ) : Prop where
  large : 2 ≤ a
  eq : (c:ℝ) = a^5

variable {a : ℝ} {c n m k : ℕ}

theorem Cut.pos (h : Cut a c) : 1 ≤ c := by
  have ht : (1:ℝ) ≤ c := by rw [h.eq]; exact one_le_pow₀ (by linarith [h.large])
  exact_mod_cast ht

theorem Cut.top (h : Cut a c) (he : c ≤ n+2) :
    ((c:ℝ)+2)^4 ≤ tax a * budget a n := by
  rw [h.eq]
  exact boundary h.large (by rw [← h.eq]; exact_mod_cast he)

def jumpDiff (a : ℝ) (far : Bool) (k n m : ℕ) :=
  if far then penalty a n + penalty a m - 2*penalty a k
  else (gate a n - gate a m)^2

def radiusLoss (c : ℕ) (far : Bool) := if far then (c:ℝ)^2 else 1

theorem radiusLoss_nn (c : ℕ) (far : Bool) : 0 ≤ radiusLoss c far := by
  unfold radiusLoss; split <;> positivity

theorem jumpDiff_same (a : ℝ) (far : Bool) (n : ℕ) : jumpDiff a far n n n = 0 := by
  unfold jumpDiff; split <;> ring

theorem jumpDiff_symm (a : ℝ) (far : Bool) (k n m : ℕ) :
    jumpDiff a far k n m = jumpDiff a far k m n := by
  unfold jumpDiff; split <;> ring

theorem jumpDiff_bound (h : Cut a c) (far : Bool) (hk : k ≤ n) (hm : k ≤ m)
    (hn : n ≤ k+2) (hm' : m ≤ k+2) :
    (c:ℝ)^2 * |jumpDiff a far k n m| ≤ tax a*radiusLoss c far * budget a n := by
  cases far with
  | false =>
    simp only [jumpDiff,Bool.false_eq_true,ite_false,radiusLoss,mul_one]
    rw [abs_of_nonneg (sq_nonneg _),h.eq,← pow_mul,show 5*2=10 by rfl,sub_sq_comm]
    have hi := toll h.large (show m ≤ n+2 by omega) (show n ≤ m+2 by omega)
    linarith only [hi,mul_nonneg (tax_nn a) (budget_nn a n)]
  | true =>
    simp only [jumpDiff,ite_true,radiusLoss]
    rw [mul_assoc,mul_left_comm (tax a)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have ht := toll_self h.large n
    have hi := toll_other h.large (show m ≤ n+2 by omega) (show n ≤ m+2 by omega)
    have he := penalty_mono a hk
    have hf := penalty_mono a hm
    rw [abs_of_nonneg (by linarith only [he,hf])]
    linarith only [ht,hi,penalty_nn a k,penalty_nn a n,penalty_nn a m]

end FCI.Bose.Cap
