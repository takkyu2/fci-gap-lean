module

public import FCI.Dirichlet

/-!
# Arbitrarily small Dirichlet cost at fixed finite particle loss
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Box.Screen
open Fock

variable {L H : ℕ} [NeZero L] [NeZero H] {r R : ℝ} {n : ℕ}

def stack (u : Cell L H) (R : ℝ) (n : ℕ) (x : Cell L H) :=
  ∑ k ∈ range n, ramp u (shell R k) x

omit [NeZero L] [NeZero H] in
theorem ratio_sum (hR : 0 < R) (n : ℕ) :
    ∑ k ∈ range n, shell R k / shell R n ≤ 1 := by
  have hp := hR.trans_le (shell_ge hR.le n)
  rw [← sum_div,div_le_one hp]
  have he : ∑ k ∈ range n, shell R k = shell R n - R := by
    clear hp
    induction n with
    | zero => simp [shell]
    | succ n ih => rw [sum_range_succ,ih,shell,shell,pow_succ]; ring
  rw [he]
  exact sub_le_self _ hR.le

theorem stack_cross (u : Cell L H) (hr : 0 < r) (hR : 1 ≤ R) (n : ℕ) :
    cross r (stack u R n) (ramp u (shell R n)) ≤ 392 * moment r := by
  have hp := zero_lt_one.trans_le hR
  have hh := hp.trans_le (shell_ge hp.le n)
  have he : cross r (stack u R n) (ramp u (shell R n)) =
      ∑ k ∈ range n, cross r (ramp u (shell R k)) (ramp u (shell R n)) := by
    simp only [cross,stack,← sum_sub_distrib,sum_mul,mul_sum]
    rw [sum_comm (s := range n)]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [he]
  apply (sum_le_sum (s := range n) fun k _ =>
    ramp_cross u hr (hR.trans (shell_ge hp.le k)) hh).trans
  rw [← mul_sum]
  exact mul_le_of_le_one_right (mul_nonneg (by norm_num) (moment_nn _)) (ratio_sum hp n)

theorem cross_add (r : ℝ) (f g : Cell L H → ℝ) :
    cross r (f+g) (f+g) = cross r f f + (2*cross r f g + cross r g g) := by
  simp only [cross,Pi.add_apply,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem stack_bound (u : Cell L H) (hr : 0 < r) (hR : 1 ≤ R) (n : ℕ) :
    cross r (stack u R n) (stack u R n) ≤ 1176 * moment r * n := by
  induction n with
  | zero => simp [cross,stack]
  | succ n ih =>
    have hp := hR.trans (shell_ge (zero_le_one.trans hR) n)
    have hh := zero_lt_one.trans_le hp
    have ht := ramp_cross u hr hp hh
    rw [div_self hh.ne',mul_one] at ht
    rw [show stack u R (n+1) = stack u R n + ramp u (shell R n) by
      funext; simp [stack,sum_range_succ],cross_add,Nat.cast_succ]
    linarith only [ih,ht,stack_cross u hr hR n]

def fee (r : ℝ) (f : Cell L H → ℝ) (x : Cell L H) :=
  ∑ y, decay r x y * (f x-f y)^2

theorem fee_nn (r : ℝ) (f : Cell L H → ℝ) (x : Cell L H) : 0 ≤ fee r f x :=
  sum_nonneg fun _ _ => mul_nonneg (decay_pos ..).le (sq_nonneg _)

theorem base_cost (u : Cell L H) (hr : 0 < r) (hR : 1 ≤ R) (hn : 0 < n) :
    ∑ x, fee r (base u R n) x ≤ 1176 * moment r / n := by
  have hp : (0:ℝ) < n := by positivity
  have he : ∑ x, fee r (base u R n) x =
      cross r (stack u R n) (stack u R n) / (n:ℝ)^2 := by
    simp only [fee,cross,stack,base,← sub_div,div_pow]
    simp only [sq,← mul_div_assoc,← sum_div]
  rw [he,div_le_div_iff₀ (by positivity) hp]
  linarith only [mul_le_mul_of_nonneg_right (stack_bound u hr hR n) hp.le]

def transmit (f : Cell L H → ℝ) (i : Orb (Cell L H)) := 1-f i.1 ^ 2

omit [NeZero L] [NeZero H] in
theorem transmit_ok {f : Cell L H → ℝ} (h : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    (i : Orb (Cell L H)) : transmit f i ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by unfold transmit; nlinarith [(h i.1).1,(h i.1).2],sub_le_self _ (sq_nonneg _)⟩

theorem base_loss (u : Cell L H) (hR : 1 ≤ R) (n : ℕ) :
    ∑ i, (1-transmit (base u R n) i ^ 2) ≤ 98 * (2*shell R n)^2 := by
  have hp := zero_lt_one.trans_le hR
  let I := inside u (2*shell R n)
  have hs (x) : ∑ i : Fin 2, (1-transmit (base u R n) (x,i) ^ 2) ≤ if x ∈ I then 2 else 0 := by
    by_cases hx : x ∈ I
    · simp only [hx,ite_true,Fin.sum_univ_two]
      linarith [sq_nonneg (transmit (base u R n) (x,0)),sq_nonneg (transmit (base u R n) (x,1))]
    · simp [hx,transmit,base_off hp hx]
  rw [Fintype.sum_prod_type]
  apply (sum_le_sum (s := univ) fun x _ => hs x).trans
  rw [← sum_filter,show univ.filter (· ∈ I) = I by ext; simp,sum_const,nsmul_eq_mul]
  linarith only [inside_card u (by linarith [shell_ge hp.le n] : 1 ≤ 2*shell R n)]

end FCI.Box.Screen
