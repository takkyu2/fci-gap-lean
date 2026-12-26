module

public import FCI.RouteScale

/-!
# Summable discarded fractions and lengths of padded paths
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Routing

set_option exponentiation.threshold 4096

variable {u b t k : ℕ}

private theorem line {s : ℝ} (hs : 32768 ≤ s) : 2*s^80+1 ≤ s^84 := by
  have h₁ : 1 ≤ s := by linarith
  have h₂ : 1 ≤ s^80 := one_le_pow₀ h₁
  have h₃ : 3 ≤ s^4 := le_trans (by linarith : 3 ≤ s) (le_self_pow₀ h₁ (by decide))
  calc
    _ ≤ 3*s^80 := by linarith
    _ ≤ s^4*s^80 := by gcongr
    _ = _ := by rw [← pow_add]

theorem loss_bound (hb : 32768 ≤ b) (hk : k ≤ b^1664) :
    loss (b^984) (b^80) k + 2*((b^3:ℕ):ℝ)/(b^40:ℕ) ≤ 1/(b:ℝ)^2 := by
  have hs : (32768:ℝ) ≤ b := by exact_mod_cast hb
  have h₁ : (1:ℝ) ≤ b := by linarith
  have h₀ : (0:ℝ) < b := by linarith
  have he : (k:ℝ) ≤ (b:ℝ)^1664 := by exact_mod_cast hk
  have hp : prob (b^984) (b^80) ≤ 1/(b:ℝ)^900 := by
    unfold prob
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact (mul_le_mul_of_nonneg_right (line hs) (by positivity)).trans_eq (by rw [← pow_add])
  have hp' := prob_pos (show 0 < b^984 by have : 0 < b := by omega
                                          positivity) (b^80)
  have h₂ := line hs
  unfold loss
  push_cast
  calc
    _ ≤ (b:ℝ)^1664*(1/(b:ℝ)^900)^2 + 1/(b:ℝ)^900 *
        ((b:ℝ)^1664*(1/(b:ℝ)^900)+(b:ℝ)^84) + 2*(b:ℝ)^3/(b:ℝ)^40 := by gcongr
    _ = 2/(b:ℝ)^136 + 1/(b:ℝ)^816 + 2/(b:ℝ)^37 := by field_simp; ring
    _ ≤ 2/(b:ℝ)^3 + 1/(b:ℝ)^3 + 2/(b:ℝ)^3 := by gcongr <;> norm_num
    _ ≤ 1/(b:ℝ)^2 := by field_simp; linarith

def fee (b : ℕ) := 1/(b:ℝ)^1028
def spend (p : List ℕ) := (p.map fee).sum
def debit (u b : ℕ) := 2/(u:ℝ) - 1/(b:ℝ)
def front (b : ℕ) := List.replicate (b^40) b ++ stripPlan b (b^40) (b^984)
def stage (b : ℕ) (p : List ℕ) := front b ++ (p ++ List.replicate (span b) b)

@[simp] theorem spend_nil : spend [] = 0 := rfl

@[simp] theorem spend_append (p q : List ℕ) : spend (p++q) = spend p + spend q := by
  simp [spend]

@[simp] theorem spend_replicate (b n : ℕ) :
    spend (List.replicate n b) = (n:ℝ)*fee b := by
  simp [spend,List.sum_replicate]

theorem stage_cost (hb : 32768 ≤ b) (p : List ℕ) :
    spend (stage b p) ≤ spend p + 1/(b:ℝ)^2 := by
  have hs : (32768:ℝ) ≤ b := by exact_mod_cast hb
  have h₁ : (1:ℝ) ≤ b := by linarith
  have h₀ : (0:ℝ) < b := by linarith
  have he : (b:ℝ)^40 ≤ (b:ℝ)^1024 := pow_le_pow_right₀ h₁ (by decide)
  have ht : (12:ℝ) ≤ (b:ℝ)^2 := by nlinarith
  have h : 12*(b:ℝ)^1024*fee b ≤ 1/(b:ℝ)^2 := by
    unfold fee
    field_simp
    exact ht
  simp only [stage,front,stripPlan,span,spend_append,spend_replicate,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat,← pow_add]
  linarith only [h,mul_le_mul_of_nonneg_right he (show 0 ≤ fee b by unfold fee; positivity)]

theorem stage_mem {p : List ℕ} : k ∈ stage b p → k = b ∨ k ∈ p := by
  simp only [stage,front,stripPlan,List.mem_append,List.mem_replicate]
  tauto

theorem debit_nonneg (hu : 0 < u) (hb : u ≤ b) : 0 ≤ debit u b := by
  have h : 1/(b:ℝ) ≤ 1/u := by gcongr
  unfold debit
  exact sub_nonneg.mpr (h.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity)))

theorem debit_next (ht : 0 < t) (hb : t < b) :
    debit u t + 1/(b:ℝ)^2 ≤ debit u b := by
  have h : (t:ℝ)+1 ≤ b := by exact_mod_cast hb
  have hh : (t:ℝ) ≤ b := by linarith
  have hk : (0:ℝ) < b := by linarith
  have hs : 1/(b:ℝ)^2 + 1/b ≤ 1/t := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left h hk.le,hh]
  unfold debit
  linarith

end FCI.Routing
