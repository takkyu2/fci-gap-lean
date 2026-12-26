module

public import FCI.Cert.Sound
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.FieldSimp

/-!
# Paying for the first 26 relative modes with a local pair test

These inequalities refer to the retained part of (14). They use the original
weights at 255/256. Each coefficient includes the centre-of-mass factor 1/2.
-/

@[expose] public section
open Finset

namespace FCI.Cert

theorem fact_eq (n : Nat) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fact, Nat.factorial_succ, ih]

theorem binom_eq (n k : Nat) : binom n k = n.choose k := by
  by_cases h : k ≤ n
  · simp only [binom, ite_eq_left h, fact_eq, Nat.choose_eq_factorial_div_factorial h]
  · simp [binom, h, Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]

def wDen : Nat := (256^73)^4

def wNum (p : Nat) : Int :=
  (wDen:Int) - 4 * (((256^(p+1):Nat):Int) - ((255^(p+1):Nat):Int))^4 *
    ((256^(72-p):Nat):Int)^4

def paid (d : Nat) : Int :=
  isum 73 fun p => wNum p * (binom p d : Int) * (2^(72-p):Nat)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem paid_check :
    (allN 73 fun p => decide (0 < wNum p ∧ wNum p < (wDen:Int))) = true ∧
    (allN 26 fun d => decide ((990307:Int) * wDen * 2^73 < 1000000 * paid d)) = true := by
  decide +kernel

noncomputable def weight (p : Nat) : ℝ := 1 - 4*(1-(255/256:ℝ)^(p+1))^4

private theorem clear {x y : ℝ} (hx : x ≠ 0) {p : Nat} (hp : p ≤ 72) :
    (x^73)^4 - 4*(x^(p+1)-y^(p+1))^4*(x^(72-p))^4 =
    (x^73)^4 * (1 - 4*(1-(y/x)^(p+1))^4) := by
  have he : x^73 = x^(p+1) * x^(72-p) := by
    rw [← pow_add, show p+1+(72-p) = 73 by omega]
  rw [he, div_pow]
  have hz := pow_ne_zero (p+1) hx
  generalize x^(p+1) = a at *
  generalize y^(p+1) = b at *
  generalize x^(72-p) = c at *
  field_simp

theorem weight_eq {p : Nat} (hp : p ≤ 72) : (wNum p : ℝ) = (wDen:ℝ)*weight p := by
  unfold wNum wDen weight
  push_cast
  have hh := clear (x := 256) (y := 255) (by norm_num) hp
  norm_num only at hh ⊢
  exact hh

theorem weight_bounds {p : Nat} (hp : p ≤ 72) : 0 < weight p ∧ weight p < 1 := by
  have h := of_decide_eq_true (of_allN paid_check.1 (show p < 73 by omega))
  have hd : (0:ℝ) < wDen := by unfold wDen; positivity
  have ha : (0:ℝ) < wNum p := by exact_mod_cast h.1
  have hb : (wNum p : ℝ) < wDen := by exact_mod_cast h.2
  rw [weight_eq hp] at ha hb
  exact ⟨pos_of_mul_pos_right ha hd.le, (mul_lt_mul_iff_right₀ hd).mp (by simpa using hb)⟩

theorem paid_eq (d : Nat) :
    (paid d : ℝ) = (wDen:ℝ)*2^73 *
      ∑ p ∈ range 73, weight p * p.choose d / 2^(p+1) := by
  rw [paid, isum_real, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hl : p ≤ 72 := Nat.le_of_lt_succ (mem_range.mp hp)
  simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, binom_eq, weight_eq hl]
  have he : (2:ℝ)^73 = 2^(72-p)*2^(p+1) := by
    rw [← pow_add, show 72-p+(p+1) = 73 by omega]
  rw [he]
  push_cast
  field_simp

theorem paid_bounds {d : Nat} (hd : d ≤ 25) :
    990307/1000000 <
      ∑ p ∈ range 73, weight p * p.choose d / 2^(p+1) := by
  have h := of_decide_eq_true (of_allN paid_check.2 (show d < 26 by omega))
  have ht : (990307:ℝ)*wDen*2^73 < 1000000 * (paid d : ℝ) := by exact_mod_cast h
  rw [paid_eq] at ht
  have hw : 0 < (wDen:ℝ)*2^73 := by unfold wDen; positivity
  apply (mul_lt_mul_iff_right₀ hw).mp
  linarith

end FCI.Cert
