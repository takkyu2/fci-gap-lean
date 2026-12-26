module

public import FCI.Addresses

/-!
# Separated horizontal lanes for transporting selected labels past the guards
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Routing

set_option exponentiation.threshold 4096

namespace Lanes

variable {W : ℕ} {p q : Point} {i j a : Fin W}

def reach (W : ℕ) := 12*W^1024
def tier (W : ℕ) (p : Point) := (p.2/W^5+2)*W^5
def lift (j : Fin W) := j.val*W^4
def level (p : Point) (j a : Fin W) := tier W p + lift j - lift a
def gate (p : Point) (j a : Fin W) : Point := (p.1+reach W,level p j a)
def target (p : Point) (j : Fin W) : Point := (p.1+reach W,tier W p+lift j)

theorem tier_band (h : 0 < W) (p : Point) :
    p.2+W^5 ≤ tier W p ∧ tier W p ≤ p.2+2*W^5 := by
  have he := Nat.mod_add_div p.2 (W^5)
  rw [Nat.mul_comm (W^5) (p.2/W^5)] at he
  have hl := Nat.mod_lt p.2 (pow_pos h 5)
  rw [tier,add_mul]
  generalize p.2 % W^5 = e at he hl
  omega

theorem lift_band (j : Fin W) : lift j + W^4 ≤ W^5 := by
  simpa only [lift,Nat.succ_mul,pow_succ' W 4] using Nat.mul_le_mul_right (W^4) j.isLt

theorem lift_lt (i j : Fin W) (h : i < j) : lift i + W^4 ≤ lift j := by
  simpa only [lift,Nat.succ_mul] using Nat.mul_le_mul_right (W^4) (show i.val+1 ≤ j.val from h)

theorem level_band (p : Point) (j a : Fin W) :
    p.2 ≤ level p j a ∧ level p j a ≤ p.2+3*W^5 ∧
    level p j a + lift a = tier W p + lift j := by
  have ht := tier_band (Nat.zero_le _ |>.trans_lt j.isLt) p
  have hh := lift_band j
  have ha := lift_band a
  unfold level
  omega

theorem level_eq (p : Point) (a : Fin W) : level p a a = tier W p := by simp [level]

theorem wide (h : 32768 ≤ W) : 2*(2*W)^2 < W^4 := by
  have h₁ : 9*W^2 ≤ W^4 := calc
    _ ≤ W*W^2 := Nat.mul_le_mul_right _ (by omega)
    _ = W^3 := (pow_succ' ..).symm
    _ ≤ W^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₂ : 0 < W^2 := pow_pos (by omega) _
  rw [mul_pow]
  omega

theorem different (h : 32768 ≤ W) (hne : j ≠ a) :
    ¬Close (2*(2*W)^2) (tier W p) (level q j a) := by
  intro he
  have hs := wide h
  have hj := lift_band j
  have ha := lift_band a
  have hh := (level_band q j a).2.2
  have hl {x y : Point} (hx : x.2/W^5 < y.2/W^5) :
      tier W x + W^5 ≤ tier W y := by
    unfold tier
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold Close at he
  rcases lt_trichotomy (p.2/W^5) (q.2/W^5) with hq|hq|hq
  · have := hl (x := p) (y := q) hq; omega
  · have ht : tier W p = tier W q := by rw [tier,tier,hq]
    rcases lt_or_gt_of_ne hne with hj|hj
    · have := lift_lt _ _ hj; omega
    · have := lift_lt _ _ hj; omega
  · have := hl (x := q) (y := p) hq; omega

end Lanes

end FCI.Routing
