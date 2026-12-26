module

public import FCI.Lanes

/-!
# Displacements for alignment, horizontal transit and final vertical shift
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Routing

set_option exponentiation.threshold 4096

namespace Lanes

variable {W : ℕ} {p q : Point} {i j a : Fin W}

def start (p : Point) (j a : Fin W) : Point := if j = a then p else gate p j a
def align (p : Point) (j a : Fin W) : Point := if j = a then (0,tier W p-p.2) else 0
def waitAt (p : Point) (j a : Fin W) : Point := if j = a then (p.1,tier W p) else gate p j a
def transit (j a : Fin W) : Point := if j = a then (reach W,0) else 0
def rise (a : Fin W) : Point := (0,lift a)

theorem aligned (p : Point) (j a : Fin W) : start p j a + align p j a = waitAt p j a := by
  have h := tier_band (Nat.zero_le _ |>.trans_lt j.isLt) p
  by_cases he : j = a
  · ext <;> simp [start,he,align,waitAt]
    omega
  · simp [start,he,align,waitAt]

theorem arrived (p : Point) (j a : Fin W) : waitAt p j a + transit j a = gate p j a := by
  by_cases he : j = a
  · ext <;> simp [waitAt,transit,he,gate,level_eq]
  · simp [waitAt,transit,he]

theorem risen (p : Point) (j a : Fin W) : gate p j a + rise a = target p j := by
  ext <;> simp [gate,rise,target,(level_band p j a).2.2]

theorem room (W : ℕ) : 24*W^1024 ≤ span (2*W) := by
  unfold span
  have hb : 3 ≤ 2^1024 := le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_right (by decide) (by decide))
  rw [mul_pow]
  have := Nat.mul_le_mul_right (W^1024) hb
  omega

theorem fit (h : 32768 ≤ W) (hp : InBox (span W) p) (j a : Fin W) :
    InBox (span (2*W)) (waitAt p j a) ∧ InBox (span (2*W)) (gate p j a) ∧
    InBox (span (2*W)) (target p j) := by
  have hs := room W
  have hu := (tier_band (by omega : 0 < W) p).2
  have hv := (level_band p j a).2.1
  have hr := lift_band j
  have hc : W^5 ≤ W^1024 := Nat.pow_le_pow_right (by omega) (by decide)
  simp only [InBox,span] at hp
  simp only [InBox,waitAt,gate,target,reach]
  split <;> omega

theorem local_gap (h : 32768 ≤ W) : 3*W^5+2*(2*W)^2 ≤ W^40 := by
  have hc : 4*W^5 ≤ W^40 := calc
    _ ≤ W*W^5 := Nat.mul_le_mul_right _ (by omega)
    _ = W^6 := (pow_succ' ..).symm
    _ ≤ W^40 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₁ : W^4 ≤ W^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have := wide h
  omega

theorem band_close (h : 32768 ≤ W) {m n : Point} {r : ℕ}
    (hp : m.1 = p.1+r ∧ p.2 ≤ m.2 ∧ m.2 ≤ p.2+3*W^5)
    (hq : n.1 = q.1+r ∧ q.2 ≤ n.2 ∧ n.2 ≤ q.2+3*W^5)
    (he : Near (2*(2*W)^2) m n) :
    Near (W^40) p q := by
  have := local_gap h
  simp only [Near,Close] at he ⊢
  omega

end Lanes

end FCI.Routing
