module

public import FCI.DenseCost

/-!
# Absorbing the perimeter in the high-density branch
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Box.Dense
open Cooling Fock Screen Patch Motion Routing


set_option exponentiation.threshold 12000

variable {L H D B W J j M b m N n u : ℕ} {τ r l δ z a : ℝ}
variable [NeZero L] [NeZero H] {t : Twist} {S : Finset (Cell L H)}
    {X : Cell L H → EndC L H} {v : Space L H}
    {d : Design r δ}

theorem perimeter (hf : Motion.Chart L H M B) (ht : ⌈4*d.price⌉₊ ≤ B)
    (ha : Many L H N n t r δ B d.m b l S X v) :
    d.price*l^16*(L+(H:ℝ)) ≤ (S.card:ℝ)/2 := by
  have ht' : 4*d.price ≤ (B:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr ht)
  have hl := (pow_le_pow_right₀ ha.one (by decide : (16:ℕ) ≤ 2048)).trans ha.slow
  obtain ⟨hL,hH,_⟩ := dimensions hf
  have hL' : (L:ℝ) ≤ (B:ℝ)^1025 := by exact_mod_cast hL
  have hH' : (H:ℝ) ≤ (B:ℝ)^1025 := by exact_mod_cast hH
  have hp := d.price_pos
  have hb : (B:ℝ)^1027 ≤ S.card := by
    exact_mod_cast (Nat.pow_le_pow_right hf.pos (by decide : (1027:ℕ) ≤ 1664)).trans ha.count.le
  have h : 4*d.price*l^16*(L+(H:ℝ)) ≤ 2*S.card := calc
    _ ≤ (B:ℝ)*B*((B:ℝ)^1025+(B:ℝ)^1025) := by gcongr
    _ = 2*(B:ℝ)^1027 := by ring
    _ ≤ _ := by gcongr
  linarith only [h]

theorem absorb {q : ℕ} {C : ℝ} (hc : 1 ≤ C) (hf : Motion.Chart L H M B)
    (ht : d.T+⌈4*d.price⌉₊ ≤ B) (hj : B = 2^j) (hn : n < N) (hm : L*H = 3*N)
    (ha : Many L H N n t r δ B d.m b l S X v)
    (hs : Motion.score L H N n t r q*l^16 ≤ C*S.card) :
    Motion.score L H N n t r q ≤ 2*C*d.price*(N-(n:ℝ)) := by
  have hk := count hf (by omega : d.T ≤ B) hj hn hm ha
  have h := perimeter hf (by omega : ⌈4*d.price⌉₊ ≤ B) ha
  apply le_of_mul_le_mul_right _ (pow_pos (zero_lt_one.trans_le ha.one) 16)
  linarith only [hs,mul_le_mul_of_nonneg_left hk (zero_le_one.trans hc),
    mul_le_mul_of_nonneg_left h (zero_le_one.trans hc)]

end FCI.Box.Dense
