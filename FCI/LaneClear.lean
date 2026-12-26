module

public import FCI.LaneShift

/-!
# Nonintersection for every intermediate time of the label routing
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Routing

set_option exponentiation.threshold 4096

namespace Lanes

variable {W : ℕ} {p q : Point} {i j a : Fin W}
variable {b : Fin W} {k : ℕ}

theorem align_bounds (h : 32768 ≤ W) (p : Point) (j a : Fin W) :
    (align p j a).1 ≤ 2*W^5 ∧ (align p j a).2 ≤ 2*W^5 := by
  have hu := (tier_band (by omega : 0 < W) p).2
  unfold align
  split <;> simp
  omega

theorem near_align (h : 32768 ≤ W) (hp : InBox (span W) p) (hq : InBox (span W) q)
    (ha : Near (W^40) p q → p = q)
    (he : Near (2*(2*W)^2) (start p i a + clip k (align p i a))
      (start q j b + clip k (align q j b))) : align p i a = align q j b := by
  have hx := wide h
  have hc : W^4 ≤ W^1024 := Nat.pow_le_pow_right (by omega) (by decide)
  have hd := local_gap h
  have ht := (tier_band (by omega : 0 < W) p).2
  have hu := (tier_band (by omega : 0 < W) q).2
  simp only [InBox,span] at hp hq
  by_cases hi : i = a <;> by_cases hj : j = b <;>
    simp only [Near,Close,start,align,hi,hj,gate,ite_true,ite_false,reach,clip,
      Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero] at he ⊢
  · rw [ha (by simp only [Near,Close]; omega)]
  · omega
  · omega

theorem near_transit (h : 32768 ≤ W)
    (he : Near (2*(2*W)^2) (waitAt p i a + clip k (transit i a))
      (waitAt q j b + clip k (transit j b))) :
    transit i a = transit j b := by
  have hh := he.2
  by_cases hi : i = a <;> by_cases hj : j = b <;>
    simp [waitAt,transit,hi,hj,gate,clip] at hh ⊢
  · exact (different h hj hh).elim
  · exact (different (p := q) (q := p) h hi ⟨hh.2,hh.1⟩).elim

theorem rise_band (j a : Fin W) (p : Point) (k : ℕ) :
    let y := gate p j a + clip k (rise a)
    y.1 = p.1+reach W ∧ p.2 ≤ y.2 ∧ y.2 ≤ p.2+3*W^5 := by
  have h := (tier_band (Nat.zero_le _ |>.trans_lt j.isLt) p).2
  have ha := level_band p j a
  have hj := lift_band j
  simp only [gate,rise,clip,Prod.fst_add,Prod.snd_add]
  omega

theorem near_rise (h : 32768 ≤ W) (ha : Near (W^40) p q → a = b)
    (he : Near (2*(2*W)^2) (gate p i a + clip k (rise a))
      (gate q j b + clip k (rise b))) : rise a = rise b :=
  congrArg rise (ha (band_close h (rise_band ..) (rise_band ..) he))

end Lanes

end FCI.Routing
