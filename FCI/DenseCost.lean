module

public import FCI.DensePay

/-!
# A uniform cost including the boundary of the implanted box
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

def Design.price (d : Design r δ) : ℝ :=
  4*(Patch.loss d.R.P d.τ+48*ratePrice d.τ)*d.c^16*d.R.budget/d.τ

theorem Design.price_pos (d : Design r δ) : 0 < d.price := by
  have ht := d.pos
  have hc := zero_lt_one.trans_le d.one
  have hr := zero_lt_one.trans_le (price_ge d.τ)
  have hl := Patch.loss_nn d.R.P ht
  have hb := d.R.budget_pos
  unfold price
  positivity

theorem count (hf : Motion.Chart L H M B) (ht : d.T ≤ B) (hj : B = 2^j)
    (hn : n < N) (hm : L*H = 3*N) (ha : Many L H N n t r δ B d.m b l S X v) :
    (S.card:ℝ) ≤ d.price*l^16*((N-(n:ℝ))+(L+(H:ℝ))) := by
  obtain ⟨W,D,J,hD,hJ,h⟩ := host hf.large hj (d.entropy.trans (Nat.cast_le.mpr ht)) d.pos
  have : NeZero D := ⟨hD.ne'⟩
  obtain ⟨_,_,_,hwD,_⟩ := sizes h
  obtain ⟨p,hp⟩ := d.bath (ht.trans (sizes h).1) hwD hJ
  have hw := window h ht ha.one ha.start ha.stop
  obtain ⟨s,hs,hcard,hi,y,hr⟩ := packed h hf hw ha
  have he := pay h hf ht hw hp hn hm hs hi hr ha
  unfold Design.price
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ d.pos]
  rw [mul_pow] at he
  have hk : (S.card:ℝ) ≤ 4*s.card := by exact_mod_cast hcard
  linarith only [he,mul_le_mul_of_nonneg_left hk d.pos.le]

end FCI.Box.Dense
