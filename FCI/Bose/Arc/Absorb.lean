module

public import FCI.Bose.Arc.DenseTests

/-!
# Absorbing the perimeter using the dense branch of the counting alternative
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc.Dense
open Box Cooling Fock Screen Routing
open Box.Patch (embed orb guardLoss range_choice Stretches stretch)
open Box.Motion (place natural project_point grid_apart spacing spacing_sq guard_size ratePrice price_ge)
open Box.Dense (Host sizes dimensions embedding retain)
set_option exponentiation.threshold 12000

section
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
    (hn : n < N) (hm : L*H = 2*N) (ha : Many L H N n t r δ B d.m b l S X v) :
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
end

section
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
    (ht : d.T+⌈4*d.price⌉₊ ≤ B) (hj : B = 2^j) (hn : n < N) (hm : L*H = 2*N)
    (ha : Many L H N n t r δ B d.m b l S X v)
    (hs : score L H N n t r q*l^16 ≤ C*S.card) :
    score L H N n t r q ≤ 2*C*d.price*(N-(n:ℝ)) := by
  have hk := count hf (by omega : d.T ≤ B) hj hn hm ha
  have h := perimeter hf (by omega : ⌈4*d.price⌉₊ ≤ B) ha
  apply le_of_mul_le_mul_right _ (pow_pos (zero_lt_one.trans_le ha.one) 16)
  linarith only [hs,mul_le_mul_of_nonneg_left hk (zero_le_one.trans hc),
    mul_le_mul_of_nonneg_left h (zero_le_one.trans hc)]
end

end FCI.Bose.Canonical.Arc.Dense
