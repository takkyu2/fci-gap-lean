module

public import FCI.LocalWord

/-!
# A single test followed by patch replacement

All bounds are homogeneous and include zero-probability outcomes.
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Box
open Fock

variable {L H N : ℕ} [NeZero L] [NeZero H] {P : Envelope}
    {x y u : Cell L H} {fs ds : Word L H} {t : Twist} {S : Finset (Cell L H)}

def qword (fs : Word L H) (v : Space L H) := ‖word fs v‖^2

structure Shot (P : Envelope) (t : Twist) (N : ℕ) (u : Cell L H)
    (S : Finset (Cell L H)) (ds : Word L H) where
  c : ℝ
  g : Space L H
  active : Active P u u ds
  coeff : c ∈ Set.Icc 0 1
  test : CompleteTest (word ds) c P.τ
  ground_mem : g ∈ ground L H t N
  unit : ‖g‖ = 1
  supply : ∀ v,
    ∑ i, signed N (changePatch (word ds) c P.τ (sites S) g v i) ≤ signed N v -
      P.τ * ((S.card / (3:ℝ) - ds.length) * ‖word ds v‖^2 - countIn (sites S) (word ds v))

namespace Shot

def make (t : Twist) (hm : L*H = 3*N) (hs : 36 < L*H)
    (S : Finset (Cell L H)) (h : Active P u u ds) (k : Scaled (word ds)) :
    Shot P t N u S ds := by
  let c := (h.outcome k).choose
  have hc := (h.outcome k).choose_spec
  have he := supply_charge hm hs t S hc.2 P.τpos.le
  exact ⟨c,he.choose,h,⟨hc.1.1,hc.1.2.trans P.τle⟩,hc.2,he.choose_spec.1,
    he.choose_spec.2.1,he.choose_spec.2.2⟩

variable (a : Shot P t N u S ds)

def act : Drive (Orb (Cell L H)) := change (changePatch (word ds) a.c P.τ (sites S) a.g)

theorem rule : MinimumRule a.act :=
  change_rule (a.test.patch_norm P.τpos.le _ a.unit)

theorem charge (v : Space L H) :
    a.act (signed N) v ≤
      -P.τ * ((S.card / (3:ℝ) - ds.length) * qword ds v - countIn (sites S) (word ds v)) := by
  apply sub_le_iff_le_add.mpr
  rw [neg_mul,neg_add_eq_sub]
  exact a.supply v

theorem split (ha : Active P x y fs) (v : Space L H) :
    |a.act (qword fs) v -
        P.τ * (afterSwap (sites S) fs (word ds v) a.g - ‖word fs (word ds v)‖^2)| ≤
    P.missCost * P.reach x y u * (qword fs v + qword ds v) := by
  have he : a.act (qword fs) v = ‖word fs (miss (word ds) a.c v)‖^2 +
      P.τ * afterSwap (sites S) fs (word ds v) a.g - ‖word fs v‖^2 :=
    congrArg (· - ‖word fs v‖^2)
      (change_apply (L := word ds) (c := a.c) P.τpos.le (sites S) v a.g
        (Regular.op (word fs)).scale)
  rw [he,show ‖word fs (word ds v)‖ = ‖word ds (word fs v)‖ from norm_words ..,
    ← a.test (word fs v),show ∀ a b c d t : ℝ, a+t*b-(c+t*d)-t*(b-d) = a-c by
      intros; ring]
  exact miss_square P.Mge P.Bpos.le (P.reach_range ..) ha.bounded a.active.bounded
    ha.length a.active.length a.coeff P.τpos.le a.test (ha.pairing a.active) v

theorem outer (ha : Active P x y fs) (v : Space L H) :
    |a.act (qword fs) v| ≤ P.missCost * P.reach x y u * (qword fs v + qword ds v) +
      P.swapCost * P.tail x y S * qword ds v := by
  have hs := swap_external P.Mge (mul_nonneg (mul_nonneg (by norm_num) P.Cpos.le)
    (P.tail_nn ..)) ha.bounded ha.length (ha.tail S) a.unit (word ds v)
  apply (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans (a.split ha v))).trans
  apply add_le_add_right
  rw [abs_mul,abs_of_pos P.τpos,Envelope.swapCost,mul_assoc (2*clipPrice P.M)]
  exact (mul_le_of_le_one_left (abs_nonneg _) P.τle).trans hs

theorem inside (ha : Active P x x fs) (hg : word fs a.g = 0) (v : Space L H) :
    a.act (qword fs) v ≤ P.missCost * P.reach x x u * (qword fs v + qword ds v) +
      P.swapCost * P.wall x S * qword ds v := by
  rw [Envelope.wall]
  split
  · have ht := ha.tail Sᶜ
    rw [← sites_compl] at ht
    have hs := swap_internal P.Mge (mul_nonneg (mul_nonneg (by norm_num) P.Cpos.le)
      (P.tail_nn ..)) ha.bounded ha.length ht a.unit hg (word ds v)
    apply (sub_le_iff_le_add.mp (abs_le.mp (a.split ha v)).2).trans
    apply add_le_add_right
    rw [Envelope.swapCost,mul_assoc (2*clipPrice P.M)]
    exact (mul_le_mul_of_nonneg_left hs P.τpos.le).trans
      (mul_le_of_le_one_left (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (clipPrice_nn P.Mpos.le)) (mul_nonneg (mul_nonneg (by norm_num) P.Cpos.le)
        (P.tail_nn ..))) (sq_nonneg _)) P.τle)
  · exact (abs_le.mp (a.outer ha v)).2

end Shot

end FCI.Box
