module

public import FCI.OutsideVacuum
public import FCI.OpLimit

/-!
# Operator-norm estimates from local testing

A charge-weighted estimate is tested in a region where the operator can
be approximated. The radius of that region can grow with time.
-/

@[expose] public section
noncomputable section
namespace FCI.Fock
open Cooling

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : Finset ι} {A Y : BOp ι} {b c : ℝ}

def TestCost (A : BOp ι) (c b : ℝ) :=
  ∀ v, |val A v| ≤ c*‖v‖^2 + b*countIn Finset.univ v

theorem TestCost.local_form (ha : TestCost A c b) (hb : 0 ≤ b) (hy : Supported S 0 Y) :
    BoundedBy Y (‖A-Y‖ + c + b*S.card) := by
  apply hy.occupation_bound hb
  intro v
  have he := val_bound (A-Y) v
  rw [val_sub] at he
  have hl : |val Y v| ≤ |val A v - val Y v| + |val A v| := by
    rw [abs_sub_comm]
    simpa only [sub_add_cancel] using abs_add_le (val Y v-val A v) (val A v)
  rw [add_mul]
  exact hl.trans ((add_le_add he (ha v)).trans_eq (add_assoc _ _ _).symm)

theorem TestCost.local_norm (ha : TestCost A c b) (hi : TestCost (Complex.I • A) c b)
    (hc : 0 ≤ c) (hb : 0 ≤ b) (hy : Supported S 0 Y) :
    ‖A‖ ≤ 3*‖A-Y‖ + 2*(c+b*S.card) := by
  have h := hi.local_form hb (hy.smul Complex.I)
  rw [← smul_sub,norm_smul,Complex.norm_I,one_mul] at h
  have hh := (ha.local_form hb hy).norm_le h (by positivity)
  linarith only [hh,norm_le_norm_sub_add A Y]

end FCI.Fock

namespace FCI.Box
open Fock Cooling Real

variable {L H : ℕ} [NeZero L] [NeZero H] {p : Pulse (Space L H)}
    {γ a C t s : ℝ}

structure RateBound (p : Pulse (Space L H)) (C : ℝ) : Prop where
  nn : 0 ≤ C
  le : ∀ v, val p.rate v ≤ C * countIn Finset.univ v

omit [NeZero L] [NeZero H] in
theorem RateBound.difference (h : RateBound p C) (hp : Pulse.Gapped p γ a)
    (ht : 0 ≤ t) (hs : t ≤ s) (X : EndC L H) :
    TestCost (p.run s X - p.run t X) (exp (-(a/2*t))*(‖X‖+‖X‖))
      (exp (-(a/2*t))*(2*(‖X‖+‖X‖)/γ)*C) := by
  intro v
  rw [val_sub]
  refine (hp.tail ht hs X v).trans ?_
  rw [Pulse.budget,mul_add,← mul_assoc, mul_assoc _ C]
  refine add_le_add le_rfl ?_
  have hg := hp.pos
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.le v)
    (by positivity)) (exp_pos _).le

end FCI.Box
