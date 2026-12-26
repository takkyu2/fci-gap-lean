module

public import FCI.Bose.Relax.Ceiling
public import FCI.LocalMixing

/-!
# Using vacuum tests to bound local differences in operator norm
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Relax
open Box Screen Cooling
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : Finset ι} {A Y : Bounded ι} {b c : ℝ}

def TestCost (A : Bounded ι) (c b : ℝ) :=
  ∀ (S : Finset ι) v, EmptyOff S v → |val A v| ≤ c*‖v‖^2 + b*(S.card*‖v‖^2)

theorem TestCost.local_form (ha : TestCost A c b) (_hb : 0 ≤ b) (hy : Supported S 0 Y) :
    BoundedBy Y (‖A-Y‖ + c + b*S.card) := by
  apply hy.test
  intro v hv
  have he := val_bound (A-Y) v
  rw [val_sub] at he
  have hl : |val Y v| ≤ |val A v - val Y v| + |val A v| := by
    rw [abs_sub_comm]
    simpa only [sub_add_cancel] using abs_add_le (val Y v-val A v) (val A v)
  exact hl.trans ((add_le_add he (ha S v hv)).trans_eq (by ring))

theorem TestCost.local_norm (ha : TestCost A c b) (hi : TestCost (Complex.I • A) c b)
    (hc : 0 ≤ c) (hb : 0 ≤ b) (hy : Supported S 0 Y) :
    ‖A‖ ≤ 3*‖A-Y‖ + 2*(c+b*S.card) := by
  have h := hi.local_form hb (hy.smul Complex.I)
  rw [← smul_sub,norm_smul,Complex.norm_I,one_mul] at h
  have hh := (ha.local_form hb hy).norm_le h (by positivity)
  linarith only [hh,norm_le_norm_sub_add A Y]

variable {L H : ℕ} [NeZero L] [NeZero H] {p : Pulse (Chamber L H)}
    {γ a C t s : ℝ}

structure RateBound (p : Pulse (Chamber L H)) (C : ℝ) : Prop where
  nn : 0 ≤ C
  le : ∀ (S : Finset (Canonical.SiteId L H)) v, EmptyOff S v → val p.rate v ≤ C * (S.card*‖v‖^2)

omit [NeZero L] [NeZero H] in
theorem RateBound.difference (h : RateBound p C) (hp : Pulse.Gapped p γ a)
    (ht : 0 ≤ t) (hs : t ≤ s) (X : Action L H) :
    TestCost (p.run s X - p.run t X) (exp (-(a/2*t))*(‖X‖+‖X‖))
      (exp (-(a/2*t))*(2*(‖X‖+‖X‖)/γ)*C) := by
  intro S v hv
  rw [val_sub]
  refine (hp.tail ht hs X v).trans ?_
  rw [Pulse.budget,mul_add,← mul_assoc, mul_assoc _ C]
  refine add_le_add le_rfl ?_
  have hg := hp.pos
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.le S v hv)
    (by positivity)) (exp_pos _).le

end FCI.Bose.Relax
