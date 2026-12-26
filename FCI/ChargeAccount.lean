module

public import FCI.TwoStage
public import FCI.Spectrum

/-!
# The extensive quantities in the full unprojected Fock space

No normalization by the volume or by the probability of a contact is made.
We allow finite sums of unnormalised pure states, including different charges.
-/

@[expose] public section
noncomputable section
open Module Real Finset MeasureTheory
namespace FCI.Box
open Fock Refill _root_.FCI.Frame

variable {L H N A m : ℕ}

structure Region (A m L H N : ℕ) : Prop where
  size : min L H = m
  /-- Positive A bounds the aspect ratio. Zero admits every aspect ratio. -/
  width : A = 0 ∨ max L H ≤ A*m
  filling : L*H = 3*N
  large : 36 < L*H

def excessCost (t : Twist) (v : Space L H) :=
  energy (dΓ (1-lower L H t)) v

def aux (t : Twist) (v : Space L H) := excessCost t v + contact t v

def residual (t : Twist) (v : Space L H) :=
  excessCost t v + samples (lower L H t) v

def signed (N : ℕ) (v : Space L H) := deficit N v - surplus N v

def tripleDensity (t : Twist) (v : Space L H) (z : ℂ) : ℝ :=
  exp (-3*‖z‖^2) * ‖Jets.triple (row t) v z‖^2

def tripleCost (t : Twist) (v : Space L H) : ℝ :=
  3 / π * ∫ z in tile L H 0, tripleDensity t v z

theorem triple_nn (t : Twist) (v : Space L H) : 0 ≤ tripleCost t v :=
  mul_nonneg (by positivity) (integral_nonneg (fun _ =>
    mul_nonneg (exp_pos _).le (sq_nonneg _)))

theorem signed_le (N : ℕ) (v : Space L H) : signed N v ≤ deficit N v :=
  sub_le_self _ (sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

variable [NeZero L] [NeZero H]

theorem upper_nn (t : Twist) (v : Space L H) : 0 ≤ excessCost t v :=
  (lower_proj t).compl.nonneg _

theorem aux_nn (t : Twist) (v : Space L H) : 0 ≤ aux t v :=
  add_nonneg (upper_nn t v) (contact_nonneg t v)

theorem residual_nn (t : Twist) (v : Space L H) : 0 ≤ residual t v :=
  add_nonneg (upper_nn t v) (samples_nonneg _ _)

theorem residual_le (t : Twist) (v : Space L H) :
    residual t v ≤ 7 * energy (bare (hopping L H t)) v := by
  have hu := upper_nn t v
  unfold residual excessCost at *
  linarith [parent_bound t v]

def census (N : ℕ) (t : Twist) {n : ℕ} (v : Fin n → Space L H) : Account where
  energy := ∑ i, aux t (v i)
  deficit := ∑ i, signed N (v i)
  error := ∑ i, residual t (v i)
  triple := ∑ i, tripleCost t (v i)
  energy_nn := sum_nonneg fun _ _ => aux_nn _ _
  error_nn := sum_nonneg fun _ _ => residual_nn _ _
  triple_nn := sum_nonneg fun _ _ => triple_nn _ _

def feasible (A m : ℕ) (p : Account) :=
  ∃ (L H N : ℕ) (_ : NeZero L) (_ : NeZero H), Region A m L H N ∧
    ∃ (t : Twist) (n : ℕ) (v : Fin n → Space L H), p = census N t v

def ChargeBound (A m₀ : ℕ) (b : ℝ) :=
  ∀ m ≥ m₀, ∀ (L H N : ℕ) [NeZero L] [NeZero H], Region A m L H N →
     ∀ t (v : Space L H), -b * aux t v ≤ signed N v

omit [NeZero L] [NeZero H] in
theorem ChargeBound.feasible {m₀ : ℕ} {b : ℝ} (h : ChargeBound A m₀ b) :
    ∀ m ≥ m₀, ∀ p, Box.feasible A m p → -b*p.energy ≤ p.deficit := by
  rintro m hm _ ⟨L,H,N,hL,hH,hr,t,n,v,rfl⟩
  simp only [census,mul_sum]
  exact sum_le_sum fun i _ => h m hm L H N hr t (v i)

omit [NeZero L] [NeZero H] in
theorem signed_of_bound {k : ℝ} (hb : Bound (feasible A) Account.error k) :
    ∃ C > 0, ∃ m₀, ∀ m ≥ m₀, ∀ (L H N : ℕ) [NeZero L] [NeZero H], Region A m L H N →
      ∀ t (v : Space L H), k * aux t v ≤ signed N v + C * residual t v := by
  obtain ⟨C,m₀,hC,h⟩ := hb
  refine ⟨C,hC,m₀,fun m hm L H N hL hH hr t v => ?_⟩
  have hh : feasible A m (census N t (fun _ : Fin 1 => v)) :=
    ⟨L,H,N,inferInstance,inferInstance,hr,t,1,_,rfl⟩
  simpa [census] using h m hm _ hh

end FCI.Box
