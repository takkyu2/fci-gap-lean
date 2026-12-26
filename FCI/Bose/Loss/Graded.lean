module

public import FCI.Bose.Loss.Channel

/-!
# Charge lost in a single dissipative branch
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Loss
open Canonical Cap Hol
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : ℕ}
    {i j : ι} {v w : Ket ι K} {s u : Config ι K} {S T : Finset ι}
    {d e : ℤ} {A B : Act ι K} {a b : ℝ}
variable {f g : ι → ℝ}

theorem mode_body (K : ℕ) (x : ι → ℂ) : Body univ 1 (mode K x) :=
  Body.sum fun i hi => .smul (x i) (down_body K hi)

theorem pair_body (K : ℕ) (x : ι → ℂ) : Body univ 2 (pair K x) := by
  have h := (mode_body K x).comp (mode_body K x)
  norm_num at h
  exact h.smul _

open Box Canonical Cap Hol
variable {L H k n : ℕ} [NeZero L] [NeZero H] {P : Envelope} {t : Twist}
     {x y : Cell L H}
    {r R ε : ℝ} {i j : SiteId L H}
open Screen
variable {G : Grid L H k t}
variable {p : Design}

def first (G : Grid L H k t) : G.ChannelId → ℕ :=
  Sum.elim (Sum.elim (fun _ => 2) (fun _ => 1)) (fun _ => 0)

omit [NeZero L] [NeZero H] in
theorem first_le (G : Grid L H k t) (z : G.ChannelId) : first G z ≤ 2 := by
  rcases z with (z|i)|i <;> simp [first]

omit [NeZero L] [NeZero H] in
theorem jump_body (p : Design) (z : p.Index L H t) :
    Body univ (first (p.net L H t) z) (p.jump L H t z) := by
  rcases z with (z|i)|i
  · simp only [Design.jump,joint,Grid.all,Grid.pairs,Rule.word,detect_scale,detect_two,
      first,Sum.elim_inl,Nat.cast_ofNat]
    exact (pair_body ..).smul _
  · simp only [Design.jump,joint,Grid.all,detect_one,first,Sum.elim_inl,Sum.elim_inr,Nat.cast_one]
    exact mode_body ..
  simp only [Design.jump,joint,first,Sum.elim_inr,Nat.cast_zero]
  exact mark_body _ (mem_univ _) _

namespace Buffer
variable (b : Buffer p ε)

def amount (z : b.Idx L H t) :=
  (b.wash ((p.net L H t).center z.1)).degree z.2 + first (p.net L H t) z.1

theorem amount_le (z : b.Idx L H t) : b.amount z ≤ b.chargeCap+2 :=
  Nat.add_le_add (b.degree _ z.2) (first_le ..)

theorem body (z : b.Idx L H t) : Body univ (b.amount z) (b.composed z) := by
  rw [amount,Nat.cast_add]
  exact (((b.wash _).body z.2).mono (subset_univ _)).comp (jump_body p z.1)

end Buffer

end FCI.Bose.Loss
