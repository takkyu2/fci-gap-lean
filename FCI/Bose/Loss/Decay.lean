module

public import FCI.Bose.Loss.Channel

/-!
# Uniform dissipation of the capped auxiliary energy
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Loss
open Box Canonical Cap Hol
variable {L H K k n : ℕ} [NeZero L] [NeZero H] {P : Envelope} {t : Twist}
    {f : Cell L H → ℝ} {x y : Cell L H} {S : Finset (SiteId L H)}
    {r R ε : ℝ} {i j : SiteId L H} {v : Full L H K}
open Screen
variable {a : ℝ} {G : Grid L H k t}
variable {p : Design}
open Cooling
namespace Buffer
variable (b : Buffer p ε)

theorem gain (t : Twist) (A : Obs (p.space L H)) (v : p.space L H) :
    val ((b.bath L H t).gain A) v =
      ∑ z, ∑ u, val A ((b.wash ((p.net L H t).center z)).op u (p.jump L H t z v)) := by
  rw [Pulse.gain_val]
  change (∑ z : b.Idx L H t, 1 * val A (b.composed z v)) = _
  rw [Fintype.sum_sigma]
  simp only [one_mul,composed,LinearMap.comp_apply]

theorem returns (t : Twist) (v : p.space L H) :
    val ((b.bath L H t).gain (b.bath L H t).rate) v ≤
      cascade (p.jump L H t) ((p.net L H t).apart p.R) v + ε*Cap.fee p.a t v := by
  rw [b.gain]
  simp_rw [b.rate_val]
  refine (sum_le_sum fun z _ =>
    b.remove ((p.net L H t).center z) t (p.jump L H t z v)).trans_eq ?_
  rw [sum_add_distrib,←mul_sum,←Cap.gram_diag,← p.form,cascade,sum_comm]
  rfl

theorem dissipation (hl : p.minimum ≤ L) (hh : p.minimum ≤ H) (t : Twist) (v : p.space L H) :
    val ((b.bath L H t).gen (b.bath L H t).rate) v ≤
      -(1/100-ε)*val (b.bath L H t).rate v := by
  rw [Pulse.gen_rate,b.rate_apply,b.rate_val]
  linarith only [b.returns t v,p.local_square hl hh t v]

theorem decay (hl : p.minimum ≤ L) (hh : p.minimum ≤ H) (t : Twist) {s : ℝ}
    (hs : 0 ≤ s) (v : p.space L H) :
    val ((b.bath L H t).run s (b.bath L H t).rate) v ≤
      exp (-(1/100-ε)*s)*Cap.fee p.a t v := by
  rw [← b.rate_val]
  exact (b.bath L H t).decay hs (b.dissipation hl hh t) v

end Buffer

end FCI.Bose.Loss
