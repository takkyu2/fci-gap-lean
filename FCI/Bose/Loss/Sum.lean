module

public import FCI.Bose.Loss.Bundle

/-!
# Six normalized detector families per cell, with no dependence on the number of nodes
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

theorem Wash.channel (p : Wash K f S y R) (hK : 1 ≤ K) (h : Fit P L H t)
    (G : Grid L H k t) (a : ℝ) (z : G.ChannelId) (v : Full L H K) :
    ∑ u, ‖joint K G.all a z (p.op u v)‖^2 ≤
      remote (farAt R (G.center z) y) (joint K G.all a z v) +
      GridWeight G z * (expense K P * Screen.fee P.r f (G.center z) * ‖v‖^2) := by
  rcases z with (z|i)|i
  · exact p.node hK h G z v
  · simp only [GridWeight,joint,Grid.all,Grid.center,Grid.anchor,Sum.elim_inl,Sum.elim_inr,one_mul]
    exact p.row hK (h.one i) false v
  refine (p.mark i a v).trans (le_add_of_nonneg_right ?_)
  exact mul_nonneg zero_le_one (mul_nonneg
    (mul_nonneg (expense_nn ..) (Screen.fee_nn ..)) (sq_nonneg _))

def after (G : Grid L H k t) (a : ℝ) (y : Cell L H) (R : ℝ) (v : Full L H K) :=
  ∑ z, remote (farAt R (G.center z) y) (joint K G.all a z v)

theorem Wash.total (p : Wash K f S y R) (hK : 1 ≤ K) (h : Fit P L H t)
    (G : Grid L H k t) (a : ℝ) (v : Full L H K) :
    ∑ u, ip (p.op u v) (gramOp (joint K G.all a) (p.op u v)) ≤
      after G a y R v + 6*expense K P*(∑ x, Screen.fee P.r f x)*‖v‖^2 := by
  simp only [Cap.gram_diag]
  rw [sum_comm]
  refine (sum_le_sum fun z _ => p.channel hK h G a z v).trans_eq ?_
  rw [sum_add_distrib,weight_sum G (fun x => expense K P*Screen.fee P.r f x*‖v‖^2),←sum_mul,←mul_sum,after]
  ring

end FCI.Bose.Loss
