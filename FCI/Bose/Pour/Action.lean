module

public import FCI.Bose.Pour.Rate

/-!
# One fired detector and the exact boundary estimate for a ground-state reservoir
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Pour
open Fock Box MeasureTheory
open _root_.FCI.Frame
variable {L H n m : ℕ} {θ : Twist} {z w c : ℂ} {r R : ℝ} {ψ : Space L H}
variable {x y : Cell L H} {p : Orb (Cell L H)}

variable [NeZero L] [NeZero H]
open Hol
variable {P : Envelope} {fs ds : Word L H} {u : Cell L H}

variable {S : Finset (Cell L H)} {N : ℕ} {t : Twist}

structure Event (P : Envelope) (t : Twist) (N : ℕ) (u : Cell L H)
    (S : Finset (Cell L H)) (ds : Word L H) where
  g : Space L H
  active : Active P u u ds
  ground_mem : g ∈ Bose.ground L H t N
  unit : ‖g‖ = 1
  count : (S.card:ℝ)/2 ≤ countIn (sites S) g

namespace Event
variable (a : Event P t N u S ds)

def act : Drive (Orb (Cell L H)) := shot (chain ds) (sites S) a.g

theorem rule : FormRule a.act := shot_rule _ _ a.unit

theorem split (ha : Active P x y fs) (v : Space L H) :
    |a.act (readout fs) v -
        (afterPatch (sites S) fs (chain ds v) a.g - ‖chain fs (chain ds v)‖^2)| ≤
    P.missCost * P.reach x y u * (readout fs v + readout ds v) := by
  let w := chain ds v
  let l := chain fs v
  let A := LinearMap.adjoint (chain ds)
  have he : ‖chain fs w‖^2 = ip l (A (chain fs w)) := by
    rw [ip,show A = LinearMap.adjoint (chain ds) from rfl,LinearMap.adjoint_inner_right]
    change _ = ip (chain ds (chain fs v)) _
    rw [chain_commutes ds fs,ip_self]
  have hu : a.act (readout fs) v =
      afterPatch (sites S) fs w a.g - ip l (chain fs (A w)) := by
    rw [act,shot_apply]
    unfold readout
    rw [slope_op]
    rfl
  rw [hu,show chain ds v = w from rfl,he,sub_sub_sub_cancel_left,abs_sub_comm]
  rw [show ip l (chain fs (A w)) - ip l (A (chain fs w)) =
      ip l (chain fs (A w) - A (chain fs w)) by rw [ip,ip,ip,inner_sub_right,Complex.sub_re]]
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_inner_le_norm ..).trans
  apply (mul_le_mul_of_nonneg_left (drift_norm ha a.active w) (norm_nonneg l)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (show ‖l‖*‖w‖ ≤ ‖l‖^2 + ‖w‖^2 by nlinarith [sq_nonneg (‖l‖-‖w‖)])
    (mul_nonneg P.miss_nn (P.reach_range ..).1)

theorem outer (ha : Active P x y fs) (v : Space L H) :
    |a.act (readout fs) v| ≤ P.missCost * P.reach x y u * (readout fs v + readout ds v) +
      P.swapCost * P.tail x y S * readout ds v := by
  have hs := crossPatch_external P.Mge (mul_nonneg (mul_nonneg (by norm_num) P.Cpos.le)
    (P.tail_nn ..)) ha.bounded ha.length (ha.tail S) a.unit (chain ds v)
  apply (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans (a.split ha v))).trans
  apply add_le_add_right
  rw [Envelope.swapCost,mul_assoc (2*clipPrice P.M)]
  exact hs

theorem inside (ha : Active P x x fs) (hg : chain fs a.g = 0) (v : Space L H) :
    a.act (readout fs) v ≤ P.missCost * P.reach x x u * (readout fs v + readout ds v) +
      P.swapCost * P.wall x S * readout ds v := by
  rw [Envelope.wall]
  split
  · have ht := ha.tail Sᶜ
    rw [← sites_compl] at ht
    have hs := crossPatch_internal P.Mge (mul_nonneg (mul_nonneg (by norm_num) P.Cpos.le)
      (P.tail_nn ..)) ha.bounded ha.length ht a.unit hg (chain ds v)
    apply (sub_le_iff_le_add.mp (abs_le.mp (a.split ha v)).2).trans
    apply add_le_add_right
    rw [Envelope.swapCost,mul_assoc (2*clipPrice P.M)]
    exact hs
  · exact (abs_le.mp (a.outer ha v)).2

end Event

end FCI.Bose.Pour
