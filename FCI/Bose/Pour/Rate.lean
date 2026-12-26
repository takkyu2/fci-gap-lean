module

public import FCI.Bose.Pour.Commute
public import FCI.Bose.Pour.Exchange
public import FCI.Bose.Pour.Supply

/-!
# A volume-independent bound for the term arising from the first variation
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

section
variable (P : Envelope)
theorem abs_pairing {x y : Cell L H} {f g : Orb (Cell L H) → ℂ}
    (hf : Rooted (2*P.r) P.C x f) (hg : Rooted (2*P.r) P.C y g) :
    meet f g ≤ P.B * decay P.r x y := by
  let h : Orb (Cell L H) → ℂ := fun i => (P.C * decay P.r x i.1:ℝ)
  have he (i) : ‖h i‖ = P.C * decay P.r x i.1 := by
    rw [show h i = ((P.C * decay P.r x i.1 : ℝ):ℂ) from rfl,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (mul_nonneg P.Cpos.le (decay_pos ..).le)]
  have hs : ∑ i, ‖h i‖ ≤ P.M :=
    (Rooted.sum P.pos P.Cpos.le (show Rooted P.r P.C x h from
      fun i => (he i).le)).trans (le_add_of_nonneg_left zero_le_one)
  rw [Envelope.B,mul_right_comm]
  unfold meet
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (mul_nonneg P.Cpos.le (decay_pos ..).le))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [he]
  have hk : ‖g i‖ ≤ P.C * decay P.r i.1 y := by
    rw [show decay P.r i.1 y = decay P.r y i.1 by rw [Box.decay,sep_symm,Box.decay]]
    exact (hg i).trans (mul_le_mul_of_nonneg_left (decay_mono (by linarith [P.pos]) _ _) P.Cpos.le)
  apply (mul_le_mul (hf i) hk (norm_nonneg _) (mul_nonneg P.Cpos.le (decay_pos ..).le)).trans
  rw [P.decay_sq]
  have ht := mul_le_mul_of_nonneg_left (decay_comp P.pos.le x i.1 y)
    (mul_nonneg (sq_nonneg P.C) (decay_pos P.r x i.1).le)
  linarith only [ht]

end

theorem abs_meet (h : Active P x y fs) (k : Active P u u ds) :
    ∀ f ∈ fs, ∀ g ∈ ds, meet f g ≤ P.B * P.reach x y u := by
  intro f hf g hg
  have hg' := or_self_iff.mp (k.rows g hg)
  rcases h.rows f hf with a|a
  · exact (abs_pairing P a hg').trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (decay_pos ..).le) P.Bpos.le)
  · exact (abs_pairing P a hg').trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (decay_pos ..).le) P.Bpos.le)


def readout {ι : Type} [Fintype ι] [DecidableEq ι] (fs : List (ι → ℂ)) (v : State ι) := ‖chain fs v‖^2

theorem drift_norm (h : Active P x y fs) (k : Active P u u ds) (v : Space L H) :
    ‖chain fs (LinearMap.adjoint (chain ds) v) -
      LinearMap.adjoint (chain ds) (chain fs v)‖ ≤
      P.missCost * P.reach x y u * ‖v‖ := by
  have hr := (P.reach_range x y u).1
  have hp := P.Mpos.le
  have ht := mul_nonneg P.Bpos.le hr
  refine (chain_across P.Mge ht h.bounded k.bounded (abs_meet h k) v).trans ?_
  have he := mul_le_mul (price_bound P.Mge h.length)
    (mul_le_mul_of_nonneg_right (price_bound P.Mge k.length) ht)
    (mul_nonneg (price_nn _ hp) ht) (price_nn _ hp)
  have hs := slip_nn hp P.Bpos.le
  have hh : slip P.M P.B ≤ P.missCost :=
    le_mul_of_one_le_right hs (by linarith only [hs] : 1 ≤ 2*slip P.M P.B + 1)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply he.trans
  rw [← mul_assoc _ P.B,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh hr

theorem chain_commutes {ι : Type} [Fintype ι] [DecidableEq ι] (fs ds : List (ι → ℂ)) (v : State ι) :
    chain fs (chain ds v) = chain ds (chain fs v) := by
  induction ds with
  | nil => rfl
  | cons g ds ih => rw [chain,LinearMap.comp_apply,LinearMap.comp_apply,chain_comm,ih]

end FCI.Bose.Pour
