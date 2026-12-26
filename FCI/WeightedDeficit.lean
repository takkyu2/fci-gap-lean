module

public import FCI.PaidExpense

/-!
# Density deficit of a detected state, with all local errors visible

The order of the quantifiers is essential: the jet coefficient is fixed
before the physical volume, twist, state, or map of sites into a box.
-/

@[expose] public section
noncomputable section
open Finset Real Metric
namespace FCI.Box
open Fock

variable {I : Type} {U : Finset I} {P : I → ℂ} {c : ℂ} {R B : ℝ} {w : I → ℝ}

def edgeState {E : Type} [NormedAddCommGroup E] (c : ℂ) (R : ℝ) (f : ℂ → E) :=
  circleAverage (fun z => ‖f z‖^2) c R

def fee {L H : ℕ} (b : Scan) (f : ℂ → State (Orb (Cell L H))) (x : Cell L H) (z : ℂ) :=
  Repair.expense (branch f) (b.which (x,0) (x,1)) z

def missing {L H : ℕ} (x : Cell L H) (v : State (Orb (Cell L H))) :=
  ‖v‖^2/3 - densityAt x v

set_option maxHeartbeats 650000 in
theorem weighted_deficit (b : Scan) (hr : 0 < R) (hb : 1 ≤ B)
    (hp : Function.Injective P) (hs : ∀ z ∈ U, P z ∈ closedBall c |R|)
    (hw : ∀ z ∈ U, 0 ≤ w z) (hl : ∀ z ∈ U, w z ≤ logWeight c R (P z))
    (hm : B ≤ (b.p+1/100:ℝ) * ∑ z ∈ U, w z) :
    ∃ K ≥ (0:ℝ), ∀ {L H : ℕ} [NeZero L] [NeZero H], 3 ≤ L → 3 ≤ H →
      ∀ (θ : Twist) (y : I → Cell L H) (f : ℂ → State (Orb (Cell L H))),
      Differentiable ℂ f →
      (∑ z ∈ U, w z)/120 * ‖f c‖^2 ≤
        (∑ z ∈ U, w z * missing (y z) (f c)) +
        exp (-(2*B)) * edgeState c R f +
        ∑ z ∈ U, (K * fee b f (y z) (P z) + w z * loss θ (y z) (f c))/4 := by
  obtain ⟨K,hK,h⟩ := Repair.census hr hb hp hs 6
  refine ⟨K,hK,fun {L H} _ _ hL hH θ y f hf => ?_⟩
  let m := fun z => b.which (y z,(0:Fin 2)) (y z,1)
  have hh := h (branch f) m w (branch_diff hf) (fun z _ s => b.which_le _ _ s) hl
  rw [branch_total] at hh
  let t := (b.p+1/100-4*(13/40):ℝ)
  have ht (z) (hz : z ∈ U) :
      w z * (t * ‖f c‖^2 + 4*densityAt (y z) (f c)) ≤
      w z * (Repair.credit (branch f) (m z) c + loss θ (y z) (f c)) :=
    mul_le_mul_of_nonneg_left (margin θ hL hH (y z) f c b.marks) (hw z hz)
  have hu := sum_le_sum ht
  simp only [mul_add,sum_add_distrib,← sum_mul,mul_left_comm (w _) 4,← mul_sum] at hu
  change _ ≤ _ + _ + K * ∑ z ∈ U, fee b f (y z) (P z) at hh
  simp only [missing,mul_sub,sum_sub_distrib,← sum_mul,← sum_div,sum_add_distrib,
    ← mul_sum,edgeState]
  unfold t at hu
  linarith only [hu,hh,mul_le_mul_of_nonneg_right hm (sq_nonneg ‖f c‖)]

end FCI.Box
