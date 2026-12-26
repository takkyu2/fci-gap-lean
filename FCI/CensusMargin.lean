module

public import FCI.CensusCost
public import FCI.Orbital

/-!
# A strict margin with explicit charges for leakage and double occupation
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Box
open Fock

variable {L H : ℕ} [NeZero L] [NeZero H]

def leak (θ : Twist) (x : Cell L H) (v : State (Orb (Cell L H))) :=
  ‖mode ((1-lower L H θ) (x,1)) v‖^2

theorem soft_cap (θ : Twist) (hL : 3 ≤ L) (hH : 3 ≤ H) (x : Cell L H)
    (v : State (Orb (Cell L H))) :
    ‖ann (x,1) v‖^2 ≤ 29/100 * ‖v‖^2 + 1001 * leak θ x v := by
  let a := mode (lower L H θ (x,1)) v
  let b := mode ((1-lower L H θ) (x,1)) v
  have ht : ‖a‖^2 ≤ (2894/10000) * ‖v‖^2 := by
    refine (Fock.bound _ _).trans (mul_le_mul_of_nonneg_right
      ((lower_row θ hL hH x).trans ?_) (sq_nonneg _))
    unfold frameFloor
    linarith [weight_range.2]
  rw [Fock.split (lower L H θ),LinearMap.add_apply]
  change ‖a+b‖^2 ≤ 29/100 * ‖v‖^2 + 1001 * ‖b‖^2
  linarith only [ht,sq_nonneg ‖v‖,sq_nonneg (‖a‖-1000*‖b‖),
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2]

def densityAt (x : Cell L H) (v : State (Orb (Cell L H))) :=
  ‖ann (x,0) v‖^2 + ‖ann (x,1) v‖^2

def loss (θ : Twist) (x : Cell L H) (v : State (Orb (Cell L H))) :=
  1001 * leak θ x v + 4 * ‖ann (x,1) (ann (x,0) v)‖^2

omit [NeZero L] [NeZero H] in
theorem loss_nn (θ : Twist) (x : Cell L H) (v : State (Orb (Cell L H))) :
    0 ≤ loss θ x v := by unfold loss leak; positivity

theorem margin (θ : Twist) (hL : 3 ≤ L) (hH : 3 ≤ H) (x : Cell L H)
    (f : ℂ → State (Orb (Cell L H))) (z : ℂ) {p r u w : ℕ}
    (hs : (p,r,u,w) = (2,1,5,4) ∨ (p,r,u,w) = (3,2,6,6)) :
    (p+1/100-4*(13/40):ℝ) * ‖f z‖^2 + 4*densityAt x (f z) ≤
      Repair.credit (branch f) (tag (x,0) (x,1) r u w) z + loss θ x (f z) := by
  rw [tag_credit (by simp)]
  unfold densityAt loss
  have hc := soft_cap θ hL hH x (f z)
  have hn := sq_nonneg ‖ann (x,1) (ann (x,0) (f z))‖
  have hl : 0 ≤ leak θ x (f z) := sq_nonneg _
  rcases hs with h|h <;> simp only [Prod.mk.injEq] at h <;>
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h <;> push_cast <;> linarith [sq_nonneg ‖f z‖]

end FCI.Box
