module

public import FCI.SlideRow

/-!
# First- and second-order bounds for magnetic transport

The one-body correction uses the exact finite displacement matrix. The
remainder comes from displacing at least two particles.
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Box
open Fock

def orbitals (L H : ℕ) : ℝ := Fintype.card (Orb (Cell L H))

theorem orbitals_eq (L H : ℕ) : orbitals L H = L*(H:ℝ)*2 := by
  simp [orbitals,Orb,Cell]

theorem orbitals_nn (L H : ℕ) : 0 ≤ orbitals L H := Nat.cast_nonneg _

variable {L H n : ℕ} [NeZero L] [NeZero H] {t s : Twist} {u : ℂ} {v : Space L H}
    {b : ℝ}

structure RowStep (L H : ℕ) (t : Twist) (u : ℂ) (b : ℝ) : Prop where
  nn : 0 ≤ b
  bound : ∀ (i : Orb (Cell L H)) (v : Space L H), ‖mode (slideMatrix t u i) v‖ ≤ b*‖v‖

variable (h : Sends L H t s u) (hb : RowStep L H t u b)
include hb

theorem RowStep.linear (hv : ZeroMode t n v) (hn : n*(orbitals L H*b) ≤ 1/2) :
    ‖slideOp h n v - v‖ ≤ 2*(n*(orbitals L H*b))*‖v‖ := by
  have h₀ := orbitals_nn L H
  have hp := hb.nn
  induction n generalizing v with
  | zero => simp [slideOp_zero h hv]
  | succ n ih =>
    have hd : n*(orbitals L H*b) ≤ 1/2 := by
      push_cast at hn
      linarith only [hn,mul_nonneg h₀ hp]
    have hw := (slideOp_ground h (n+1) v).sector.sub hv.sector
    have he (i) :
        ‖ann i (slideOp h (n+1) v - v)‖ ≤
        2*(n*(orbitals L H*b))*‖ann i v‖ + (2*b)*‖v‖ := by
      let y := mode (slideMatrix t u i) v
      have hy := (norm_le_norm_sub_add (slideOp h n y) y).trans
        (add_le_add (ih (hv.mode _) hd) le_rfl)
      have hh : ‖slideOp h n y‖ ≤ 2*b*‖v‖ := by
        have hi : ‖y‖ ≤ b*‖v‖ := hb.bound _ _
        linarith only [hy,hi,mul_le_mul_of_nonneg_right hd (norm_nonneg y)]
      rw [map_sub,slide_removal h hv,add_sub_right_comm]
      exact (norm_add_le ..).trans (add_le_add (ih (hv.ann i) hd) hh)
    exact (hv.sector.reassemble hw (by positivity) (by positivity) he).trans_eq
      (by unfold orbitals; push_cast; ring)

theorem RowStep.quadratic (hv : ZeroMode t n v) (hn : n*(orbitals L H*b) ≤ 1/2) :
    ‖slideOp h n v - v - dΓ (slideMatrix t u) v‖ ≤ 2*(n*(orbitals L H*b))^2*‖v‖ := by
  have h₀ := orbitals_nn L H
  have hp := hb.nn
  induction n generalizing v with
  | zero =>
    rw [slideOp_zero h hv,dΓ_rows]
    simp [hv.sector.empty]
  | succ n ih =>
    have hd : n*(orbitals L H*b) ≤ 1/2 := by
      push_cast at hn
      linarith only [hn,mul_nonneg h₀ hp]
    let A := slideMatrix (L := L) (H := H) t u
    have hw := ((slideOp_ground h (n+1) v).sector.sub hv.sector).sub (hv.sector.lift A)
    have he (i) :
        ‖ann i (slideOp h (n+1) v - v - dΓ A v)‖ ≤
        2*(n*(orbitals L H*b))^2*‖ann i v‖ + (2*(n*(orbitals L H*b))*b)*‖v‖ := by
      have hi := (hb.linear h (hv.mode (A i)) hd).trans
        (mul_le_mul_of_nonneg_left (hb.bound i v) (by positivity))
      rw [map_sub,map_sub,slide_removal h hv,ann_lift]
      rw [show slideOp h n (ann i v) + slideOp h n (mode (slideMatrix t u i) v) - ann i v -
        (dΓ A (ann i v) + mode (A i) v) = (slideOp h n (ann i v)-ann i v-dΓ A (ann i v)) +
          (slideOp h n (mode (A i) v)-mode (A i) v) by unfold A; abel]
      rw [mul_assoc _ b ‖v‖]
      exact (norm_add_le ..).trans (add_le_add (ih (hv.ann i) hd) hi)
    refine (hv.sector.reassemble hw (by positivity) (by positivity) he).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    change _ + orbitals L H * _ ≤ _
    push_cast
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (orbitals L H*b)),
      sq_nonneg (orbitals L H*b)]

end FCI.Box
