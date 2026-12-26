module

public import FCI.Bose.Net.Occupied
public import FCI.SlideTaylor

/-!
# Second-order error from multiple displacements of distinct particles
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Net

open Box Fock
variable {L H n : ℕ} [NeZero L] [NeZero H] {t s : Twist} {u : ℂ} {v : Space L H}
    {b : ℝ}

structure RowStep (L H : ℕ) (t : Twist) (u : ℂ) (b : ℝ) : Prop where
  nn : 0 ≤ b
  bound : ∀ (i : Orb (Cell L H)) (v : Space L H), ‖Bose.row (matrix t u i) v‖ ≤ b*‖v‖

variable (h : Sends L H t s u) (hb : RowStep L H t u b)
include hb

theorem RowStep.linear (hv : Dark t n v) (hn : n*(orbitals L H*b) ≤ 1/2) :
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
        ‖Bose.lower i (slideOp h (n+1) v - v)‖ ≤
        2*(n*(orbitals L H*b))*‖Bose.lower i v‖ + (2*b)*‖v‖ := by
      let y := Bose.row (matrix t u i) v
      have hy := (norm_le_norm_sub_add (slideOp h n y) y).trans
        (add_le_add (ih (dark_row hv _) hd) le_rfl)
      have hh : ‖slideOp h n y‖ ≤ 2*b*‖v‖ := by
        have hi : ‖y‖ ≤ b*‖v‖ := hb.bound _ _
        linarith only [hy,hi,mul_le_mul_of_nonneg_right hd (norm_nonneg y)]
      rw [map_sub,slide_removal h hv,add_sub_right_comm]
      exact (norm_add_le ..).trans (add_le_add (ih (dark_lower hv i) hd) hh)
    exact (combine hv.sector hw (by positivity) (by positivity) he).trans_eq
      (by unfold orbitals; push_cast; ring)

theorem RowStep.quadratic (hv : Dark t n v) (hn : n*(orbitals L H*b) ≤ 1/2) :
    ‖slideOp h n v - v - hop (matrix t u) v‖ ≤ 2*(n*(orbitals L H*b))^2*‖v‖ := by
  have h₀ := orbitals_nn L H
  have hp := hb.nn
  induction n generalizing v with
  | zero =>
    rw [slideOp_zero h hv,hop_rows]
    simp [row_apply,take_none hv.sector]
  | succ n ih =>
    have hd : n*(orbitals L H*b) ≤ 1/2 := by
      push_cast at hn
      linarith only [hn,mul_nonneg h₀ hp]
    let A := matrix (L := L) (H := H) t u
    have hw := ((slideOp_ground h (n+1) v).sector.sub hv.sector).sub (hop_sector hv.sector A)
    have he (i) :
        ‖Bose.lower i (slideOp h (n+1) v - v - hop A v)‖ ≤
        2*(n*(orbitals L H*b))^2*‖Bose.lower i v‖ + (2*(n*(orbitals L H*b))*b)*‖v‖ := by
      have hi := (hb.linear h (dark_row hv (A i)) hd).trans
        (mul_le_mul_of_nonneg_left (hb.bound i v) (by positivity))
      refine le_trans (ignore_occ i _
        ((slideOp h n (Bose.lower i v) - Bose.lower i v - hop A (Bose.lower i v)) +
         (slideOp h n (Bose.row (A i) v) - Bose.row (A i) v))
        (Bose.row (A i) v) ?_) ?_
      · rw [map_sub,map_sub,slide_removal h hv,lower_hop]
        unfold A
        abel
      rw [mul_assoc _ b ‖v‖]
      exact (norm_add_le ..).trans (add_le_add (ih (dark_lower hv i) hd) hi)
    refine (combine hv.sector hw (by positivity) (by positivity) he).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    change _ + orbitals L H * _ ≤ _
    push_cast
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (orbitals L H*b)),
      sq_nonneg (orbitals L H*b)]


end FCI.Bose.Net
