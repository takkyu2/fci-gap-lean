module

public import FCI.MetricCone
public import FCI.TorusShift

/-!
# Twisted translations of the local jets at an arbitrary metric
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

namespace MetricPath

variable [NeZero L] [NeZero H] {t : Deformation} {θ : Twist}
  {u : Cell L H} {T : Op (Index L H)}


theorem shifted_entry (t : Deformation) (u x : Cell L H) (p : Index L H) (z : ℂ) :
    mLocal t x p z * border t u p =
      border t u (x,0) * mLocal t (x+u) (shiftCell u p) z := by
  unfold mLocal entry
  rw [shiftCell_at,mul_assoc,mul_left_comm (border _ _ _)]
  congr 1
  rw [sum_mul,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [border_eq _ _ k,border_eq _ _ k,mul_right_comm,← mul_assoc,← chi_add,← chi_add]
  congr 2
  unfold jumpCell
  dsimp only
  abel

theorem shifted_jet (t : Deformation) (u x : Cell L H) (p : Index L H) (z : ℂ) :
    deriv (mLocal t x p) z * border t u p =
      border t u (x,0) * deriv (mLocal t (x+u) (shiftCell u p)) z := by
  have hd := ((mLocal_diff t x p) z).hasDerivAt.mul_const (border t u p)
  rw [funext (shifted_entry t u x p)] at hd
  exact hd.unique (((mLocal_diff t (x+u) (shiftCell u p)) z).hasDerivAt.const_mul _)

theorem shift_pair (ht : Implements T (shiftCell u) (border t u))
    (x : Cell L H) (z : ℂ) (v : Space L H) :
    localPairOp t x z (T v) = border t u (x,0)^2 • T (localPairOp t (x+u) z v) := by
  change jets _ _ 0 (jets _ _ 1 (T v)) = _ • T (jets _ _ 0 (jets _ _ 1 v))
  simp only [jets,iteratedDeriv_zero,iteratedDeriv_one]
  rw [ht.rows (a := border t u (x,0)) (g := fun p => deriv (mLocal t (x+u) p) z)
      (fun p => shifted_jet t u x p z),map_smul,
    ht.rows (a := border t u (x,0)) (g := fun p => mLocal t (x+u) p z)
      (fun p => shifted_entry t u x p z),sq,mul_smul]

end MetricPath
end FCI.Box
