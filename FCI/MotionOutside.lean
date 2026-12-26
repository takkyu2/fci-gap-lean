module

public import FCI.MotionAffine
public import FCI.DressedLocal

/-!
# Quadratic growth of an affine correction in the square-root distance
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

namespace Motion

open Matrix
variable [NeZero L] [NeZero H] (θ : Twist) (u v z : ℂ)

open Flow Cooling Screen MetricPath
open Radius (Series)

namespace Schedule
variable (f : Schedule L H) (P : Params) {c x : Cell L H} {A : EndC L H}
variable {l d b m C B M K : ℝ}

def fee (K C B : ℝ) := 4*B+16*K*C+2*C

theorem fee_nn (hk : 1 ≤ K) (hc : 0 ≤ C) (hb : 0 ≤ B) : 0 ≤ fee K C B := by
  unfold fee
  have := zero_le_one.trans hk
  positivity

theorem anti_series (h : Series (fast L H P.p.positive) x M A) :
    Series (fast L H P.p.positive) x M (Radius.anti A) := by
  have he := (h.plus h.adjoint.neg).smul (2:ℂ)⁻¹
  rw [norm_inv,Complex.norm_ofNat,show (2:ℝ)⁻¹*(M+M) = M by ring,← sub_eq_add_neg] at he
  exact he

theorem count_series (x : Cell L H) :
    Series (fast L H P.p.positive) x 2 (countAt x) := by
  refine (Series.atom (d := fast L H P.p.positive) (x := x) (R := 0) le_rfl
    (count_local (inside_center le_rfl x))).mono ?_
  rw [mul_zero,exp_zero,mul_one]
  exact count_norm x

variable {f P v}

omit [NeZero L] [NeZero H] in
theorem Bounded.nn (h : f.Bounded P C B) (x : Cell L H) : 0 ≤ B :=
  (norm_nonneg _).trans (h.magnitude x)

theorem Bounded.outside (h : f.Bounded P C B) (hv : P.Velocity v C)
    (hc : Central c K d) (hx : 1 ≤ sep c x) :
    Series (fast L H P.p.positive) x (fee K C B * sep c x)
      (Radius.anti (f.discrepancy θ v c x)) := by
  apply anti_series P
  have hq : ‖f.errorScalar v c x‖ ≤ 2*B+8*K*C*sep c x := by
    refine (norm_sub_le ..).trans (add_le_add ((norm_sub_le ..).trans ?_)
      (hc.growth v hv.norm x))
    linarith only [h.magnitude c,h.magnitude x]
  rw [discrepancy,sub_eq_add_neg]
  refine (((count_series P x).smul _).plus
    (((h.velocity x).row θ x).plus (hv.row θ x).neg)).mono ?_
  unfold fee
  linarith only [hq,mul_le_mul_of_nonneg_left hx hv.nn,
    mul_le_mul_of_nonneg_left hx (h.nn c)]

end Schedule

end Motion
end FCI.Box
