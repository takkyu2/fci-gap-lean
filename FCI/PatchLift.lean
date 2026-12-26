module

public import FCI.PatchTest

/-!
# Transporting the tails of physical detector observables to the isometric endpoint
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

variable {r η J : ℝ} {U : EndC L H}

def liftedRate (r η : ℝ) := min (r/16) (η/2)

theorem lifted_pos (hr : 0 < r) (hj : 0 < η) : 0 < liftedRate r η :=
  lt_min (by positivity) (by positivity)

theorem lift_test (hu : Link θ η J U) (hj : 0 < η) (hJ : 0 ≤ J)
    (ha : SqrtTail x 0 r l M A) :
    SqrtTail x 0 (liftedRate r η) (16*l) (M*(1+2*J)) (Flow.pull (star U) A) := by
  have hn := ha.nn
  refine ⟨lifted_pos ha.pos hj,by linarith [ha.one],
    (pull_norm (unit_star hu.unitary) _).trans (ha.norm.trans
      (le_mul_of_one_le_right hn (by linarith))),fun t ht => ?_⟩
  have ht' : 0 ≤ t := by linarith [ha.one]
  obtain ⟨B,hb,hb',he⟩ := ha.bounded (show l ≤ t/16 by linarith)
  obtain ⟨Y,hy,hy'⟩ := (hu.localize x _ t (by positivity : 0 ≤ t/16) ht' B hb).2
  have h₁ : attenuation r (t/16-l) ≤ attenuation (liftedRate r η) (t-16*l) :=
    exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_right (show liftedRate r η ≤ r/16 from min_le_left ..) (sub_nonneg.mpr ht)])
  have h₂ : attenuation η (t-8*(t/16)) ≤ attenuation (liftedRate r η) (t-16*l) :=
    exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_right (show liftedRate r η ≤ η/2 from min_le_right ..) (sub_nonneg.mpr ht),
        mul_nonneg hj.le (zero_le_one.trans ha.one)])
  refine ⟨Y,hy,(norm_sub_le_norm_sub_add_norm_sub _ (Flow.pull (star U) B) _).trans ?_⟩
  rw [← map_sub]
  exact (add_le_add ((pull_norm (unit_star hu.unitary) _).trans
    (he.trans (mul_le_mul_of_nonneg_left h₁ hn)))
    (hy'.trans (mul_le_mul (mul_le_mul_of_nonneg_right hb' hJ) h₂
      (attenuation_pos ..).le (by positivity)))).trans_eq (by ring)

theorem translate_link (hu : Link θ η J U) (y : Cell L H) (A : EndC L H) :
    Flow.pull (star U) (translate θ y A) = translate θ y (Flow.pull (star U) A) :=
  shift_link (represents θ y) hu

end Schedule

end Motion
end FCI.Box
