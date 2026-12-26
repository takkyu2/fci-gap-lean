module

public import FCI.MotionDifference
public import FCI.MotionOutside
public import FCI.RootVolume

/-!
# Summable action of all distant edits of the reference field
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

def farCost (K C B : ℝ) := 6 * fee K C B * P.gain * rootVolume (P.ν/8) 2

theorem far_nn (hk : 1 ≤ K) (hc : 0 ≤ C) (hb : 0 ≤ B) : 0 ≤ farCost P K C B :=
  mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (fee_nn hk hc hb)) P.gain_nn)
    (rootVolume_nn ..)

theorem two_tails {r : ℝ} (hb : 4*l ≤ b) (hr : b ≤ r) :
    attenuation P.ν (clearance l r) ≤ attenuation (P.ν/8) b * attenuation (P.ν/8) r := by
  rw [← attenuation_add,attenuation,attenuation,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (show (b+r)/8 ≤ clearance l r from
    le_trans (by linarith : (b+r)/8 ≤ r/2-l) (le_max_right ..)) P.pos.le]

variable {f P v}
theorem Matches.remote_sum (hm : f.Matches c v b) (h : f.Bounded P C B)
    (hv : P.Velocity v C) (hc : Central c K d) (hb : b^2 ≤ 32*d^2) (hl : 4*l ≤ b)
    (ha : SqrtTail c 0 P.ν l M A) :
    ‖adjointAction A (∑ x, f.remote θ v P c x)‖ ≤ M*farCost P K C B*attenuation (P.ν/8) b := by
  let N := 6*M*fee K C B*P.gain*attenuation (P.ν/8) b
  have hn : 0 ≤ N := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (by norm_num) ha.nn) (fee_nn hc.ratio hv.nn (h.nn c))) P.gain_nn) (attenuation_pos ..).le
  rw [map_sum]
  refine (norm_sum_le ..).trans (le_trans ?_
    ((mul_le_mul_of_nonneg_left (rootVolume_sum (div_pos P.pos (by norm_num : (0:ℝ) < 8)) 2 c)
      hn).trans_eq (by unfold N farCost; ring)))
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : sep c x ≤ b^2
  · have hh : f.remote θ v P c x = 0 := by
      rw [remote,hm.equal θ hc hb hx,Radius.anti]
      simp [filtered,Flow.average,Flow.orbit,ContinuousLinearMap.star_eq_adjoint]
    rw [hh,map_zero,norm_zero]
    exact mul_nonneg hn (mul_nonneg (sq_nonneg _) (attenuation_pos ..).le)
  have hs : 1 ≤ b := by linarith [ha.one]
  have he : 1 ≤ sep c x := (one_le_pow₀ hs).trans (not_le.mp hx).le
  have hd : b ≤ rootDist c x := by
    apply le_of_sq_le_sq _ (rootDist_nn ..)
    rw [rootDist_sq]
    exact (not_le.mp hx).le
  have ht := (P.tails θ (h.outside θ hv hc he)).1
  have hh := ha.commutator_norm (ht.mono ha.one le_rfl)
  rw [action]
  refine hh.trans ((mul_le_mul_of_nonneg_left (two_tails P hl hd)
    (mul_nonneg (mul_nonneg (by norm_num) ha.nn) ht.nn)).trans_eq ?_)
  rw [rootDist_sq]
  unfold N
  ring

end Schedule

end Motion
end FCI.Box
