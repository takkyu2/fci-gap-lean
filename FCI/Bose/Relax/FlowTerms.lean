module

public import FCI.Bose.Relax.JumpCone
public import FCI.Bose.Relax.DetectorTerms

/-!
# Uniform summability with no assumption on the number of quadrature nodes
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Relax
open Canonical Cap Loss Box Cooling
variable {L H : ℕ} [NeZero L] [NeZero H] {t : Twist}
open Screen
variable {x : Cell L H} {P : Envelope} {f : SiteId L H → ℂ}

def intensity (r : ℝ) := (Filt.branches:ℝ)*6*volumeSum r

theorem prices {r : ℝ} (hr : 0 < r) (t : Twist) (y : Cell L H) :
    (∑ z : Filt.Idx L H t, GridWeight (design.net L H t) z.1 *
      decay r ((design.net L H t).center z.1) y) ≤ intensity r := by
  let G := design.net L H t
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (decay_back hr y)
    (show 0 ≤ (Filt.branches:ℝ)*6 by positivity))
  rw [mul_assoc,← Loss.weight_sum G (fun x => decay r x y),mul_sum,Fintype.sum_sigma]
  refine sum_le_sum fun z _ => ?_
  simp only [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Filt.count_branches _))
    (mul_nonneg (Loss.weight_nn ..) (decay_pos ..).le)

def wash_terms (x : Cell L H) (i : (Filt.wash x).I) :
    RadialTerms x design.P.r ((Filt.wash x).degree i : ℤ) (1*exp (design.P.r*Filt.radius))
      (toObs ((Filt.wash x).op i)) :=
  RadialTerms.single x design.P.r (zero_le_one.trans Filt.radius_one) ((Filt.wash x).body i)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul]
      exact Filt.contract x i v)

def speed := design.P.r/4
def budget := 1*exp (design.P.r*Filt.radius)*maxPrice
def moment := 2*budget^2*intensity speed

theorem speed_pos : 0 < speed := div_pos design.P.pos (by norm_num)

theorem intensity_nn (r : ℝ) : 0 ≤ intensity r :=
  mul_nonneg (by positivity) (volumeSum_pos r)

theorem moment_nn : 0 ≤ moment := mul_nonneg (by positivity) (intensity_nn _)

def terms (L H : ℕ) [NeZero L] [NeZero H] (t : Twist) :
    JumpTerms (flow L H t) design.P.r budget (intensity speed) where
  pos := design.P.pos
  nn := intensity_nn _
  center z := (design.net L H t).center z.1
  grade z := ((Filt.wash ((design.net L H t).center z.1)).degree z.2 : ℤ) + lost z.1
  terms z := (wash_terms _ z.2).product (detector_terms z.1)
  price := prices speed_pos t

end FCI.Bose.Relax
