module

public import FCI.Distances

/-!
# Weighted incidence estimates for an arbitrary test region
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter Topology Metric Real
namespace FCI.Radius
open Cooling
open Box Screen Fock Flow

variable {L H : ℕ} [NeZero L] [NeZero H] {r V M N R D : ℝ} {x y c : Cell L H}
  {A B K : EndC L H} {S T : Finset (Cell L H)}

omit [NeZero L] [NeZero H]
variable {d : Scale L H r V}

namespace Scale
variable (d)

def joint (c x : Cell L H) (S : Finset (Cell L H)) :=
  ∑ y ∈ S, d.weight x y * d.weight c y

theorem joint_nn (c x : Cell L H) (S : Finset (Cell L H)) :
    0 ≤ d.joint c x S := sum_nonneg fun _ _ => mul_nonneg (d.positive ..).le (d.positive ..).le

theorem joint_sum (c : Cell L H) (S : Finset (Cell L H)) :
    ∑ x, d.joint c x S ≤ V * d.mass c S := by
  rw [joint_sum_aux, mass, mul_sum]
  exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right
    (d.mass_bound y univ) (d.positive ..).le
where
  joint_sum_aux : ∑ x, d.joint c x S = ∑ y ∈ S, d.mass y univ * d.weight c y := by
    unfold joint mass
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun x _ => by rw [weight, d.symm x y]; rfl

theorem incidence (c : Cell L H) (hy : y ∈ S) (hx : y ∈ d.region x R) :
    d.mass c (d.region x R) ≤ exp (4*r*R)*V*d.joint c x S := by
  have hh : d.weight x y * d.weight c y ≤ d.joint c x S :=
    single_le_sum (fun z _ => mul_nonneg (d.positive x z).le (d.positive c z).le) hy
  refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_left
    (d.mass_bound x (d.region x R)) (exp_pos _).le) hh
    (mul_nonneg (d.positive ..).le (d.positive ..).le)
    (mul_nonneg (exp_pos _).le d.size))
  unfold mass
  rw [mul_sum, sum_mul]
  refine sum_le_sum fun z hz => ?_
  have hi := d.tri c z y
  have hk := d.tri z x y
  rw [d.symm z x] at hk
  simp only [weight,← exp_add,exp_le_exp]
  have hm : d.dist c y + d.dist x y + d.dist x z ≤ d.dist c z + 4*R := by
    linarith only [hi,hk,d.mem.mp hx,d.mem.mp hz]
  linarith only [mul_le_mul_of_nonneg_left hm d.rate.le]

theorem meets {c : Cell L H} (hy : y ∈ S) (hx : y ∈ d.region c R) :
    1 ≤ exp (4*r*R) * d.mass c S := by
  have hb := d.mem.mp hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (single_le_sum
    (f := d.weight c) (fun _ _ => (d.positive ..).le) hy) (exp_pos _).le)
  rw [weight,← exp_add,one_le_exp_iff]
  linarith only [mul_le_mul_of_nonneg_left hb d.rate.le,mul_nonneg d.rate.le (d.nn c y)]

end Scale
end FCI.Radius
