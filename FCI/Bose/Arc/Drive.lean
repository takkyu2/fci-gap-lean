module

public import FCI.Bose.Arc.Distance

/-!
# Local charge flow at a cost independent of the number of chords
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Cooling Box Screen Fock Flow Flow.Resolution MeasureTheory Metric Radius
open _root_.FCI.Frame
variable {L H : ℕ} [NeZero L] [NeZero H] {c x : Cell L H} {a : Site}
variable {p : Plan L H} {m : Bool} {B s t l : ℝ}
variable {b : ℝ} {A : EndD L H}

abbrev Bandpass := Filtering.Window (1/50)

namespace Book
variable (k : Book a) (w : Bandpass)

def spatial := volumeSum (k.r/2)
def slope := exponent w.κ k.r k.spatial k.cellCost / 8
theorem slope_pos : 0 < k.slope w :=
  div_pos (exponent_pos w k.pos _ k.cellCost_nn) (by norm_num)

def expense := 2*(4*k.cellCost*(k.spatial+1)*w.mass)*rootVolume (k.slope w) 0
theorem expense_nn : 0 ≤ k.expense w := by
  have hn := k.cellCost_nn
  have hu := w.mass_nn
  have hv : 0 ≤ k.spatial := volumeSum_pos _
  exact mul_nonneg (by positivity) (rootVolume_nn ..)

def fee (B b : ℝ) := k.expense w * (1+B) * attenuation (k.slope w) b

theorem fee_nn (hB : 0 ≤ B) (b : ℝ) : 0 ≤ k.fee w B b :=
  mul_nonneg (mul_nonneg (k.expense_nn w) (add_nonneg zero_le_one hB)) (attenuation_pos ..).le

theorem generator_bound (h : Safe a p B) (g : Inside a p m c (b^2))
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hb : 4 ≤ b) (ha : Spin.Supported (towers (inside c ((b/4)^2))) 0 A)
    {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) :
    ‖adjointAction A (drive w (p.ham a s) (p.ham a t - p.ham a s) v)‖ ≤
      |t-s| * k.fee w B b * ‖A‖ := by
  let D := p.ham a t - p.ham a s
  let J := Flow.ramp (p.ham a s) D v
  have hj : star J = J :=
    ramp_self (h.ham_self hs) (by unfold D; rw [star_sub,h.ham_self ht,h.ham_self hs]) v
  let N := 4*((1+B)*|t-s|)*k.cellCost
  have hn : 0 ≤ N := by have := k.cellCost_nn; have := h.nn; unfold N; positivity
  let M := 2*‖A‖ * (N*(k.spatial+1)*w.mass) * attenuation (k.slope w) b
  have hm : 0 ≤ M := by
    have ht₁ : 0 ≤ k.spatial := volumeSum_pos _
    have ht₂ := w.mass_nn
    exact mul_nonneg (by positivity) (attenuation_pos ..).le
  change ‖adjointAction A (Flow.transport w J (p.ham a t - p.ham a s))‖ ≤ _
  rw [p.change_sum,transport_sum w hj,map_sum]
  have hh : ∑ x, attenuation (k.slope w) (rootDist c x) ≤ rootVolume (k.slope w) 0 := by
    simpa only [pow_zero,one_mul] using rootVolume_sum (k.slope_pos w) 0 c
  refine (norm_sum_le ..).trans (le_trans ?_ ((mul_le_mul_of_nonneg_left hh hm).trans_eq
    (by unfold M fee expense N; ring)))
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  have hx := (k.cell h g hs ht x).diff
  have he : 4*k.pace B s t c (b^2) x*k.cellCost = N*inFactor (5*k.r) c (b^2) x := by
    unfold pace localCost N; ring
  rw [he] at hx
  have hz := drive_term w k.pos (k.ramp_cost h hs ht hv) k.cellCost_nn hj hn hb hx ha
  unfold M
  rw [mul_assoc _ (attenuation _ b)]
  exact hz

end Book

end FCI.Bose.Canonical.Arc
