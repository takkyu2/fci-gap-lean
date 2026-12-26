module

public import FCI.MaskMoment

/-!
# The compactly supported double detection pays for the transverse modes
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set Metric Finset
namespace FCI.Radial
open Hol

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : ℂ → E}

theorem sample_mono (hf : Differentiable ℂ F) {r : ℝ} (hr : 0 < r) (N : ℕ) :
    ∑ n ∈ range N, partialRadial F n r ≤
      (2/π) * (r • (2*π) • circleAverage (sample F) 0 r) := by
  rw [sample_average F hr,smul_eq_mul,smul_eq_mul]
  have he : 0 ≤ taper r := le_max_left ..
  calc
    _ ≤ 4*taper r*r*exp (-2*r^2) * (∑ n ∈ range N, r^(2*n) * ‖tay F n‖^2) := by
      rw [mul_sum]
      refine sum_le_sum fun n _ => ?_
      rw [partialRadial,lowerShell_eq]
      calc
        _ = (1-r^2/4096) * (4*r*exp (-2*r^2)*r^(2*n)*‖tay F n‖^2) := by ring
        _ ≤ taper r * (4*r*exp (-2*r^2)*r^(2*n)*‖tay F n‖^2) :=
          mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
        _ = _ := by ring
    _ ≤ 4*taper r*r*exp (-2*r^2) * circleAverage (fun z => ‖F z‖^2) 0 r :=
      mul_le_mul_of_nonneg_left (radial_le hf hr N) (by positivity)
    _ = _ := by field_simp; ring

theorem sample_lower (hf : Differentiable ℂ F) :
    99/100 * (∑ n ∈ range 73, mass 2 F n) ≤ (2/π) * ∫ z, sample F z := by
  have hc := sample_cont hf.continuous
  have hi := sample_int hf.continuous
  have hh (n : ℕ) (_ : n ∈ range 73) := partialRadial_int F n
  rw [mul_sum,plane hc hi,← integral_const_mul]
  trans ∑ n ∈ range 73, ∫ r in Ioi (0:ℝ), partialRadial F n r
  · exact sum_le_sum fun n hn => partialRadial_lower F (Nat.le_of_lt_succ (mem_range.mp hn))
  rw [← integral_finsetSum _ (f := partialRadial F) hh]
  apply integral_mono_ae (integrable_finsetSum _ hh) ((plane_int hc hi).const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact sample_mono hf hr _

end FCI.Radial

namespace FCI.Box
open Hol Radial
variable {L H : ℕ} [NeZero L] [NeZero H] (t : Deformation) (v : Space L H)

def nearDouble := pairWeight^2 * ∫ z, sample (repeatVec t v) z

theorem near_lower : 91/100 * anchor t v 26 ≤ nearDouble t v := by
  have h := mul_le_mul_of_nonneg_left (sample_lower (repeatVec_diff t v))
    (by unfold pairWeight; positivity : 0 ≤ pairWeight)
  have he := repeat_price t v
  unfold nearDouble
  unfold pairWeight at h he ⊢
  linarith only [h,he,anchor_nn t v 26]

end FCI.Box
