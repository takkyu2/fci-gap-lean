module

public import FCI.FluxCoordinates

/-!
# Recovering a pointwise value from the exact finite-volume average
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
namespace FCI.Box
open Cooling Fock Screen Flow Flow.Resolution
namespace Flux


open MeasureTheory Berry

theorem area : (volume : Measure Twist).real Berry.cell = (2*π)^2 := by
  change (volume.prod volume).real (Set.Icc (0:ℝ) (↑(2:ℕ)*π) ×ˢ Set.Icc (0:ℝ) (↑(2:ℕ)*π)) = _
  rw [measureReal_prod_prod,Real.volume_real_Icc]
  push_cast
  rw [sub_zero,max_eq_left (by positivity),sq]

theorem constant_average (z : ℂ) : avg (fun _ => z) = z := by
  rw [avg,setIntegral_const,area,Complex.real_smul]
  push_cast
  have hp := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  field_simp

theorem average_bound {f : Twist → ℂ} {z : ℂ} {b : ℝ}
    (hi : Continuous f) (h : ∀ t ∈ Berry.cell, ‖f t-z‖ ≤ b) : ‖avg f - z‖ ≤ b := by
  have he : avg f - z = avg (fun t => f t - z) := by
    conv_lhs => rw [← constant_average z]
    rw [avg,avg,avg,integral_sub (integrable_cell hi) (integrable_cell continuous_const),sub_div]
  have hx : ‖∫ t in Berry.cell, f t - z‖ ≤ ∫ _t in Berry.cell, b := by
    refine norm_integral_le_of_norm_le
      ((continuous_const : Continuous (fun _ : Twist => b)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)) ?_
    exact (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono h
  rw [setIntegral_const,area,smul_eq_mul] at hx
  rw [he,avg,norm_div,norm_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos]
  push_cast
  rw [Complex.norm_ofNat,div_le_iff₀ (by positivity),mul_comm b]
  exact hx

variable {L H : ℕ} {S : Family L H}

theorem equal_cont (hs : Smooth S) : Continuous (equalHall S) := by
  have ha := hs.deriv dx
  have hb := hs.deriv dy
  have hc : Smooth (fun t => Berry.D dx S t * Berry.D dy S t -
      Berry.D dy S t * Berry.D dx S t) :=
    fun i j => ((ha.mul hb) i j).sub ((hb.mul ha) i j)
  exact continuous_const.mul ((hs.mul hc).tr.continuous)

end Flux
end FCI.Box
