module

public import FCI.SwitchWeight
public import FCI.DriverReverse

/-!
# An absolute integral estimate at rates bounded away from zero
-/

@[expose] public section
noncomputable section
open Real Finset Module MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Switch
open Cooling Level Flow Flow.Resolution Filtering


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {A B H K U : Obs E} {s t c a b M ε η δ : ℝ}
    {V W : Submodule ℂ E} {u v : E}

variable {α β ω γ ξ : ℝ} {X Y Z P Q : Obs E}

variable {C κ : ℝ}

def fast (κ s C : ℝ) := C*exp (κ^2/(2*s))/(s/2)

theorem damp_cost (hs : 0 < s) (he : s ≤ η) (ht : 0 ≤ t) (κ : ℝ) :
    -η*t + κ*√t ≤ (-(s/2))*t + κ^2/(2*s) := by
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he ht) hs.le
  nlinarith only [hh,sq_nonneg (s*√t-κ),show s^2 * (√t)^2 = s^2*t by rw [sq_sqrt ht]]

theorem Growth.reverse (h : Growth κ H A B C) (hh : star H = H) : Growth κ H B A C := by
  intro t
  have hi := h (-t)
  rw [abs_neg] at hi
  exact (reverse_bound hh A B t).trans hi

theorem Growth.direct (h : Growth κ H A B C) (hh : star H = H) (hs : 0 < s) (he : s ≤ η) :
    ‖bracket A (laplace H B η)‖ ≤ fast κ s C := by
  have hc := h.nonneg
  rw [← show adjointAction A (laplace H B η) = bracket A (laplace H B η) by rw [action,bracket],
    laplace_eq hh,← (adjointAction A).integral_comp_comm (damped_int hh (hs.trans_le he) B)]
  have hi := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hs)) 0).mul_const
    (C*exp (κ^2/(2*s)))
  refine (norm_integral_le_of_norm_le hi ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 ≤ t := le_of_lt ht
    rw [← Complex.coe_smul,map_smul,Complex.coe_smul,norm_smul,Real.norm_eq_abs,
      abs_of_pos (exp_pos _),action]
    have hj := h (-t)
    rw [abs_neg,abs_of_nonneg ht'] at hj
    refine (mul_le_mul_of_nonneg_left hj (exp_pos _).le).trans ?_
    rw [mul_left_comm,mul_left_comm (exp _),← exp_add,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (damp_cost hs he ht' κ)) hc
  rw [integral_mul_const,integral_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hs)),mul_zero,exp_zero,fast]
  ring

theorem Growth.raw_bound (h : Growth κ H A B C) (hh : star H = H) (hs : 0 < s) (he : s ≤ η) :
    ‖raw H A B η‖ ≤ 2*fast κ s C := by
  rw [raw,two_mul]
  exact (norm_sub_le ..).trans (add_le_add (h.direct hh hs he) ((h.reverse hh).direct hh hs he))

end FCI.Switch
