module

public import FCI.Switch
public import FCI.Variation
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The switched orbit and its matrix elements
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

theorem laplace_eq (h : star H = H) (A : Obs E) (η : ℝ) :
    laplace H A η = ∫ t in Set.Ioi (0:ℝ), exp (-η*t) • orbit H A (-t) := by
  simp only [laplace,orbit_eq h,evolve]

theorem damped_int (h : star H = H) (he : 0 < η) (A : Obs E) :
    IntegrableOn (fun t => exp (-η*t) • orbit H A (-t)) (Set.Ioi (0:ℝ)) := by
  have hi : IntegrableOn (fun t => exp (-η*t)*‖A‖) (Set.Ioi (0:ℝ)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr he) 0).mul_const _
  apply hi.mono'
  · exact ((show Continuous (fun t => exp (-η*t)) by fun_prop).smul
      ((orbit_cont H A).comp continuous_neg)).aestronglyMeasurable
  refine Eventually.of_forall fun t => ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left (orbit_norm h _ _) (exp_pos _).le

theorem laplace_bound (h : star H = H) (he : 0 < η) (A : Obs E) :
    ‖laplace H A η‖ ≤ ‖A‖ / η := by
  rw [laplace_eq h]
  have hi : IntegrableOn (fun t => exp (-η*t)*‖A‖) (Set.Ioi (0:ℝ)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr he) 0).mul_const _
  refine (norm_integral_le_of_norm_le hi ?_).trans_eq ?_
  · refine Eventually.of_forall fun t => ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left (orbit_norm h _ _) (exp_pos _).le
  rw [integral_mul_const,integral_exp_mul_Ioi (neg_lt_zero.mpr he),mul_zero,exp_zero]
  ring

def pole (η ω : ℝ) := (η:ℂ) + (ω:ℂ)*Complex.I

theorem pole_real (η ω : ℝ) : (pole η ω).re = η := by simp [pole]

theorem pole_ne (he : 0 < η) (ω : ℝ) : pole η ω ≠ 0 := by
  intro hh
  exact he.ne' (by rw [← pole_real η ω,hh]; rfl)

theorem laplace_entry (h : star H = H) (he : 0 < η)
    (hu : H u = (α:ℂ) • u) (hv : H v = (β:ℂ) • v) (A : Obs E) :
    ⟪u,laplace H A η v⟫_ℂ = ⟪u,A v⟫_ℂ / pole η (α-β) := by
  have hi := damped_int h he A
  rw [laplace_eq h,ContinuousLinearMap.integral_apply hi,
    ← integral_inner (hi.apply_continuousLinearMap v) u]
  let z := -pole η (α-β)
  have hz : z.re < 0 := by simp [z,pole_real,he]
  trans ∫ t in Set.Ioi (0:ℝ), Complex.exp (z*(t:ℂ)) * ⟪u,A v⟫_ℂ
  · refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [smul_apply,← Complex.coe_smul,inner_smul_right,matrix_orbit h hu hv,
      wave,Complex.ofReal_exp,← mul_assoc,← Complex.exp_add]
    simp only [z,pole,Complex.ofReal_mul,Complex.ofReal_neg]
    ring_nf
  rw [integral_mul_const,integral_exp_mul_complex_Ioi hz,Complex.ofReal_zero,
    mul_zero,Complex.exp_zero,show z = -pole η (α-β) from rfl]
  ring

end FCI.Switch
