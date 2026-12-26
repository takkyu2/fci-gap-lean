module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Plane integrals as integrals of circular means
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
namespace FCI.Radial

def bell (b : ℝ) (u : ℂ) := exp (-b * ‖u‖^2)

theorem bell_pos (b : ℝ) (u : ℂ) : 0 < bell b u := exp_pos _

theorem bell_cont (b : ℝ) : Continuous (bell b) := by unfold bell; fun_prop

theorem bell_total {b : ℝ} (hb : 0 < b) : ∫ u, bell b u = π / b := by
  unfold bell
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  norm_num [Complex.finrank_real_complex]

theorem bell_int {b : ℝ} (hb : 0 < b) : Integrable (bell b) := by
  by_contra h
  exact (div_pos pi_pos hb).ne' ((bell_total hb).symm.trans (integral_undef h))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E}

theorem polar_int (hc : Continuous f) (hi : Integrable f) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 • f (Complex.polarCoord.symm p)) Complex.polarCoord.target := by
  have hc' : Continuous (fun p : ℝ × ℝ => p.1 • f (Complex.polarCoord.symm p)) := by
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  refine ⟨hc'.aestronglyMeasurable,?_⟩
  have hh := hi.hasFiniteIntegral
  unfold HasFiniteIntegral at *
  rw [← Complex.lintegral_comp_polarCoord_symm] at hh
  refine lt_of_eq_of_lt ?_ hh
  apply setLIntegral_congr_fun Complex.polarCoord.open_target.measurableSet
  intro p hp
  dsimp only
  rw [eNorm_smul,Real.eNorm_eq_ofReal hp.1.le]
  rfl

theorem angle (f : ℂ → E) (r : ℝ) :
    ∫ θ in Ioo (-π) π, f (Complex.polarCoord.symm (r,θ)) =
      (2*π) • circleAverage f 0 r := by
  have he : ∀ θ, Complex.polarCoord.symm (r,θ) = circleMap 0 r θ := by
    intro θ
    rw [Complex.polarCoord_symm_apply,circleMap_zero,Complex.exp_mul_I]
    simp
  simp only [he]
  rw [circleAverage_eq_integral_add (-π),
    intervalIntegral.integral_comp_add_right (fun θ => f (circleMap 0 r θ)),
    zero_add,show 2*π + -π = π by ring,smul_inv_smul₀ (by positivity : 2*π ≠ 0),
    intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π)]
  exact setIntegral_congr_set Ioo_ae_eq_Ioc

theorem plane (hc : Continuous f) (hi : Integrable f) :
    ∫ z, f z = ∫ r in Ioi (0:ℝ), r • (2*π) • circleAverage f 0 r := by
  have hp := polar_int hc hi
  rw [Complex.polarCoord_target] at hp
  rw [← Complex.integral_comp_polarCoord_symm]
  exact (setIntegral_prod _ hp).trans (by simp only [integral_smul,angle])

theorem plane_congr {g : ℂ → E} (hc : Continuous f) (hi : Integrable f)
    (hd : Continuous g) (hj : Integrable g) (he : ∀ r > 0,
      circleAverage f 0 r = circleAverage g 0 r) : ∫ z, f z = ∫ z, g z := by
  rw [plane hc hi,plane hd hj]
  exact setIntegral_congr_fun measurableSet_Ioi fun r hr => by rw [he r hr]

end FCI.Radial
