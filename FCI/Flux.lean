module

public import FCI.Edge
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrating projector curvature on the oriented twist square

The derivatives on the two pairs of sides are integrated separately. The
factor of three for the equal mixture occurs only in the Hall response.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open scoped ContDiff
namespace FCI.Berry
open Box

variable {U : Type*} [Fintype U]

theorem equal_mean (P : Twist → Matrix U U ℂ) :
    avg (equalHall P) = chern P / 3 := by
  unfold avg equalHall chern
  rw [integral_const_mul]
  push_cast
  have hp := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  field_simp

theorem integrable_cell {f : Twist → ℂ} (hf : Continuous f) :
    IntegrableOn f cell :=
  hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

abbrev side := (volume : Measure ℝ).restrict (Icc 0 (2*π))

theorem side_prod : side.prod side = (volume : Measure Twist).restrict cell := by
  unfold side cell
  exact Measure.prod_restrict _ _

variable {b : Twist → ℂ}

theorem sweepX (hb : ContDiff ℝ ∞ b) (c : ℂ)
    (h : ∀ t, b (turnX t) - b t = c) :
    ∫ t in cell, dir dx b t = (2*(π:ℂ))*c := by
  have hi := (smooth_deriv hb dx).continuous
  have hu : Integrable (dir dx b) (side.prod side) := by
    rw [side_prod]
    exact integrable_cell hi
  have step (y : ℝ) : ∫ x in Icc 0 (2*π), dir dx b (x,y) = c := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by positivity)]
    have ha (x : ℝ) : HasDerivAt (fun x => b (x,y)) (dir dx b (x,y)) x :=
      ((hb.differentiable (by simp) (x,y)).hasFDerivAt).comp_hasDerivAt x
        ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => ha x)
      ((hi.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)]
    simpa [turnX] using h (0,y)
  rw [← side_prod,integral_prod_symm _ hu]
  unfold side
  simp only [step,setIntegral_const,Real.volume_real_Icc,sub_zero,
    max_eq_left (show (0:ℝ) ≤ 2*π by positivity),Complex.real_smul,Complex.ofReal_mul,
    Complex.ofReal_ofNat]

theorem sweepY (hb : ContDiff ℝ ∞ b) (c : ℂ)
    (h : ∀ t, b (turnY t) - b t = c) :
    ∫ t in cell, dir dy b t = (2*(π:ℂ))*c := by
  have hi := (smooth_deriv hb dy).continuous
  have hu : Integrable (dir dy b) (side.prod side) := by
    rw [side_prod]
    exact integrable_cell hi
  have step (x : ℝ) : ∫ y in Icc 0 (2*π), dir dy b (x,y) = c := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by positivity)]
    have ha (y : ℝ) : HasDerivAt (fun y => b (x,y)) (dir dy b (x,y)) y :=
      ((hb.differentiable (by simp) (x,y)).hasFDerivAt).comp_hasDerivAt y
        ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => ha y)
      ((hi.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)]
    simpa [turnY] using h (x,0)
  rw [← side_prod,integral_prod _ hu]
  unfold side
  simp only [step,setIntegral_const,Real.volume_real_Icc,sub_zero,
    max_eq_left (show (0:ℝ) ≤ 2*π by positivity),Complex.real_smul,Complex.ofReal_mul,
    Complex.ofReal_ofNat]

theorem Frame.flux {Y : Twist → Matrix U (Fin 3) ℂ} (h : Frame Y)
    (hx : ∀ t, connection Y dy (turnX t) - connection Y dy t = Complex.I / 2)
    (hy : ∀ t, connection Y dx (turnY t) - connection Y dx t = -(Complex.I / 2)) :
    chern (proj Y) = 1 ∧ avg (equalHall (proj Y)) = 1/3 := by
  have hc : chern (proj Y) = 1 := by
    rw [chern,funext h.curl,integral_sub
      (integrable_cell (smooth_deriv (h.smooth_conn dy) dx).continuous)
      (integrable_cell (smooth_deriv (h.smooth_conn dx) dy).continuous),
      sweepX (h.smooth_conn dy) _ hx,sweepY (h.smooth_conn dx) _ hy]
    have hp := Complex.ofReal_ne_zero.mpr pi_pos.ne'
    field_simp
    ring
  exact ⟨hc,by rw [equal_mean,hc]⟩

end FCI.Berry
