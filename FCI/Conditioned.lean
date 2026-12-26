module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The spectral-measure step in the conditioned comparison

The first coordinate is nonnegative local energy, the second one is excess
density over 1/3. The measure is the *post-annihilation* measure. The
argument neither divides by the energy on the zero fibre nor assumes a
positive lower bound for nonzero energies. The refill integrals are clipped
from below by bounded test functions to avoid uniform integrability assumptions.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Real Topology

namespace FCI.Conditioned

abbrev Plane := ℝ × ℝ

def weight (j : ℕ) (u : ℝ) : ℝ :=
  Real.sin (Real.pi * (1 - Real.exp (-(u * j))) / 2)^2

def test (b : ℝ) (j : ℕ) (z : Plane) : ℝ :=
  weight j z.1 * (1 - z.2 / (2*b*z.1))

theorem weight_limit {u : ℝ} (hu : 0 < u) :
    Tendsto (fun j : ℕ => weight j u) atTop (𝓝 1) := by
  have hn : Tendsto (fun j : ℕ => u * j) atTop atTop :=
    Tendsto.const_mul_atTop hu tendsto_natCast_atTop_atTop
  have he : Tendsto (fun j : ℕ => exp (-(u*j))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hn)
  have hh := (Real.continuous_sin.tendsto _).comp
    (((tendsto_const_nhds (x := (1:ℝ))).sub he).const_mul Real.pi |>.div_const 2)
  simpa [weight, Function.comp_def] using hh.pow 2

variable {ν : Measure Plane} [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
/-- What (R5) needs to provide on the zero-energy fibre. -/
theorem zero_fibre (hv : Integrable (fun z => z.2^2) ν)
    (hz : (∫ z in {p : Plane | p.1 = 0}, z.2^2 ∂ν) = 0) :
    ∀ᵐ z ∂ν, z.1 = 0 → z.2 = 0 := by
  have hs : MeasurableSet {p : Plane | p.1 = 0} :=
    measurableSet_eq_fun measurable_fst measurable_const
  have h := (integral_eq_zero_iff_of_nonneg_ae
    (μ := ν.restrict {p : Plane | p.1 = 0}) (f := fun z : Plane => z.2^2)
    (.of_forall fun z => sq_nonneg z.2) hv.integrableOn).mp hz
  have hh := (ae_restrict_iff' hs).mp h
  filter_upwards [hh] with z h
  intro e
  exact sq_eq_zero_iff.mp (h e)

omit [IsProbabilityMeasure ν] in
/-- Only a second moment of the excess density is needed for integrability.
In particular the inverse first coordinate need not be integrable. -/
theorem weight_ratio (j : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    weight j u / u ≤ Real.pi * j / 2 := by
  rcases hu.eq_or_lt with h|h
  · rw [← h, div_zero]
    positivity
  rw [div_le_iff₀ h]
  let x := Real.pi * (1-exp (-(u*j))) / 2
  have hx : 0 ≤ x := by
    have hp := Real.exp_le_one_iff.mpr (show -(u*(j:ℝ)) ≤ 0 by
      exact neg_nonpos.mpr (by positivity))
    exact div_nonneg (mul_nonneg pi_pos.le (sub_nonneg.mpr hp)) (by norm_num)
  calc
    weight j u = |sin x|^2 := (sq_abs _).symm
    _ ≤ |sin x| := by nlinarith [abs_nonneg (sin x), Real.abs_sin_le_one x]
    _ ≤ |x| := Real.abs_sin_le_abs
    _ = x := abs_of_nonneg hx
    _ ≤ Real.pi*j/2*u := by
      have hr := mul_le_mul_of_nonneg_left
        (show 1 - exp (-(u*(j:ℝ))) ≤ u*j by linarith [Real.add_one_le_exp (-(u*(j:ℝ)))])
        Real.pi_pos.le
      unfold x
      linarith

theorem integrable_test {b : ℝ} (hb : 0 < b) (hu : ∀ᵐ z ∂ν, 0 ≤ z.1)
    (hv : Integrable (fun z => z.2^2) ν) (j : ℕ) :
    Integrable (test b j) ν := by
  let c := (Real.pi*j/2)/(2*b)
  have hc : 0 ≤ c := by unfold c; positivity
  have hh : Integrable (fun z : Plane => 1 + c*(1 + z.2^2)) ν :=
    (integrable_const _).add (((integrable_const _).add hv).const_mul _)
  apply hh.mono'
  · apply Measurable.aestronglyMeasurable
    unfold test weight
    fun_prop
  filter_upwards [hu] with z hz
  have hw : 0 ≤ weight j z.1 := sq_nonneg _
  have ha : |z.2| ≤ 1 + z.2^2 := by nlinarith [sq_nonneg (|z.2| - 1/2), sq_abs z.2]
  have he : test b j z = weight j z.1 - (weight j z.1 / z.1 / (2*b)) * z.2 := by
    unfold test
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [Real.norm_eq_abs, he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hw, abs_of_nonneg (show 0 ≤ weight j z.1 / z.1 / (2*b)
    from by positivity)]
  exact add_le_add (Real.sin_sq_le_one _)
    (mul_le_mul (div_le_div_of_nonneg_right (weight_ratio j hz) (by positivity))
      ha (abs_nonneg _) hc)

theorem select {b : ℝ} (hb : 0 < b) (hu : ∀ᵐ z ∂ν, 0 ≤ z.1)
    (hv : Integrable (fun z => z.2^2) ν)
    (hz : (∫ z in {p : Plane | p.1 = 0}, z.2^2 ∂ν) = 0)
    (hcost : ∀ j, (∫ z, test b j z ∂ν) ≤ 1) :
    0 < ν {z | 0 ≤ z.2} := by
  have hi := integrable_test hb hu hv
  by_contra! he
  have hl := measure_eq_zero_iff_ae_notMem.mp (nonpos_iff_eq_zero.mp he)
  have hgood : ∀ᵐ z ∂ν, 0 < z.1 ∧ z.2 < 0 := by
    filter_upwards [hu, zero_fibre hv hz, hl] with z h₁ h₂ h₃
    have hn : z.2 < 0 := lt_of_not_ge h₃
    exact ⟨lt_of_le_of_ne h₁ (fun h => hn.ne (h₂ h.symm)), hn⟩
  let g : Plane → ℝ := fun z => min 1 (-z.2 / (2*b*z.1))
  have hg : Measurable g := by unfold g; fun_prop
  have hgpos : ∀ᵐ z ∂ν, 0 < g z := by
    filter_upwards [hgood] with z h
    exact lt_min zero_lt_one (div_pos (neg_pos.mpr h.2) (by have := h.1; positivity))
  have hg1 : ∀ z, g z ≤ 1 := fun _ => min_le_left _ _
  have hgi : Integrable g ν := by
    refine (integrable_const (1:ℝ)).mono' hg.aestronglyMeasurable ?_
    filter_upwards [hgpos] with z h
    rw [Real.norm_eq_abs, abs_of_pos h]
    exact hg1 z
  let F (j : ℕ) (z : Plane) : ℝ := weight j z.1 * (1 + g z)
  have hm (j) : AEStronglyMeasurable (F j) ν := by
    apply Measurable.aestronglyMeasurable
    unfold F weight
    fun_prop
  have hd (j) : ∀ᵐ z ∂ν, ‖F j z‖ ≤ (2:ℝ) := by
    filter_upwards [hgpos] with z h
    have ha : 0 ≤ weight j z.1 := sq_nonneg _
    have ht : weight j z.1 ≤ 1 := Real.sin_sq_le_one _
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ F j z from
      mul_nonneg ha (by linarith))]
    exact (mul_le_mul ht (show 1 + g z ≤ 2 by linarith [hg1 z])
      (by linarith) zero_le_one).trans (by norm_num)
  have hle (j) : (∫ z, F j z ∂ν) ≤ 1 := by
    refine (integral_mono_ae ((integrable_const (2:ℝ)).mono' (hm j) (hd j))
      (hi j) (.of_forall fun z => ?_)).trans (hcost j)
    apply mul_le_mul_of_nonneg_left _ (show 0 ≤ weight j z.1 from sq_nonneg _)
    rw [sub_eq_add_neg, ← neg_div]
    exact add_le_add le_rfl (min_le_right _ _)
  have ht : Tendsto (fun j => ∫ z, F j z ∂ν) atTop (𝓝 (∫ z, 1 + g z ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence _ hm (integrable_const 2) hd
    filter_upwards [hgood] with z h
    simpa [F] using (weight_limit h.1).mul_const (1+g z)
  have hbnd := le_of_tendsto ht (Eventually.of_forall hle)
  rw [integral_add (integrable_const _) hgi] at hbnd
  have h1 : (∫ _z : Plane, (1:ℝ) ∂ν) = 1 := by simp
  rw [h1] at hbnd
  have hnn : 0 ≤ᵐ[ν] g := hgpos.mono fun _ h => h.le
  have heq := (integral_eq_zero_iff_of_nonneg_ae hnn hgi).mp
    (le_antisymm (by linarith) (integral_nonneg_of_ae hnn))
  obtain ⟨z,hp,he'⟩ := (hgpos.and heq).exists
  exact hp.ne' he'

end FCI.Conditioned
