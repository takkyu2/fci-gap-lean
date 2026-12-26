module

public import Mathlib.Analysis.Complex.JensenFormula

/-!
# Zero counting after measuring spectators

The index type of the scalar analytic functions is the finite set of
measurement outcomes of positive central probability. Each amplitude is
normalised separately at the centre. The boundary estimate uses their
weighted sum of squares. There is no factor depending on the number of outcomes.
-/

@[expose] public section

open Real MeasureTheory Metric MeromorphicOn
open scoped BigOperators

namespace FCI

noncomputable def logWeight (c : ℂ) (R : ℝ) (z : ℂ) : ℝ :=
  Real.log (R * ‖c - z‖⁻¹)

theorem logWeight_nonneg {c z : ℂ} {R : ℝ} (hr : 0 ≤ R)
    (hz : z ∈ closedBall c |R|) : 0 ≤ logWeight c R z := by
  rcases eq_or_ne c z with rfl|hne
  · simp [logWeight]
  have h := mem_closedBall.mp hz
  rw [dist_comm, dist_eq_norm, abs_of_nonneg hr] at h
  rw [logWeight, ← div_eq_mul_inv]
  exact log_nonneg ((one_le_div (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).mpr h)

/-- Jensen with just a subset of the zeros, including multiplicities. -/
theorem count_samples {c : ℂ} {R : ℝ} (hr : 0 < R) {S : Finset ℂ}
    (hS : ∀ z ∈ S, z ∈ closedBall c |R|)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall c |R|)) (hc : f c = 1)
    {m : ℂ → ℝ} (hm : ∀ z ∈ S, m z ≤ (divisor f (closedBall c |R|) z : ℝ)) :
    ∑ z ∈ S, m z * logWeight c R z ≤
      circleAverage (fun z => log ‖f z‖) c R := by
  classical
  let d := divisor f (closedBall c |R|)
  let U := S ∪ (d.finiteSupport (isCompact_closedBall ..)).toFinset
  let F := fun z => (d z : ℝ) * logWeight c R z
  have supp : Function.support F ⊆ ↑U := by
    intro z hz
    have hdz : z ∈ d.support := by
      change d z ≠ 0
      intro hd
      exact hz (by simp [F, hd])
    exact Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr hdz)
  rw [hf.circleAverage_log_norm (by simp [hc]), hc, norm_one, log_one, add_zero]
  change _ ≤ ∑ᶠ z, F z
  rw [finsum_eq_sum_of_support_subset _ supp]
  calc
    _ ≤ ∑ z ∈ S, F z := Finset.sum_le_sum fun z hz =>
      mul_le_mul_of_nonneg_right (hm z hz) (logWeight_nonneg hr.le (hS z hz))
    _ ≤ ∑ z ∈ U, F z := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left) ?_
      intro z hz hn
      have hdz := (Set.Finite.mem_toFinset _).mp ((Finset.mem_union.mp hz).resolve_left hn)
      have hd : 0 ≤ d z := hf.divisor_nonneg z
      exact mul_nonneg (by exact_mod_cast hd)
        (logWeight_nonneg hr.le (d.supportWithinDomain hdz))

/-- The tangent inequality also covers a zero on the circle. -/
theorem log_boundary {x B : ℝ} (hx : 0 ≤ x) (hb : 1 ≤ B) :
    2 * log x ≤ 2 * B + x^2 / exp (2*B) - 1 := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, log_zero, zero_pow (by decide : 2 ≠ 0), zero_div]
    linarith
  have hh := log_le_sub_one_of_pos (div_pos (pow_pos h 2) (exp_pos (2*B)))
  rw [log_div (by positivity) (exp_pos _).ne', log_pow, log_exp] at hh
  norm_num at hh
  linarith

variable {ι : Type*} [Fintype ι]

theorem weighted_log_boundary {w x : ι → ℝ} {B : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hx : ∀ i, 0 ≤ x i)
    (hb : 1 ≤ B) (hx2 : ∑ i, w i * (x i)^2 ≤ exp (2*B)) :
    ∑ i, w i * log (x i) ≤ B := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    show 2 * (w i * log (x i)) ≤
        w i * (2*B - 1) + w i * (x i)^2 / exp (2*B) by
      calc
        _ = w i * (2 * log (x i)) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left (log_boundary (hx i) hb) (hw i)).trans_eq
          (by ring))
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hs, ← Finset.sum_div] at h
  have hn := (div_le_one (exp_pos _)).mpr hx2
  linarith

/-- Finite spectator version of (N6). The common boundary envelope is
`exp (2*B)` for the squared norm. The outcome count may grow with R. -/
theorem spectator_jensen {c : ℂ} {R B : ℝ} {S : Finset ℂ}
    {f : ι → ℂ → ℂ} {w : ι → ℝ} {m : ι → ℂ → ℝ}
    (hr : 0 < R) (hb : 1 ≤ B) (hS : ∀ z ∈ S, z ∈ closedBall c |R|)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) (closedBall c |R|)) (hc : ∀ i, f i c = 1)
    (hm : ∀ i, ∀ z ∈ S, m i z ≤ (divisor (f i) (closedBall c |R|) z : ℝ))
    (henv : ∀ z ∈ sphere c |R|, ∑ i, w i * ‖f i z‖^2 ≤ exp (2*B)) :
    ∑ z ∈ S, (∑ i, w i * m i z) * logWeight c R z ≤ B := by
  let F : ι → ℂ → ℝ := fun i => w i • (fun z => log ‖f i z‖)
  have hi : ∀ i ∈ Finset.univ, CircleIntegrable (F i) c R :=
    fun i _ => ((hf i).mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm.const_smul
  have hu : circleAverage (fun z => ∑ i, F i z) c R ≤ B := by
    apply circleAverage_mono_on_of_le_circle (CircleIntegrable.fun_sum _ hi)
    intro z hz
    exact weighted_log_boundary hw hs (fun i => norm_nonneg _) hb (henv z hz)
  rw [circleAverage_fun_sum hi] at hu
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum ?_) hu
  intro i _
  simp only [F, circleAverage_smul, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (count_samples hr hS (hf i) (hc i) (hm i)) (hw i)

end FCI
