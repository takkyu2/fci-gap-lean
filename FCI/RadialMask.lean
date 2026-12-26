module

public import FCI.RepeatPrice

/-!
# A compactly supported radial weight and a lower bound by finitely many modes
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set Metric Finset
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Radial
open Hol

def taper (r : ℝ) := max 0 (1-r^2/4096)
def mask (z : ℂ) := taper ‖z‖

theorem mask_cont : Continuous mask := by unfold mask taper; fun_prop
theorem mask_nn (z : ℂ) : 0 ≤ mask z := le_max_left ..
theorem mask_le (z : ℂ) : mask z ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (by positivity))
theorem mask_zero {z : ℂ} (hz : 64 ≤ ‖z‖) : mask z = 0 :=
  max_eq_left (by nlinarith)

theorem mask_int {f : ℂ → ℝ} (hf : Continuous f) :
    Integrable (fun z => mask z * f z) := by
  apply (mask_cont.mul hf).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 64)
  intro z hz
  rw [mem_closedBall_zero_iff]
  by_contra! h
  exact hz (by simp [mask_zero h.le])

theorem plane_int {f : ℂ → ℝ} (hc : Continuous f) (hi : Integrable f) :
    IntegrableOn (fun r => r • (2*π) • circleAverage f 0 r) (Ioi (0:ℝ)) := by
  have h := polar_int hc hi
  rw [Complex.polarCoord_target] at h
  change Integrable (fun p : ℝ × ℝ => p.1 • f (Complex.polarCoord.symm p))
    ((volume.prod volume).restrict (Ioi (0:ℝ) ×ˢ Ioo (-π) π)) at h
  rw [← Measure.prod_restrict] at h
  simpa only [IntegrableOn,integral_smul,angle] using h.integral_prod_left

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : ℂ → E}

theorem radial_series (hf : Differentiable ℂ F) {r : ℝ} (hr : 0 < r) :
    HasSum (fun n => r^(2*n) * ‖tay F n‖^2) (circleAverage (fun z => ‖F z‖^2) 0 r) := by
  have he (x : E) : ⟪x,x⟫_ℂ = ((‖x‖^2:ℝ):ℂ) := by
    rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]; rfl
  have h := circle_series hf hf hr (c := 1) norm_one
  simp only [one_mul,map_one,one_pow,he,← Complex.ofReal_pow,← Complex.ofReal_mul,
    circleAverage_def,intervalIntegral.integral_of_le (by positivity : 0 ≤ 2*π),
    integral_complex_ofReal] at h
  simpa only [circleAverage_def,intervalIntegral.integral_of_le (by positivity : 0 ≤ 2*π),
    Complex.reCLM_apply,Complex.real_smul,Complex.re_ofReal_mul,Complex.ofReal_re,
    smul_eq_mul] using! Complex.reCLM.hasSum h

theorem radial_le (hf : Differentiable ℂ F) {r : ℝ} (hr : 0 < r) (N : ℕ) :
    ∑ n ∈ range N, r^(2*n) * ‖tay F n‖^2 ≤ circleAverage (fun z => ‖F z‖^2) 0 r := by
  have h := radial_series hf hr
  rw [← h.tsum_eq]
  exact h.summable.sum_le_tsum _ (by intros; positivity)

end FCI.Radial
