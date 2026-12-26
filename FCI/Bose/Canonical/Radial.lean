module

public import FCI.Bose.Canonical.Triple
public import FCI.RadialMask
public import FCI.Bose.Cert.Reserve

/-!
# Positive Gaussian moments for a Hilbert-valued entire function
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical
open Box MeasureTheory Hol Radial Metric
open Set (Ioi)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable [CompleteSpace E] {F : ℂ → E} {b : ℝ}

def gauss (b : ℝ) (F : ℂ → E) (u : ℂ) := bell b u * ‖F u‖^2

omit [InnerProductSpace ℂ E] [CompleteSpace E] in
theorem gauss_cont (hf : Continuous F) (b : ℝ) : Continuous (gauss b F) :=
  (bell_cont b).mul (hf.norm.pow 2)

omit [InnerProductSpace ℂ E] [CompleteSpace E] in
theorem gauss_average (b : ℝ) (F : ℂ → E) {r : ℝ} (hr : 0 < r) :
    circleAverage (gauss b F) 0 r =
      exp (-b*r^2) * circleAverage (fun z => ‖F z‖^2) 0 r := by
  rw [← smul_eq_mul,← circleAverage_fun_smul]
  apply circleAverage_congr_sphere
  intro z hz
  simp only [gauss,bell,(mem_sphere_zero_iff_norm.mp hz).trans (abs_of_pos hr),smul_eq_mul]

theorem gauss_lower (hf : Differentiable ℂ F) (hb : 0 < b) (hi : Integrable (gauss b F)) (N : ℕ) :
    ∑ n ∈ range N, π/b * Hol.mass b F n ≤ ∫ z, gauss b F z := by
  have hc := gauss_cont hf.continuous b
  let f (n : ℕ) (r : ℝ) := 2*π * ‖tay F n‖^2 * moment b n r
  have hh (n : ℕ) (_ : n ∈ range N) : IntegrableOn (f n) (Ioi 0) :=
    (moment_int hb n).const_mul _
  rw [Radial.plane hc hi]
  trans ∑ n ∈ range N, ∫ r in Ioi (0:ℝ), f n r
  · apply le_of_eq
    apply sum_congr rfl
    intro n _
    simp only [f,integral_const_mul,moment_eq hb,amount,Hol.mass,pow_succ]
    field_simp
  rw [← integral_finsetSum _ (f := f) hh]
  apply integral_mono_ae (integrable_finsetSum _ hh) (plane_int hc hi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr' : 0 < r := hr
  rw [gauss_average b F hr',smul_eq_mul,smul_eq_mul,← mul_assoc (2*π),← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (radial_le hf hr' N) (by positivity))
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun n _ => by unfold f moment; ring)

end FCI.Bose.Canonical
