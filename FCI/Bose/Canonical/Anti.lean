module

public import FCI.Bose.Canonical.Exchange
public import FCI.CircleSeries
public import FCI.Bose.Cert.Margins

/-!
# Signed radial moments of bosonic exchange and their absolute bound
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical
open Box MeasureTheory Hol Radial Metric
open Set (Ioi)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def term (F : ℂ → E) (n : ℕ) (r : ℝ) :=
  2*π * 2 * (-1)^n * ‖tay F n‖^2 * moment (4/3) n r

theorem term_int (F : ℂ → E) (n : ℕ) : IntegrableOn (term F n) (Ioi 0) :=
  (moment_int (by norm_num) n).const_mul _

theorem term_abs (F : ℂ → E) (n : ℕ) :
    ∫ r in Ioi (0:ℝ), ‖(term F n r:ℂ)‖ ≤
      2*π * ((2 + 3*(n:ℝ))*‖tay F n‖^2 * amount (4/3) n) := by
  have h : (∫ r in Ioi (0:ℝ), ‖(term F n r:ℂ)‖) =
      ∫ r in Ioi (0:ℝ), 2*π * 2 * ‖tay F n‖^2 * moment (4/3) n r := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    simp only [term,Complex.norm_real,norm_mul,norm_pow,norm_neg,norm_one,one_pow,
      Real.norm_eq_abs,abs_norm,abs_of_pos pi_pos,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_nonneg (moment_nn _ n (le_of_lt hr)),mul_one]
  rw [h,integral_const_mul,moment_eq (by norm_num)]
  have ha := amount_pos (show (0:ℝ)<4/3 by norm_num) n
  exact le_of_sub_nonneg (by ring_nf; positivity)

theorem term_value (F : ℂ → E) (n : ℕ) :
    2*weight^2 * (∫ r in Ioi (0:ℝ), term F n r) =
      EvenCert.signedCoeff n * (weight * Hol.mass (2/3) F n) := by
  unfold term
  rw [integral_const_mul,moment_eq (by norm_num),mul_assoc _ (‖tay F n‖^2),amount_mass]
  rw [EvenCert.signedCoeff,weight,show (-1/2:ℝ)^n = (-1)^n * (1/2:ℝ)^n by rw [← mul_pow]; congr 1; ring]
  have hp := pi_pos.ne'
  field_simp
  ring

variable [CompleteSpace E] {F : ℂ → E} {C R : ℝ}

theorem angular (hf : Differentiable ℂ F) (hR : 0 < R) :
    HasSum (fun n => (term F n R:ℂ)) (R • (2*π) • circleAverage (antipode F) 0 R) := by
  have he : circleAverage (antipode F) 0 R = circleAverage (fun z =>
      (2 * (exp (-(4/3)*R^2):ℂ)) • ⟪F (-z),F z⟫_ℂ) 0 R := by
    apply circleAverage_congr_sphere
    intro z hz
    simp only [antipode,bell,(mem_sphere_zero_iff_norm.mp hz).trans (abs_of_pos hR),smul_eq_mul]
  rw [he,circleAverage_fun_smul,Complex.real_smul,Complex.real_smul,smul_eq_mul]
  refine ((((antipodal hf hR).mul_left (2 * (exp (-(4/3)*R^2):ℂ))).mul_left
    ((2*π:ℝ):ℂ)).mul_left (R:ℂ)).congr_fun fun n => ?_
  unfold term moment
  push_cast
  ring

end FCI.Bose.Canonical
