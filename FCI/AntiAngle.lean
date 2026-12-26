module

public import FCI.CircleSeries
public import FCI.RelativeCost
public import FCI.BellMoment

/-!
# Angular series of the exchanged pair and spectator
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Metric
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Hol
open Radial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : ℂ → E} {R : ℝ}

omit [CompleteSpace E] in
theorem euler_cov (F : ℂ → E) (z : ℂ) (hz : ‖z‖ = R) :
    euler F (2/3*R^2) z = z • covDeriv F z := by
  rw [euler,covDeriv,smul_add,← mul_smul z,← hz,Complex.ofReal_mul,← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj]
  push_cast
  module

omit [CompleteSpace E] in
theorem antipodal_cov (F : ℂ → E) (hR : 0 < R) (z : ℂ) (hz : ‖z‖ = R) :
    ⟪covDeriv F (-z),covDeriv F z⟫_ℂ = (-((R:ℂ)^2)⁻¹) *
      ⟪euler F (2/3*R^2) (-z),euler F (2/3*R^2) z⟫_ℂ := by
  rw [euler_cov F z hz,euler_cov F (-z) (by rwa [norm_neg]),inner_smul_left,inner_smul_right,
    map_neg,← mul_assoc (-(conj z)),neg_mul (conj z),Complex.conj_mul',hz]
  have hn := Complex.ofReal_ne_zero.mpr hR.ne'
  field_simp

theorem exchange_angle (hf : Differentiable ℂ F) (hR : 0 < R) :
    circleAverage (exchangeForm F) 0 R =
      (exp (-(4/3)*R^2):ℂ) * ((4/3:ℂ)*circleAverage (fun z => ⟪F (-z),F z⟫_ℂ) 0 R +
        (-((R:ℂ)^2)⁻¹)*circleAverage (fun z =>
          ⟪euler F (2/3*R^2) (-z),euler F (2/3*R^2) z⟫_ℂ) 0 R) := by
  let G := euler F (2/3*R^2)
  let a : ℂ := 4/3
  let b := -((R:ℂ)^2)⁻¹
  have h₁ : Continuous (fun z => a • ⟪F (-z),F z⟫_ℂ) :=
    (continuous_const (y := a)).smul ((hf.continuous.comp continuous_neg).inner (𝕜 := ℂ) hf.continuous)
  have h₂ : Continuous (fun z => b • ⟪G (-z),G z⟫_ℂ) :=
    (continuous_const (y := b)).smul (((euler_diff hf (2/3*R^2)).continuous.comp continuous_neg).inner
      (𝕜 := ℂ) (euler_diff hf (2/3*R^2)).continuous)
  have he : circleAverage (exchangeForm F) 0 R = circleAverage (fun z =>
      (exp (-(4/3)*R^2):ℂ) • (a • ⟪F (-z),F z⟫_ℂ + b • ⟪G (-z),G z⟫_ℂ)) 0 R := by
    apply circleAverage_congr_sphere
    intro z hz
    have hz' := (mem_sphere_zero_iff_norm.mp hz).trans (abs_of_pos hR)
    simp only [exchangeForm,bell,hz',smul_eq_mul,antipodal_cov F hR z hz',a,b,G]
  rw [he,circleAverage_fun_smul,circleAverage_fun_add
    (h₁.continuousOn.circleIntegrable hR.le) (h₂.continuousOn.circleIntegrable hR.le),
    circleAverage_fun_smul,circleAverage_fun_smul]
  rfl

theorem euler_norm (hf : Differentiable ℂ F) (n : ℕ) (a : ℝ) :
    ‖tay (euler F a) n‖^2 = ((n:ℝ)+a)^2 * ‖tay F n‖^2 := by
  rw [euler_tay hf,← Complex.ofReal_natCast,← Complex.ofReal_add,norm_smul,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]

def shellTerm (F : ℂ → E) (n : ℕ) (r : ℝ) :=
  2*π * (-1)^n * ‖tay F n‖^2 * combination n r

theorem shell_series (hf : Differentiable ℂ F) (hR : 0 < R) :
    HasSum (fun n => (shellTerm F n R:ℂ)) (R • (2*π) • circleAverage (exchangeForm F) 0 R) := by
  rw [exchange_angle hf hR,Complex.real_smul,Complex.real_smul]
  have h₁ := (antipodal hf hR).mul_left (4/3:ℂ)
  have h₂ := (antipodal (euler_diff hf (2/3*R^2)) hR).mul_left (-((R:ℂ)^2)⁻¹)
  refine ((((h₁.add h₂).mul_left (exp (-(4/3)*R^2):ℂ)).mul_left
    ((2*π:ℝ):ℂ)).mul_left (R:ℂ)).congr_fun fun n => ?_
  rw [shellTerm,combination_identity hR,euler_norm hf]
  push_cast
  ring

end FCI.Hol
