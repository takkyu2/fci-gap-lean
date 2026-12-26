module

public import FCI.SwitchVariation
public import FCI.FluxObservable

/-!
# Normalization in Hall units and comparison with the static curvature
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

open Box.Flux

theorem hall_factor (H A B P : Obs E) (η : ℝ) :
    response H A B P η = unitHall • ((2*(η:ℂ))⁻¹ • (P*raw H A B η*P)) := by
  rw [response,smul_smul]
  simp only [raw,bracket,unitHall,Nat.cast_ofNat,div_eq_mul_inv]

theorem change_sign (hh : star H = H) (he : 0 < η) (A B P : Obs E) :
    response H (-A) (-B) P η = response H A B P η := by
  simp only [response,laplace_neg hh he,neg_mul_neg]

theorem rate_size (he : 0 < η) : ‖2*(η:ℂ)‖ = 2*η := by
  rw [norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he]

theorem raw_norm (he : 0 < η) (hr : ‖P*raw H A B η*P - (2*(η:ℂ)) • Z‖ ≤ a)
    (hx : ‖Z-X‖ ≤ b) :
    ‖response H A B P η-unitHall • X‖ ≤ 8*(a/(2*η) + b) := by
  have hi : 2*(η:ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr he.ne')
  rw [hall_factor,← smul_sub,norm_smul]
  apply (mul_le_mul unit_norm le_rfl (norm_nonneg _) (by norm_num)).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (norm_sub_le_norm_sub_add_norm_sub _ Z _).trans (add_le_add ?_ hx)
  rw [show (2*(η:ℂ))⁻¹ • (P*raw H A B η*P) - Z =
      (2*(η:ℂ))⁻¹ • (P*raw H A B η*P - (2*(η:ℂ)) • Z) by
    rw [smul_sub,inv_smul_smul₀ hi],norm_smul,norm_inv,rate_size he,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hr (by positivity)

end FCI.Switch
