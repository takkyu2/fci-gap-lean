module

public import FCI.OffDiagonal
public import FCI.FlowCharge

/-!
# Finite-time means and their compatibility with the spectral decomposition
-/

@[expose] public section
noncomputable section
open Real Finset Module MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Flow
open Cooling Level
namespace Resolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {A B H K U : Obs E} {s t c a b M ε η δ : ℝ}
    {V W : Submodule ℂ E} {u v : E}


def timeMean (H A : Obs E) (t : ℝ) := (t⁻¹:ℝ) • primitive H A t

theorem timeMean_norm (hh : star H = H) (ht : 0 < t) (A : Obs E) : ‖timeMean H A t‖ ≤ ‖A‖ := by
  rw [timeMean,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)]
  have he := primitive_norm hh A t
  rw [abs_of_pos ht] at he
  exact (mul_le_mul_of_nonneg_left he (inv_pos.mpr ht).le).trans_eq
    (by field_simp)

theorem timeMean_self (hh : star H = H) (ha : star A = A) (t : ℝ) :
    star (timeMean H A t) = timeMean H A t := by
  rw [timeMean,star_smul,star_trivial,primitive_star hh ha]

theorem mean_corners (hh : star H = H) (hv : Commute V.starProjection H)
    (hw : Commute W.starProjection H) (A : Obs E) (t : ℝ) :
    V.starProjection * timeMean H A t * W.starProjection =
      timeMean H (V.starProjection * A * W.starProjection) t := by
  let F := sandwich V.starProjection W.starProjection
  have he (s : ℝ) : F (orbit H A s) = orbit H (F A) s := by
    let U := evolve (Complex.I • H) s
    have h₁ : Commute V.starProjection U :=
      ((hv.smul_right Complex.I).smul_right s).exp_right
    have h₂ : Commute W.starProjection (star U) := Commute.star_right
      (by rw [proj_star]; exact ((hw.smul_right Complex.I).smul_right s).exp_right)
    rw [orbit_eq hh,orbit_eq hh]
    change F (U*A*star U) = U*F A*star U
    unfold F
    rw [sandwich_apply,sandwich_apply,← mul_assoc,← mul_assoc,h₁.eq]
    simp only [mul_assoc,h₂.eq]
  have hi := F.intervalIntegral_comp_comm ((orbit_cont H A).intervalIntegrable (μ := volume) 0 t)
  simp only [he] at hi
  change _ = F (primitive H A t) at hi
  rw [timeMean,timeMean,mul_smul_comm,smul_mul_assoc]
  exact congrArg ((t⁻¹:ℝ) • ·) (by simpa only [F,sandwich_apply,primitive] using! hi.symm)

theorem mean_commutator (H A : Obs E) (ht : 0 < t) :
    ‖adjointAction H (timeMean H A t)‖ = t⁻¹ * ‖orbit H A t - A‖ := by
  have he := primitive_comm H A t
  rw [map_smul] at he
  rw [timeMean,← Complex.coe_smul,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr ht),← he,norm_smul,Complex.norm_I,one_mul]

end Resolution
end FCI.Flow
