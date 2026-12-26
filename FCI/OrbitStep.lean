module

public import FCI.MeanOrbit

/-!
# Leakage contraction at a finite time with no extensive prefactor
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


theorem orbit_variation (h : star H = H) (A : Obs E) (t : ℝ) :
    ‖orbit H A t - A‖ ≤ ‖adjointAction H A‖*|t| := by
  have hd (s) := evolve_time (generator H) A s
  have hb (s : ℝ) (_ : s ∈ Set.uIcc 0 t) :
      ‖orbit H (generator H A) s‖ ≤ ‖adjointAction H A‖ :=
    (orbit_norm h _ s).trans_eq (by rw [generator_eq,map_smul,norm_smul,Complex.norm_I,one_mul])
  simpa only [orbit,evolve_zero,one_apply_eq_self,sub_zero,Real.norm_eq_abs] using!
    (convex_uIcc (𝕜 := ℝ) 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ => (hd s).hasDerivWithinAt) hb Set.left_mem_uIcc Set.right_mem_uIcc

theorem mean_variation (h : star H = H) (A : Obs E) (ht : 0 < t) :
    ‖timeMean H A t - A‖ ≤ ‖adjointAction H A‖*t := by
  have he (s) (hs : s ∈ Set.uIoc 0 t) : ‖orbit H A s - A‖ ≤ ‖adjointAction H A‖*t := by
    rw [Set.uIoc_of_le ht.le] at hs
    exact (orbit_variation h A s).trans
      (mul_le_mul_of_nonneg_left ((abs_of_pos hs.1).le.trans hs.2) (norm_nonneg _))
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := t) (f := fun s => orbit H A s-A) he
  rw [intervalIntegral.integral_sub ((orbit_cont ..).intervalIntegrable ..)
      intervalIntegrable_const,intervalIntegral.integral_const,sub_zero,abs_of_pos ht] at hb
  have hw : timeMean H A t - A = (t⁻¹:ℝ) • (primitive H A t - t • A) := by
    rw [smul_sub,inv_smul_smul₀ ht.ne',timeMean]
  rw [hw,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)]
  exact (mul_le_mul_of_nonneg_left hb (inv_pos.mpr ht).le).trans_eq (by field_simp)

def duration (δ : ℝ) := 16/δ

theorem duration_pos (hd : 0 < δ) : 0 < duration δ := by unfold duration; positivity

theorem Gap.shrink (h : Gap V H c η δ) (A : Obs E) :
    4*‖leak V (timeMean H A (duration δ))‖ ≤ ‖leak V A‖ := by
  let t := duration δ
  have ht := duration_pos h.positive
  have ht' : (duration δ)⁻¹ = δ/16 := by rw [duration,inv_div]
  have h₁ := h.inverse _ (leak_left V (timeMean H A t)) (leak_right ..)
  have he : leak V (timeMean H A t) = timeMean H (leak V A) t :=
    mean_corners h.self h.complement h.comm A t
  rw [he,mean_commutator _ _ ht,ht'] at h₁
  have h₂ := (norm_sub_le (orbit H (leak V A) t) (leak V A)).trans
    (add_le_add (orbit_norm h.self ..) le_rfl)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (div_nonneg h.positive.le (by norm_num : (0:ℝ) ≤ 16))
  apply le_of_mul_le_mul_left _ h.positive
  rw [he]
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_right h.thin
    (norm_nonneg (timeMean H (leak V A) t)),mul_nonneg h.positive.le (norm_nonneg (leak V A))]

end Resolution
end FCI.Flow
