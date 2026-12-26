module

public import FCI.DriverLinear

/-!
# Comparing two finite-time filters through continuous linear measurements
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

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    {F G : Obs E →L[ℂ] Z}

theorem integral_difference {f g : ℝ → Obs E} (ht : 0 ≤ t) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ u ∈ Set.Icc (0:ℝ) t, ‖F (f u) - G (g u)‖ ≤ ε) :
    ‖F (∫ u in (0:ℝ)..t, f u) - G (∫ u in (0:ℝ)..t, g u)‖ ≤ ε*t := by
  have he (u : ℝ) (hu : u ∈ Set.uIoc 0 t) : ‖F (f u) - G (g u)‖ ≤ ε := by
    rw [Set.uIoc_of_le ht] at hu
    exact h u ⟨hu.1.le,hu.2⟩
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const he
  rw [sub_zero,abs_of_nonneg ht,intervalIntegral.integral_sub
    (f := fun u => F (f u)) (g := fun u => G (g u))
    ((F.continuous.comp hf).intervalIntegrable ..) ((G.continuous.comp hg).intervalIntegrable ..)] at hi
  rwa [← F.intervalIntegral_comp_comm (hf.intervalIntegrable ..),
    ← G.intervalIntegral_comp_comm (hg.intervalIntegrable ..)]

omit [FiniteDimensional ℂ E] [CompleteSpace Z] in
theorem scaled_difference (ht : 0 < t) (h : ‖F A-G B‖ ≤ ε*t) :
    ‖F ((t⁻¹:ℝ) • A) - G ((t⁻¹:ℝ) • B)‖ ≤ ε := by
  rw [← Complex.coe_smul,← Complex.coe_smul,map_smul,map_smul,← smul_sub,norm_smul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)]
  exact (mul_le_mul_of_nonneg_left h (inv_pos.mpr ht).le).trans_eq (by field_simp)

theorem timeMean_difference (ht : 0 < t)
    (h : ∀ u ∈ Set.Icc (0:ℝ) t, ‖F (orbit H A u) - G (orbit K B u)‖ ≤ ε) :
    ‖F (timeMean H A t) - G (timeMean K B t)‖ ≤ ε :=
  scaled_difference ht (integral_difference ht.le (orbit_cont ..) (orbit_cont ..) h)

theorem stepDriver_difference (ht : 0 < t) (he : 0 ≤ ε)
    (h : ∀ u ∈ Set.Icc (0:ℝ) t, ‖F (orbit H A u) - G (orbit K B u)‖ ≤ ε) :
    ‖F (stepDriver H A t) - G (stepDriver K B t)‖ ≤ ε*t := by
  rw [stepDriver,stepDriver,map_smul F Complex.I,map_smul G Complex.I,← smul_sub,norm_smul,Complex.norm_I,one_mul]
  refine scaled_difference ht (integral_difference ht.le (primitive_cont ..) (primitive_cont ..) ?_)
  intro s hs
  exact (integral_difference hs.1 (orbit_cont ..) (orbit_cont ..)
    (fun u hu => h u ⟨hu.1,hu.2.trans hs.2⟩)).trans (mul_le_mul_of_nonneg_left hs.2 he)

end Resolution
end FCI.Flow
