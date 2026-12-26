module

public import FCI.OrbitRadius

/-!
# Integration preserves norm estimates modulo a fixed local subspace
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Radius
open Cooling Flow Filtering Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {A B H K U : Obs E} {s t : ℝ}

variable {Δ : ℝ} (b : Window Δ) {S : Submodule ℂ (Obs E)} {C : ℝ}

omit [FiniteDimensional ℂ E] in
theorem error_norm (S : Submodule ℂ (Obs E)) (X : Obs E) :
    error S X ≤ ‖X‖ := by simpa only [sub_zero] using error_le X S.zero_mem

omit [FiniteDimensional ℂ E] in
theorem error_imag (S : Submodule ℂ (Obs E)) (X : Obs E) :
    error S (Complex.I • X) = error S X := by
  rw [error_quotient,error_quotient,map_smul,norm_smul,Complex.norm_I,one_mul]

theorem integrated_error {X : ℝ → Obs E} (hi : Integrable fun t => b.w t • X t)
    (h : ∀ t, error S (X t) ≤ C*(1+|t|)*exp (b.κ*√|t|)) :
    error S (Flow.average b X) ≤ C*b.mass := by
  let : IsClosed (S : Set (Obs E)) := S.isClosed_of_finiteDimensional
  let : NormedSpace ℝ (Obs E ⧸ S) := NormedSpace.restrictScalars ℝ ℂ _
  rw [error_quotient,Flow.average,← ContinuousLinearMap.integral_comp_comm (𝕜 := ℂ) (Fₗ := Obs E ⧸ S) S.mkQL hi,Window.mass,← integral_const_mul]
  apply norm_integral_le_of_norm_le (b.weight.const_mul C)
  refine Eventually.of_forall fun t => ?_
  rw [← Complex.coe_smul,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,← error_quotient]
  exact (mul_le_mul_of_nonneg_left (h t) (abs_nonneg _)).trans_eq (by ring)

theorem primitive_error
    (h : ∀ s, |s| ≤ |t| → error S (orbit K A s) ≤ C) :
    error S (primitive K A t) ≤ C*|t| := by
  let : IsClosed (S : Set (Obs E)) := S.isClosed_of_finiteDimensional
  let : NormedSpace ℝ (Obs E ⧸ S) := NormedSpace.restrictScalars ℝ ℂ _
  rw [error_quotient,primitive,← ContinuousLinearMap.intervalIntegral_comp_comm (𝕜 := ℂ) (F := Obs E ⧸ S) S.mkQL
    ((orbit_cont K A).intervalIntegrable (μ := volume) 0 t)]
  have he (s) (hs : s ∈ Set.uIoc 0 t) : ‖S.mkQL (orbit K A s)‖ ≤ C := by
    rw [← error_quotient]
    apply h
    rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hs) with hs|hs
    · exact (abs_of_nonneg hs.1).le.trans (hs.2.trans (le_abs_self _))
    rw [abs_of_nonpos hs.2]
    exact (neg_le_neg hs.1).trans (neg_le_abs _)
  simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const he

theorem filter_pair (hk : star K = K) (hc : 0 ≤ C)
    (h : ∀ t, error S (orbit K A t) ≤ C * exp (b.κ*√|t|)) :
    error S (filtered b K A) ≤ C*b.mass ∧ error S (transport b K A) ≤ C*b.mass := by
  refine ⟨integrated_error b (orbit_int b hk A) (fun t => (h t).trans ?_),?_⟩
  · exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc
      (le_add_of_nonneg_right (abs_nonneg _))) (exp_pos _).le
  rw [transport,error_imag]
  apply integrated_error b (primitive_int b hk A)
  intro t
  have he (s) (hs : |s| ≤ |t|) := (h s).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hs) b.pos.le)) hc)
  refine (primitive_error he).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left zero_le_one) hc) (exp_pos _).le

end FCI.Radius
