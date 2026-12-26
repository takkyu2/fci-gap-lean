module

public import FCI.SpectralFilter

/-!
# Lipschitz bounds for changes of the Hamiltonian
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Flow
open Cooling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {A B H K U : Obs E} {s t : ℝ}

omit [FiniteDimensional ℂ E] in
theorem generator_sub (H K : Obs E) : generator H - generator K = generator (H-K) := by
  ext X v
  simp only [generator,sub_apply,action,smul_sub,sub_mul,mul_sub]
  abel

theorem orbit_change (h : star H = H) (k : star K = K) (A : Obs E) (t : ℝ) :
    ‖orbit H A t - orbit K A t‖ ≤ 2*‖H-K‖*‖A‖*|t| := by
  have hd (s) := duhamel (generator K) t (orbit_deriv H A s)
  have he (s : ℝ) (_ : s ∈ Set.uIcc 0 t) :
      ‖evolve (generator K) (t-s)
        (generator H (orbit H A s) - generator K (orbit H A s))‖ ≤ 2*‖H-K‖*‖A‖ := by
    rw [← sub_apply,generator_sub]
    refine (orbit_norm k _ (t-s)).trans ((ContinuousLinearMap.le_opNorm ..).trans ?_)
    refine mul_le_mul ?_ (orbit_norm h A s) (norm_nonneg _) (by positivity)
    simpa only [generator,norm_smul,Complex.norm_I,one_mul] using
      action_norm (Complex.I • (H-K))
  have hu := (convex_uIcc (𝕜 := ℝ) 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hd s).hasDerivWithinAt) he Set.left_mem_uIcc Set.right_mem_uIcc
  simpa only [sub_self,sub_zero,evolve_zero,one_apply_eq_self,orbit_zero,Real.norm_eq_abs] using! hu

theorem primitive_change (h : star H = H) (k : star K = K) (A : Obs E) (t : ℝ) :
    ‖primitive H A t - primitive K A t‖ ≤ 2*‖H-K‖*‖A‖*|t| *|t| := by
  rw [primitive,primitive,← intervalIntegral.integral_sub
    ((orbit_cont ..).intervalIntegrable ..) ((orbit_cont ..).intervalIntegrable ..)]
  have he (s : ℝ) (hs : s ∈ Set.uIcc 0 t) : ‖orbit H A s - orbit K A s‖ ≤ 2*‖H-K‖*‖A‖*|t| := by
    refine (orbit_change h k A s).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rcases Set.mem_uIcc.mp hs with hs|hs
    · exact (abs_of_nonneg hs.1).le.trans (hs.2.trans (le_abs_self _))
    rw [abs_of_nonpos hs.2]
    exact (neg_le_neg hs.1).trans (neg_le_abs _)
  simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := t) (f := fun s => orbit H A s - orbit K A s)
    (fun s hs => he s (Set.uIoc_subset_uIcc hs))

open Filtering Real

variable {Δ : ℝ} (b : Window Δ)

theorem weight_time (t : ℝ) : |t| ≤ (2/b.κ)^2*exp (b.κ*√|t|) := by
  have hp := b.pos
  have he := Real.add_one_le_exp (b.κ*√|t|/2)
  have hs : b.κ*√|t|/2 ≤ exp (b.κ*√|t|/2) := by linarith
  calc
    _ = ((2/b.κ)*(b.κ*√|t|/2))^2 := by
      rw [show 2/b.κ*(b.κ*√|t|/2) = √|t| by field_simp,Real.sq_sqrt (abs_nonneg _)]
    _ ≤ ((2/b.κ)*exp (b.κ*√|t|/2))^2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hs (by positivity)) 2
    _ = _ := by rw [mul_pow,sq (exp _),← exp_add,add_halves]

end FCI.Flow
