module

public import FCI.DriverCompare
public import FCI.VariationEstimate

/-!
# Off-site changes of a Hamiltonian and the first variation generator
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

variable {P X Y D : Obs E}

theorem orbit_distance (hk : star K = K) (ht : 0 ≤ t)
    (h : ∀ s ∈ Set.Icc (0:ℝ) t, ‖bracket (H-K) (orbit H A s)‖ ≤ ε) :
    ‖orbit H A t - orbit K A t‖ ≤ ε*t := by
  let f := fun s => evolve (generator K) (t-s) (orbit H A s)
  let g := fun s => evolve (generator K) (t-s)
    (generator H (orbit H A s) - generator K (orbit H A s))
  have hd (s) : HasDerivAt f (g s) s := duhamel (generator K) t (orbit_deriv H A s)
  have hb (s) (hs : s ∈ Set.Icc (0:ℝ) t) : ‖g s‖ ≤ ε := by
    have he (B : Obs E) : generator H B - generator K B = Complex.I • bracket (H-K) B := by
      simp only [generator_eq,map_smul,action,bracket,mul_sub,sub_mul,smul_sub]
      abel
    unfold g
    rw [he]
    refine (orbit_norm hk ..).trans ?_
    rw [norm_smul,Complex.norm_I,one_mul]
    exact h s hs
  have he := (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hd s).hasDerivWithinAt) hb (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht)
  simpa only [f,sub_self,sub_zero,evolve_zero,one_apply_eq_self,orbit_zero,Real.norm_eq_abs,
    abs_of_nonneg ht] using! he

theorem driver_duhamel (hk : star K = K) (hd : 0 < δ) (n : ℕ) (he : 0 ≤ ε)
    (h : ∀ s ∈ Set.Icc (0:ℝ) (n*duration δ), ‖bracket (H-K) (orbit H A s)‖ ≤ ε) :
    ‖driver H δ A n - driver K δ A n‖ ≤ ε*(n*duration δ)^2 := by
  have ht := duration_pos hd
  rw [sq,← mul_assoc]
  refine driver_distance hd n (by positivity) ?_
  intro s hs
  exact (orbit_distance hk hs.1
    (fun u hu => h u ⟨hu.1,hu.2.trans hs.2⟩)).trans (mul_le_mul_of_nonneg_left hs.2 he)

end Resolution
end FCI.Flow
