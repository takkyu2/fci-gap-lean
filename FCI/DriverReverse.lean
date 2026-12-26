module

public import FCI.DriverDuhamel

/-!
# Moving the orbit to the spatially localized leg of a commutator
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

theorem pull_bracket (hu : U ∈ unitary (Obs E)) (A B : Obs E) :
    pull U (bracket A B) = bracket (pull U A) (pull U B) := by
  rw [bracket,bracket,map_sub,pull_mul hu,pull_mul hu]

theorem orbit_bracket (h : star H = H) (A B : Obs E) (t : ℝ) :
    orbit H (bracket A B) t = bracket (orbit H A t) (orbit H B t) := by
  rw [orbit_eq h,orbit_eq h,orbit_eq h]
  simpa only [pull_apply,star_star] using!
    pull_bracket (unit_star (evolve_unit (imaginary h) t)) A B

theorem reverse_bound (h : star H = H) (A B : Obs E) (t : ℝ) :
    ‖bracket B (orbit H A t)‖ ≤ ‖bracket A (orbit H B (-t))‖ := by
  have he := orbit_norm h (bracket A (orbit H B (-t))) t
  rw [orbit_bracket h,← orbit_add,add_neg_cancel,orbit_zero,bracket_flip,norm_neg] at he
  exact he

theorem driver_reverse (hh : star H = H) (hd : 0 < δ) (n : ℕ) (he : 0 ≤ ε)
    (h : ∀ s : ℝ, |s| ≤ n*duration δ → ‖bracket A (orbit H B s)‖ ≤ ε) :
    ‖bracket B (driver H δ A n)‖ ≤ ε*(n*duration δ) := by
  refine driver_image (F := adjointAction B) hd n he ?_
  intro s hs
  exact (reverse_bound hh A B s).trans (h _ (by rw [abs_neg,abs_of_nonneg hs.1]; exact hs.2))

end Resolution
end FCI.Flow
