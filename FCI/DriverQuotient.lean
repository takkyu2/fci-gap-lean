module

public import FCI.DriverCompare
public import FCI.QuotientAverage

/-!
# Bounding the response modulo a subspace of observables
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


open Radius

theorem driver_error_subspace (S : Submodule ℂ (Obs E)) (hd : 0 < δ) (n : ℕ) (he : 0 ≤ ε)
    (h : ∀ u ∈ Set.Icc (0:ℝ) (n*duration δ), error S (orbit H A u) ≤ ε) :
    error S (driver H δ A n) ≤ ε*(n*duration δ) := by
  let : IsClosed (S : Set (Obs E)) := S.isClosed_of_finiteDimensional
  let : NormedSpace ℝ (Obs E ⧸ S) := NormedSpace.restrictScalars ℝ ℂ _
  rw [error_quotient]
  apply driver_image (Z := Obs E ⧸ S) (F := S.mkQL) hd n he
  intro u hu
  rw [← error_quotient]
  exact h u hu

end Resolution
end FCI.Flow
