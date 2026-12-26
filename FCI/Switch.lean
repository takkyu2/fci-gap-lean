module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The switched transport coefficient in a general complex Hilbert space
-/

@[expose] public section
noncomputable section

namespace FCI.Switch
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
/-- Exponential switching from negative time to time zero. -/
def laplace (H A : E →L[ℂ] E) (η : ℝ) : E →L[ℂ] E :=
  ∫ t in Set.Ioi (0:ℝ), Real.exp (-η*t) •
    (NormedSpace.exp ((-t) • (Complex.I • H)) * A * star (NormedSpace.exp ((-t) • (Complex.I • H))))
/-- The antisymmetric finite-rate operator, including intratriplet coherence. -/
def response (H A B Q : E →L[ℂ] E) (η : ℝ) : E →L[ℂ] E :=
  let X := laplace H A η
  let Y := laplace H B η
  (((2:ℕ):ℂ)*(Real.pi:ℂ)/Complex.I/(((2:ℕ):ℂ)*(η:ℂ))) • (Q*(A*Y-Y*A-(B*X-X*B))*Q)
end FCI.Switch
