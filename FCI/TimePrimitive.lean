module

public import FCI.Heisenberg

/-!
# The integrated orbit solves the commutator equation before filtering
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Flow
open Cooling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {A B H K U : Obs E} {s t : ℝ}

def primitive (H A : Obs E) (t : ℝ) := ∫ s in (0:ℝ)..t, orbit H A s

theorem primitive_cont (H A : Obs E) : Continuous (primitive H A) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have he := orbit_cont H A
  exact (intervalIntegral.integral_hasDerivAt_right (he.intervalIntegrable 0 t)
    (he.stronglyMeasurableAtFilter _ _) he.continuousAt).continuousAt

theorem primitive_norm (h : star H = H) (A : Obs E) (t : ℝ) :
    ‖primitive H A t‖ ≤ ‖A‖*|t| := by
  simpa only [sub_zero,primitive] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (fun s _ => orbit_norm h A s))

omit [FiniteDimensional ℂ E] in
theorem generator_eq (H A : Obs E) :
    generator H A = adjointAction H (Complex.I • A) := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [generator,action,sub_apply,mul_apply_eq_comp,smul_apply,map_smul,smul_sub]

theorem primitive_comm (H A : Obs E) (t : ℝ) :
    adjointAction H (Complex.I • primitive H A t) = orbit H A t - A := by
  have he := orbit_cont H A
  have hd : (∫ s in (0:ℝ)..t, generator H (orbit H A s)) = orbit H A t - orbit H A 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => orbit_deriv H A s)
      (((generator H).continuous.comp he).intervalIntegrable 0 t)
  rw [orbit_zero,(generator H).intervalIntegral_comp_comm (he.intervalIntegrable 0 t),
    generator_eq] at hd
  exact hd

def realStar : Obs E →L[ℝ] Obs E where
  toFun A := star A
  map_add' := star_add
  map_smul' := fun t A => by rw [star_smul,star_trivial]; rfl
  cont := continuous_star

theorem realStar_apply (A : Obs E) : realStar A = star A := rfl

theorem primitive_star (h : star H = H) (ha : star A = A) (t : ℝ) :
    star (primitive H A t) = primitive H A t := by
  have he := (realStar (E := E)).intervalIntegral_comp_comm
    ((orbit_cont H A).intervalIntegrable (μ := volume) 0 t)
  refine he.symm.trans ?_
  simp only [realStar_apply,orbit_star h ha,primitive]

end FCI.Flow
