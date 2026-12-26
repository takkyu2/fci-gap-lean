module

public import FCI.FluxUniform
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Real twist differentiation in the physical Fock norm
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
namespace FCI.Box
open Cooling Fock Screen Flow Flow.Resolution
namespace Flux

variable {L H : ℕ} [NeZero L] [NeZero H] {r R ρ δ η m b M ε : ℝ}
    {A B C D K J U : EndC L H} {x y : Cell L H} {V : Submodule ℂ (Space L H)}
    {n : ℕ} {t : Twist}
variable {X Y P G : EndC L H} {d : Twist} {c s : ℝ}
variable {F Q : Field L H} {W : Cell L H → Field L H}
variable {Y₁ Y₂ : Terms L H}

open Berry Matrix
variable {S : Family L H} {Z : Operators L H}

omit [NeZero L] [NeZero H]

abbrev Square (L H : ℕ) := Matrix (Config L H) (Config L H) ℂ

def act : Square L H →ₗ[ℂ] EndC L H :=
  LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toEuclideanLin.toLinearMap

def field (S : Family L H) : Field L H := fun t => act (S t)

theorem act_apply (A : Square L H) : act A = boundedOp A.toEuclideanLin := rfl

theorem act_mul (A B : Square L H) : act (A*B) = act A * act B := by
  have he : (A*B).toEuclideanLin = A.toEuclideanLin.comp B.toEuclideanLin :=
    Matrix.toLpLin_mul 2 2 2 _ _
  rw [act_apply,he]
  rfl

theorem act_matrix (A : Module.End ℂ (Space L H)) : act (matrixOf A) = boundedOp A := by
  rw [act_apply,matrixOf,LinearEquiv.apply_symm_apply]

theorem act_trace (A : Square L H) : tr3 (act A) = (3:ℂ)⁻¹ * A.trace := by
  rw [tr3_apply,act_apply]
  change (3:ℂ)⁻¹ * LinearMap.trace ℂ (Space L H) (toLpLin 2 2 A) = _
  rw [LinearMap.trace_eq_matrix_trace ℂ (PiLp.basisFun 2 ℂ (Config L H)),
    toLpLin_eq_toLin,LinearMap.toMatrix_toLin]

theorem field_along (hs : Smooth S) (d t : Twist) :
    Along (field S) d t (act (Berry.D d S t)) := by
  let J : (Config L H → Config L H → ℂ) →ₗ[ℂ] EndC L H := {
    toFun := fun A => act (Matrix.of A)
    map_add' := fun A B => map_add act (Matrix.of A) (Matrix.of B)
    map_smul' := fun z A => map_smul act z (Matrix.of A) }
  have hh : HasDerivAt (fun s : ℝ => t + s • d) d 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add t
  have hi : HasDerivAt (fun s : ℝ => fun i j => S (t+s • d) i j)
      (fun i j => Berry.D d S t i j) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    have he := ((hs i j).differentiable (by simp) (t+(0:ℝ) • d)).hasFDerivAt.comp_hasDerivAt 0 hh
    simpa only [zero_smul,add_zero,Berry.D,Matrix.of_apply,Function.comp_def] using! he
  exact (J.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _ hi

theorem op_along (hs : Smooth (fun t => matrixOf (Z t))) (d t : Twist) :
    Along (fun t => boundedOp (Z t)) d t (act (Berry.D d (fun t => matrixOf (Z t)) t)) := by
  rw [show (fun t => boundedOp (Z t)) = field (fun t => matrixOf (Z t)) from
    funext fun t => (act_matrix (Z t)).symm]
  exact field_along hs d t

end Flux
end FCI.Box
