module

public import FCI.SubspaceBand
public import FCI.Canonical

/-!
# Operator norm on a spectral subspace from its compressed eigenvalues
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


theorem norm_le_eigenvalues {T : Module.End ℂ E} (h : T.IsSymmetric)
    (hb : 0 ≤ b) (he : ∀ v : E, ‖v‖ = 1 → ∀ x : ℝ, T v = (x:ℂ) • v → |x-a| ≤ b)
    (u : E) : ‖T u - (a:ℂ) • u‖ ≤ b*‖u‖ := by
  let f := h.eigenvectorBasis rfl
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,← f.repr.norm_map u,← f.repr.norm_map (T u - _),PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hi := he _ (f.norm_eq_one i) _ (h.apply_eigenvectorBasis rfl i)
  have hu : f.repr (T u) i = (h.eigenvalues rfl i:ℂ) * f.repr u i :=
    h.eigenvectorBasis_apply_self_apply rfl u i
  rw [map_sub,map_smul,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,hu,← sub_mul,
    ← Complex.ofReal_sub,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hi _) (sq_nonneg _)

def block (V : Submodule ℂ E) (A : Obs E) (a : ℝ) : Obs E :=
  V.starProjection * A * V.starProjection - (a:ℂ) • V.starProjection

theorem block_bound (h : star A = A) (hb : 0 ≤ b)
    (he : ∀ v ∈ V, ‖v‖ = 1 → ∀ x : ℝ, V.starProjection (A v) = (x:ℂ) • v → |x-a| ≤ b) :
    ‖block V A a‖ ≤ b := by
  have hl := compress_symm V (to_symm h)
  have hh (v : V) (hv : ‖v‖ = 1) (x : ℝ)
      (hx : compress V A.toLinearMap v = (x:ℂ) • v) : |x-a| ≤ b :=
    he v v.property hv x (congrArg Subtype.val hx)
  refine ContinuousLinearMap.opNorm_le_bound _ hb (fun v => ?_)
  have hw := norm_le_eigenvalues hl hb hh (V.orthogonalProjectionOnto v)
  exact hw.trans (mul_le_mul_of_nonneg_left (V.norm_starProjection_apply_le v) hb)

end Resolution
end FCI.Flow
