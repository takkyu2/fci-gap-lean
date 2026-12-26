module

public import FCI.Conjugation
public import FCI.Dyson

/-!
# Unitary evolution driven by a time-dependent skew operator
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Flow
open Cooling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {A B H K U : Obs E} {s t : ℝ}

variable {G : ℝ → Obs E} {C : ℝ}

structure Driven (G : ℝ → Obs E) (C : ℝ) : Prop where
  cont : Continuous G
  skew (s : ℝ) : star (G s) = -G s
  bound (s : ℝ) : ‖G s‖ ≤ C

def left (G : ℝ → Obs E) (s : ℝ) : Obs (Obs E) := ContinuousLinearMap.mul ℂ (Obs E) (G s)
def ordered (G : ℝ → Obs E) := path (left G) 1

namespace Driven

variable (h : Driven G C)
include h

theorem nonneg : 0 ≤ C := (norm_nonneg _).trans (h.bound 0)

theorem left_bound (s : ℝ) : ‖left G s‖ ≤ C := by
  exact ((ContinuousLinearMap.mul ℂ (Obs E)).le_opNorm (G s)).trans
    ((mul_le_of_le_one_left (norm_nonneg _)
      (ContinuousLinearMap.opNorm_mul_le ℂ _)).trans (h.bound s))

theorem left_cont : Continuous (left G) :=
  (ContinuousLinearMap.mul ℂ (Obs E)).continuous.comp h.cont

theorem init : ordered G 0 = 1 := path_zero h.left_cont h.nonneg h.left_bound 1

theorem deriv (s : ℝ) : HasDerivAt (ordered G) (G s * ordered G s) s :=
  path_deriv h.left_cont h.nonneg h.left_bound 1 s

theorem continuous : Continuous (ordered G) :=
  continuous_iff_continuousAt.mpr fun s => (h.deriv s).continuousAt

theorem unit (s : ℝ) : ordered G s ∈ unitary (Obs E) := by
  have hd (t : ℝ) : HasDerivAt (fun u => star (ordered G u) * ordered G u) 0 t := by
    simpa only [Pi.mul_def,star_mul,h.skew,mul_neg,neg_mul,mul_assoc,neg_add_cancel] using!
      (h.deriv t).star.mul (h.deriv t)
  have he : star (ordered G s) * ordered G s = 1 := by
    simpa only [h.init,star_one,one_mul] using is_const_of_deriv_eq_zero
      (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) s 0
  refine ⟨he, ?_⟩
  have hv : (star (ordered G s)).toLinearMap * (ordered G s).toLinearMap =
      (1 : Module.End ℂ E) := congrArg ContinuousLinearMap.toLinearMap he
  exact ContinuousLinearMap.coe_injective (mul_eq_one_comm.mp hv)

end Driven

end FCI.Flow
