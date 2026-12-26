module

public import FCI.MetricFrame

/-!
# The exact two conserved numbers for the auxiliary path
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

namespace MetricPath

open Matrix
variable [NeZero L] [NeZero H] (t : Deformation) (θ : Twist) (v : Space L H)

theorem global_comm (z : ℂ) :
    bx L H t z (high L H t v) = high L H t (bx L H t z v) := by
  have h₁ : (fun p : Index L H => deriv (mRow t p) z) ᵥ* (1-lower L H t) = 0 := by
    funext p
    let Q := 1-lower L H t
    have hh : HasDerivAt (fun w => ∑ i, mRow t i w * Q i p)
        (∑ i, deriv (mRow t i) z * Q i p) z :=
      HasDerivAt.fun_sum fun i _ => (mRow_diff t i z).hasDerivAt.mul_const _
    have he : (fun w => ∑ i, mRow t i w * Q i p) = 0 :=
      funext fun w => congrFun (m_upper t w) p
    rw [he] at hh
    exact (hh.deriv.symm.trans (by rw [deriv_zero]; rfl))
  have hz : mode (0 : Index L H → ℂ) = 0 := by simp [mode]
  simp only [bx,LinearMap.comp_apply,mModes,jets,iteratedDeriv_zero,iteratedDeriv_one,high,mode_lift,
    m_upper,h₁,hz,LinearMap.zero_apply,add_zero]

theorem m_comm :
    Commute (boundedOp (high L H t)) (boundedOp (mOperator L H t)) := by
  apply ContinuousLinearMap.ext
  intro w
  apply ext_inner_left ℂ
  intro v
  change ⟪v,high L H t (mOperator L H t w)⟫_ℂ = ⟪v,mOperator L H t (high L H t w)⟫_ℂ
  rw [← high_symm t v,pair_inner,pair_inner]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => by
    simp only [pairing,global_comm]
    exact congrArg ((intensity none z:ℂ)* ·) (high_symm t _ _))

theorem h_high {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Commute (boundedOp (high L H θ)) (hamiltonian L H θ s) := by
  rw [hamiltonian,assembled_eq θ L H hs]
  exact m_comm (path θ hs)

theorem h_charge {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Commute (boundedOp (charge (Index L H))) (hamiltonian L H θ s) := by
  obtain ⟨_,_,_,_,h⟩ := costs
  apply ContinuousLinearMap.ext
  exact (h L H θ s hs).1.full.conserves

end MetricPath
end FCI.Box
