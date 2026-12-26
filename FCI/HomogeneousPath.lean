module

public import FCI.CarriedBand
public import FCI.FlowCharge

/-!
# Relative speed of a scalar quantity and invariance of its zeros
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Flow
open Cooling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {A B H K U : Obs E} {s t : ℝ}

open Filtering
variable {Δ C : ℝ} {Y J G : ℝ → Obs E} {Q : Obs E}

open Real

theorem zero_iff_endpoints {f g : ℝ → ℝ} (hc : Continuous f)
    (hf : ∀ s ∈ Set.Icc (0:ℝ) 1, 0 ≤ f s)
    (hd : ∀ s ∈ Set.Ioo (0:ℝ) 1, HasDerivAt f (g s) s)
    (he : ∀ s ∈ Set.Ioo (0:ℝ) 1, |g s| ≤ C*f s) : f 0 = 0 ↔ f 1 = 0 := by
  have hu : (0:ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hv : (1:ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have hh (a : ℝ) (s : ℝ) (hs : s ∈ interior (Set.Icc (0:ℝ) 1)) :
      HasDerivAt (fun u => exp (a*u)*f u) (exp (a*s)*(g s+a*f s)) s := by
    rw [interior_Icc] at hs
    convert ((hasDerivAt_id' s).const_mul a).exp.mul (hd s hs) using 1
    ring
  constructor
  · intro h
    have h' : AntitoneOn (fun u => exp (-C*u)*f u) (Set.Icc (0:ℝ) 1) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..)
        ((Continuous.mul (by fun_prop) hc).continuousOn)
        (fun s hs => (hh (-C) s hs).hasDerivWithinAt)
      intro s hs
      rw [interior_Icc] at hs
      exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith [(abs_le.mp (he s hs)).2])
    have h₁ := h' hu hv zero_le_one
    simp only [h,mul_zero] at h₁
    exact le_antisymm (nonpos_of_mul_nonpos_right h₁ (exp_pos _)) (hf 1 hv)
  · intro h
    have h' : MonotoneOn (fun u => exp (C*u)*f u) (Set.Icc (0:ℝ) 1) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
        ((Continuous.mul (by fun_prop) hc).continuousOn)
        (fun s hs => (hh C s hs).hasDerivWithinAt)
      intro s hs
      rw [interior_Icc] at hs
      exact mul_nonneg (exp_pos _).le (by linarith [(abs_le.mp (he s hs)).1])
    have h₁ := h' hu hv zero_le_one
    simp only [h,mul_zero] at h₁
    exact le_antisymm (nonpos_of_mul_nonpos_right h₁ (exp_pos _)) (hf 0 hu)

omit [FiniteDimensional ℂ E] in
theorem path_congr (hs : s ∈ Set.Icc (0:ℝ) 1) (h : HasDerivAt Y A s)
    (g : HasDerivAt J B s) (he : ∀ t ∈ Set.Icc (0:ℝ) 1, Y t = J t) : A = B := by
  have hu := uniqueDiffOn_Icc (show (0:ℝ) < 1 by norm_num) s hs
  exact (h.hasDerivWithinAt.derivWithin hu).symm.trans
    ((g.hasDerivWithinAt.congr he (he s hs)).derivWithin hu)

end FCI.Flow
