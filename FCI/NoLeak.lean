module

public import FCI.Ramp
public import FCI.Separated
public import Mathlib.Analysis.ODE.Gronwall

/-!
# No leakage on an interval of separated compressions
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
variable {Δ : ℝ} {V : Submodule ℂ E} {W : Obs E}

theorem zero_gronwall {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : ℝ → X}
    {C : ℝ} (ht : 0 ≤ t) (h : ∀ s, HasDerivAt f (g s) s) (hz : f 0 = 0)
    (hb : ∀ s ∈ Set.Ico 0 t, ‖g s‖ ≤ C*‖f s‖) : f t = 0 := by
  have he := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun s _ => (h s).continuousAt.continuousWithinAt)
    (fun s _ => (h s).hasDerivWithinAt) (show ‖f 0‖ ≤ 0 by rw [hz,norm_zero])
    (K := C) (ε := 0) (fun s hs => by rw [add_zero]; exact hb s hs)
    t (Set.right_mem_Icc.mpr ht)
  rwa [gronwallBound_ε0,zero_mul,norm_le_zero_iff] at he

variable (b : Window Δ) (hd : 0 < Δ) (h : star H = H) (w : star W = W)
  (hi : Stable V H)

def Segment (V : Submodule ℂ E) (H W : Obs E) (t : ℝ) :=
  ∀ s ∈ Set.Icc 0 t, Separated V Δ (rotate b H W s)

include hd h w hi

theorem rotate_stable (ht : 0 ≤ t)
    (hg : ∀ s ∈ Set.Ico 0 t, Separated V Δ (rotate b H W s)) :
    Stable V (rotate b H W t) := by
  apply stable_of_off
  apply zero_gronwall (f := fun u => off V (rotate b H W u))
    (g := fun u => off V (piece b H W u W)) (C := 6*‖W‖*b.mass) ht
  · exact fun s => ((off V).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _
      (rotate_deriv b h w hd s)
  · rw [rotate_init b h w]
    exact hi.off_zero h
  intro s hs
  rw [piece_eq b h w]
  refine ((hg s hs).drift b (rotate_self b h w s)
    (show star (pull (track b H W s) W) = pull (track b H W s) W by rw [pull_star,w])).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pull_norm (track_unit b h w s) W) (by norm_num))
    b.mass_nn) (norm_nonneg _)

theorem piece_stable (ht : 0 ≤ t) (hg : Segment b V H W t) (A : Obs E) :
    Stable V (piece b H W t A) := by
  rw [piece_eq b h w]
  exact (hg t (Set.right_mem_Icc.mpr ht)).filtered_stable b (rotate_self b h w t)
    (rotate_stable b hd h w hi ht (fun s hs => hg s (Set.Ico_subset_Icc_self hs))) _

end FCI.Flow
