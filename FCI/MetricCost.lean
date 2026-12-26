module

public import FCI.FourMoment

/-!
# The uniform interaction norm of the path and its derivative
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

namespace MetricPath

open Radius (Series Distributed)
variable (L H : ℕ) (θ : Twist)

def hamiltonian (s : ℝ) := assembled L H θ (b₄ s)
def velocity (s : ℝ) := assembled L H θ (d₄ s)

theorem derivative (s : ℝ) :
    HasDerivAt (hamiltonian L H θ) (velocity L H θ s) s :=
  HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun i _ =>
    (b₄_deriv s i).smul_const (block θ x i)

theorem h_cont : Continuous (hamiltonian L H θ) :=
  continuous_iff_continuousAt.mpr fun s => (derivative L H θ s).continuousAt

theorem v_cont : Continuous (velocity L H θ) := by
  unfold velocity assembled expand
  exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun i _ =>
    (d₄_cont i).smul continuous_const

theorem costs :
    ∃ (r : ℝ) (hr : 0 < r), ∃ M ≥ (0:ℝ), ∀ (L H : ℕ) [NeZero L] [NeZero H] (θ : Twist)
      (s : ℝ), s ∈ Set.Icc (0:ℝ) 1 →
      Distributed (fast L H hr) M (hamiltonian L H θ s) ∧
        Distributed (fast L H hr) M (velocity L H θ s) := by
  obtain ⟨P,hP⟩ := blockSeries
  let C := π*(2/π*(P.M^4))
  let w (a : FourLeg → ℂ) := ∑ i, ‖a i‖*C
  have he {a : ℝ → FourLeg → ℂ} (h : ∀ i, Continuous (fun u => a u i)) :
      ∃ M, ∀ s ∈ Set.Icc (0:ℝ) 1, w (a s) ≤ M := by
    have hc : Continuous (fun s => w (a s)) :=
      continuous_finsetSum _ fun i _ => (h i).norm.mul continuous_const
    obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image hc.continuousOn
    exact ⟨M,fun s hs => hM ⟨s,hs,rfl⟩⟩
  obtain ⟨K,hK⟩ := he (a := b₄) fun i =>
    continuous_iff_continuousAt.mpr fun s => (b₄_deriv s i).continuousAt
  obtain ⟨D,hD⟩ := he d₄_cont
  let M := max 0 (max K D)
  refine ⟨rad P,rad_pos P,M,le_max_left ..,?_⟩
  intro L H _ _ θ s hs
  have h (a) (hw : w a ≤ M) :
      Distributed (fast L H (rad_pos P)) M (assembled L H θ a) := by
    refine ⟨fun x => expand θ x a,fun x => ?_,rfl⟩
    exact (Radius.Series.sum (s := univ) fun i _ => (hP L H θ x i).smul (a i)).mono hw
  exact ⟨h _ ((hK s hs).trans (le_max_of_le_right (le_max_left ..))),
    h _ ((hD s hs).trans (le_max_of_le_right (le_max_right ..)))⟩

end MetricPath
end FCI.Box
