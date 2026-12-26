module

public import FCI.MetricExpansion
public import FCI.SiteBudget

/-!
# Passing linear-scale interaction bounds through products and integration
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

open Radius (Series Scale Distributed)
open Cooling Screen

variable [NeZero L] [NeZero H] {x : Cell L H} {A : EndC L H} {d : ℤ} {r M : ℝ}

def RadialTerms.adj (h : RadialTerms x r d M A) : RadialTerms x r (-d) M (star A) where
  I := h.I
  finite := h.finite
  op i := star (h.op i)
  ρ := h.ρ
  nn := h.nn
  supported i := (h.supported i).adj
  total := by
    have he := congrArg (fun f : EndC L H => ContinuousLinearMap.adjoint f) h.total
    simp only [map_sum] at he
    exact he
  cost := by simp only [Flow.norm_adj]; exact h.cost

theorem RadialTerms.series (hr : 0 < r) (h : RadialTerms x r 0 M A) :
    Series (fast L H (show 0 < r/4 by positivity)) x M A := by
  have hs := Radius.Series.sum (s := univ) fun i _ =>
    Radius.Series.atom (d := fast L H (show 0 < r/4 by positivity))
      (x := x) (h.nn i) (h.supported i)
  rw [h.total,show 4*(r/4)=r by ring] at hs
  exact hs.mono h.cost

theorem integral_series {F : ℂ → EndC L H} {hr : 0 < r}
    (hc : Continuous F) (hf : ∀ z ∈ tile 1 1 0, Series (fast L H hr) x M (F z)) :
    Series (fast L H hr) x (π*M) (∫ z in tile 1 1 0, F z) := by
  have hm : volume.real (tile 1 1 0) = π := by rw [_root_.FCI.Frame.area]; simp
  have hn : volume (tile 1 1 0) ≠ 0 := by
    intro h
    simp [Measure.real,h,pi_ne_zero.symm] at hm
  obtain ⟨I,hI,z,w,hz,hw,hs,he⟩ :=
    positive_rule (f := F) (compact_tile ..) hn hc
  have hi (i) : Series (fast L H hr) x (w i*M) (w i • F (z i)) := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw i),Complex.coe_smul]
      using! (hf _ (hz i)).smul (w i:ℂ)
  have hu := Radius.Series.sum (s := univ) fun i _ => hi i
  rwa [he,← sum_mul,hs,hm] at hu

end FCI.Box
