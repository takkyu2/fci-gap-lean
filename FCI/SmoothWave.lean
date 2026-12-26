module

public import FCI.Spectrum
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smoothness of the moving wave functions on the universal cover

The one-body rows in this step are used only at zero twist.
-/

@[expose] public section
noncomputable section
open Finset Real
open scoped ContDiff ComplexConjugate
namespace FCI.Box
open _root_.FCI.Frame Fock Jets

variable {L H n : ℕ}
  {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]

theorem smooth_observe {v : T → Space L H} (hv : ContDiff ℝ ∞ v) (s) :
    ContDiff ℝ ∞ (fun t => v t s) := (contDiff_piLp 2).mp hv s

theorem smooth_one {v : T → Space L H} (hv : ContDiff ℝ ∞ v) (θ : Twist)
    {w : T → ℂ} (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (fun t => oneRow θ (v t) (w t)) := by
  simp only [oneRow,modes,jets,iteratedDeriv_zero,mode_apply]
  apply ContDiff.sum
  intro i _
  have hx : ContDiff ℝ ∞ (fun t => row θ i (w t)) :=
    ((row_diff θ i).contDiff.restrict_scalars ℝ).comp hw
  have hy : ContDiff ℝ ∞ (fun t => ann i (v t)) :=
    ((LinearMap.toContinuousLinearMap (ann i)).restrictScalars ℝ).contDiff.comp hv
  exact hx.smul hy

theorem smooth_wave {v : T → Space L H} (hv : ContDiff ℝ ∞ v) (θ : Twist)
    {z : T → Points n} (hz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ (fun t => wave L H θ n (v t) (z t)) := by
  induction n generalizing v with
  | zero => exact smooth_observe hv _
  | succ n ih =>
    have hh : ContDiff ℝ ∞ (fun t => Fin.tail (z t)) :=
      contDiff_pi.mpr fun i => contDiff_pi.mp hz i.succ
    exact ih (smooth_one hv θ (contDiff_pi.mp hz 0)) hh

theorem smooth_shift (L H : ℕ) : ContDiff ℝ ∞ (twistShift L H) := by
  unfold twistShift
  apply ContDiff.div_const
  exact ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).sub
    ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)

theorem smooth_amp {u w : T → ℂ} (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (fun t => shiftAmp (u t) (w t)) := by
  have ha : ContDiff ℝ ∞ (fun t => conj (u t)) := Complex.conjCLE.contDiff.comp hu
  have hb := hu.norm_sq ℂ
  unfold shiftAmp
  apply ContDiff.cexp
  apply ContDiff.sub (ha.neg.mul hw)
  exact (Complex.ofRealCLM.contDiff.comp hb).div_const _

theorem smooth_move (ψ : Space L H) (n : ℕ) :
    ContDiff ℝ ∞ (fun t : Twist × Points n =>
      move n (twistShift L H t.1) (wave L H 0 n ψ) t.2) := by
  have hu := (smooth_shift L H).comp (contDiff_fst (F := Points n))
  have hz (i : Fin n) : ContDiff ℝ ∞ (fun t : Twist × Points n => t.2 i) :=
    contDiff_pi.mp contDiff_snd i
  simp only [move_apply]
  apply ContDiff.mul
  · exact contDiff_prod fun i _ => smooth_amp hu (hz i)
  · apply smooth_wave contDiff_const
    exact contDiff_pi.mpr fun i => (hz i).add hu

end FCI.Box
