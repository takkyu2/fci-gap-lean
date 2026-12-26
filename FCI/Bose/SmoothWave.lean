module

public import FCI.Bose.Doublet
public import FCI.SmoothWave

/-!
# Real smoothness of the transported doublet
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped ContDiff InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock
open _root_.FCI.Frame Box

variable {L H n : ℕ}
  {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]

theorem smooth_one {v : T → Space L H} (hv : ContDiff ℝ ∞ v) (θ : Twist)
    {w : T → ℂ} (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (fun t => probe L H θ (w t) (v t)) := by
  simp only [probe,row_apply]
  apply ContDiff.sum
  intro i _
  have hx : ContDiff ℝ ∞ (fun t => assay θ i (w t)) :=
    ((assay_diff θ i).contDiff.restrict_scalars ℝ).comp hw
  have hy : ContDiff ℝ ∞ (fun t => Bose.lower i (v t)) :=
    ((LinearMap.toContinuousLinearMap (Bose.lower i)).restrictScalars ℝ).contDiff.comp hv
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

theorem smooth_shift (L H : ℕ) : ContDiff ℝ ∞ (pushTwist L H) :=
  contDiff_const.mul (Box.smooth_shift _ _)

theorem smooth_amp {u w : T → ℂ} (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (fun t => displacer (u t) (w t)) := by
  have ha : ContDiff ℝ ∞ (fun t => conj (u t)) := Complex.conjCLE.contDiff.comp hu
  have hb := hu.norm_sq ℂ
  unfold displacer
  apply ContDiff.cexp
  apply ContDiff.div_const
  apply ContDiff.sub (ha.neg.mul hw)
  exact (Complex.ofRealCLM.contDiff.comp hb).div_const _

theorem smooth_transport (ψ : Space L H) (n : ℕ) :
    ContDiff ℝ ∞ (fun t : Twist × Points n =>
      transport n (pushTwist L H t.1) (wave L H 0 n ψ) t.2) := by
  have hu := (smooth_shift L H).comp (contDiff_fst (F := Points n))
  have hz (i : Fin n) : ContDiff ℝ ∞ (fun t : Twist × Points n => t.2 i) :=
    contDiff_pi.mp contDiff_snd i
  simp only [transport_apply]
  apply ContDiff.mul
  · exact contDiff_prod fun i _ => smooth_amp hu (hz i)
  · apply smooth_wave contDiff_const
    exact contDiff_pi.mpr fun i => (hz i).add hu


end FCI.Bose
