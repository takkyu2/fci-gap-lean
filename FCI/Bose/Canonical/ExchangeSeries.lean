module

public import FCI.Bose.Canonical.Triple
public import FCI.Bose.Canonical.Anti

/-!
# The full signed series for the bosonic single contraction
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical
open Box MeasureTheory Hol Radial Metric
open Set (Ioi)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable [CompleteSpace E] {F : ℂ → E} {C : ℝ}

theorem plane_series (h : Growth F C) (hf : Differentiable ℂ F)
    (hc : Continuous (antipode F)) (hi : Integrable (antipode F)) :
    HasSum (fun n => ∫ r in Ioi (0:ℝ), (term F n r:ℂ)) (∫ z, antipode F z) := by
  have hu := hasSum_integral_of_summable_integral_norm
    (F := fun n r => (term F n r:ℂ)) (μ := volume.restrict (Ioi (0:ℝ)))
    (fun n => (term_int F n).ofReal)
    ((h.summable hf).mul_left (2*π) |>.of_nonneg_of_le
      (fun _ => integral_nonneg fun _ => norm_nonneg _) (term_abs F))
  rw [Radial.plane hc hi]
  convert hu using 1
  symm
  exact setIntegral_congr_fun measurableSet_Ioi fun r hr => (angular hf hr).tsum_eq

open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Twist} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Twist) (v : Full L H K)

theorem singleCost_series [NeZero L] [NeZero H] :
    HasSum (fun n => EvenCert.signedCoeff n * threeMass t v n) (singleCost t v) := by
  obtain ⟨C,hc⟩ := growth_three t v
  have hd := fThree_diff t v
  have h : Continuous (antipode (fThree t v)) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp (bell_cont (4/3)))).mul
      ((hd.continuous.comp continuous_neg).inner (𝕜 := ℂ) hd.continuous)
  have hi := averagedSingle_int t v
  rw [funext (exchange_relative t v)] at hi
  rw [singleCost_plane,funext (exchange_relative t v)]
  have he := (Complex.reCLM.hasSum (plane_series hc hd h hi)).mul_left (2*weight^2)
  simp only [Complex.reCLM_apply,integral_complex_ofReal,Complex.ofReal_re,term_value] at he
  exact he

end FCI.Bose.Canonical
