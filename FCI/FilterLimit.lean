module

public import FCI.FilterShift

/-!
# Passing from the finite products to an exact frequency cutoff
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Finset Filter Topology
open scoped ComplexConjugate
namespace FCI.Filtering

variable {d : ℝ} {w : ℝ → ℝ}

theorem plateau (hd : 0 < d) (hw : Integrable w) (n : ℕ) (ω : ℝ) (c : ℂ)
    (h : ∀ y, |y-ω| ≤ d-residue d n → freq w y = c) :
    freq (fun t => attenuationSeq d n t * w t) ω = c := by
  induction n generalizing ω with
  | zero =>
    simp only [attenuationSeq,range_zero,prod_empty,one_mul]
    exact h ω (by simp [residue])
  | succ n ih =>
    have hp : 0 ≤ step d n := by unfold step; positivity
    have hh (a) (ha : |a| ≤ step d n) :
        freq (fun t => attenuationSeq d n t * w t) (ω+a) = c := by
      apply ih
      intro y hy
      apply h
      rw [show y-ω = (y-(ω+a))+a by ring]
      exact (abs_add_le ..).trans (by linarith only [ha,hy,prices d n])
    have he := hh 0 (by simpa using hp)
    rw [add_zero] at he
    simp only [attenuationSeq_succ,mul_assoc]
    rw [pinch_shift (attenuate_int hw d n),he,hh _ (abs_of_nonneg hp).le,
      hh _ (by rw [abs_neg,abs_of_nonneg hp])]
    ring

def damping (d t : ℝ) := ⨅ n : ℕ, attenuationSeq d n t

theorem damping_tends (d t : ℝ) :
    Tendsto (fun n => attenuationSeq d n t) atTop (𝓝 (damping d t)) := by
  apply tendsto_atTop_ciInf
  · apply antitone_nat_of_succ_le
    intro n
    rw [attenuationSeq_succ]
    exact mul_le_of_le_one_left (attenuate_range ..).1 (pinch_range ..).2
  · exact ⟨0,Set.forall_mem_range.mpr fun n => (attenuate_range ..).1⟩

theorem damping_range (d t : ℝ) : damping d t ∈ Set.Icc (0:ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (damping_tends d t)
    (Eventually.of_forall fun n => attenuate_range d n t)

theorem damping_le (d t : ℝ) (n : ℕ) : damping d t ≤ attenuationSeq d n t :=
  ciInf_le (f := fun k => attenuationSeq d k t)
    ⟨0,Set.forall_mem_range.mpr fun _ => (attenuate_range ..).1⟩ n

theorem damping_meas (d : ℝ) : Measurable (damping d) := by
  exact measurable_of_tendsto_metrizable' (f := fun n => attenuationSeq d n) atTop
    (fun n => (attenuate_cont d n).measurable) (tendsto_pi_nhds.mpr (damping_tends d))

theorem damping_freq (hd : 0 < d) (hw : Integrable w) (ω : ℝ) (c : ℂ)
    (h : ∀ y, |y-ω| ≤ d → freq w y = c) :
    freq (fun t => damping d t * w t) ω = c := by
  let F := fun n t => wave ω t * ((attenuationSeq d n t * w t:ℝ):ℂ)
  apply tendsto_nhds_unique (f := fun n => ∫ t, F n t) (l := atTop)
  · refine tendsto_integral_of_dominated_convergence (fun t => ‖w t‖)
      (fun n => (integrate_wave (attenuate_int hw d n).ofReal ω).1) hw.norm
      (fun n => Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => ?_)
    · simp only [F,norm_mul,wave_norm,one_mul,Complex.norm_real,norm_eq_abs,
        abs_of_nonneg (attenuate_range d n t).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (attenuate_range ..).2
    · exact tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp
        ((damping_tends d t).mul tendsto_const_nhds))
  · exact tendsto_const_nhds.congr (fun n =>
      (plateau hd hw n ω c fun y hy => h y (hy.trans
        (sub_le_self _ (by unfold residue; positivity)))).symm)

end FCI.Filtering
