module

public import FCI.FilterSeed

/-!
# Finite averaging of frequency shifts
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Finset Filter Topology
open scoped ComplexConjugate
namespace FCI.Filtering

def pinch (a t : ℝ) := (1+cos (a*t))/2

theorem pinch_range (a t : ℝ) : pinch a t ∈ Set.Icc (0:ℝ) 1 := by
  unfold pinch
  exact ⟨by linarith [neg_one_le_cos (a*t)],by linarith [cos_le_one (a*t)]⟩

theorem pinch_cont (a : ℝ) : Continuous (pinch a) := by unfold pinch; fun_prop

theorem pinch_wave (a t : ℝ) :
    (pinch a t:ℂ) = (2 + wave a t + wave (-a) t)/4 := by
  have he : wave a t + wave (-a) t = 2*(cos (a*t):ℂ) := by
    rw [wave_neg]
    rw [Complex.add_conj]
    rw [wave,Complex.exp_ofReal_mul_I_re,Complex.ofReal_mul,Complex.ofReal_ofNat]
  rw [pinch,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_ofNat,
    add_assoc (2:ℂ),he]
  ring

theorem pinch_shift {w : ℝ → ℝ} (hw : Integrable w) (a ω : ℝ) :
    freq (fun t => pinch a t * w t) ω =
      (2*freq w ω + freq w (ω+a) + freq w (ω+ -a))/4 := by
  have h (r : ℝ) : Integrable (fun t => wave r t * (w t:ℂ)) := integrate_wave hw.ofReal r
  unfold freq
  erw [← integral_const_mul,← integral_add ((h ω).const_mul 2) (h (ω+a)),
    ← integral_add (((h ω).const_mul 2).add (h (ω+a))) (h (ω+ -a)),← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only [Pi.add_apply]
  rw [Complex.ofReal_mul,pinch_wave,wave_add,wave_add]
  ring

def step (d : ℝ) (k : ℕ) := d / ((k+1:ℝ)*(k+2))
def residue (d : ℝ) (n : ℕ) := d / (n+1:ℝ)

theorem prices (d : ℝ) (n : ℕ) :
    residue d (n+1) + step d n = residue d n := by
  simp only [step,residue,Nat.cast_add,Nat.cast_one,show (n:ℝ)+1+1=n+2 by ring]
  field_simp
  ring

def attenuationSeq (d : ℝ) (n : ℕ) (t : ℝ) :=
  ∏ k ∈ range n, pinch (step d k) t

theorem attenuationSeq_succ (d : ℝ) (n : ℕ) (t : ℝ) :
    attenuationSeq d (n+1) t = pinch (step d n) t * attenuationSeq d n t := by
  rw [attenuationSeq,prod_range_succ,mul_comm,attenuationSeq]

theorem attenuate_cont (d : ℝ) (n : ℕ) : Continuous (attenuationSeq d n) :=
  continuous_finsetProd _ (fun _ _ => pinch_cont _)

theorem attenuate_range (d : ℝ) (n : ℕ) (t : ℝ) :
    attenuationSeq d n t ∈ Set.Icc (0:ℝ) 1 :=
  ⟨prod_nonneg fun _ _ => (pinch_range ..).1,
   prod_le_one₀ (fun _ _ => (pinch_range ..).1) fun _ _ => (pinch_range ..).2⟩

theorem attenuate_int {w : ℝ → ℝ} (h : Integrable w) (d : ℝ) (n : ℕ) :
    Integrable (fun t => attenuationSeq d n t * w t) := by
  refine h.norm.mono' ((attenuate_cont d n).aestronglyMeasurable.mul h.1) ?_
  exact Eventually.of_forall fun t => by
    rw [norm_mul,norm_eq_abs,abs_of_nonneg (attenuate_range ..).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (attenuate_range ..).2

end FCI.Filtering
