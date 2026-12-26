module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A smooth seed with an exact plateau in angular frequency
-/

@[expose] public section
noncomputable section
open MeasureTheory Real FourierTransform
open scoped ComplexConjugate
namespace FCI.Filtering

def wave (ω t : ℝ) := Complex.exp (((ω*t:ℝ):ℂ)*Complex.I)
def freq (w : ℝ → ℝ) (ω : ℝ) : ℂ := ∫ t, wave ω t * (w t:ℂ)

theorem wave_norm (ω t : ℝ) : ‖wave ω t‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _

theorem wave_cont (ω : ℝ) : Continuous (wave ω) := by unfold wave; fun_prop

theorem wave_neg (ω t : ℝ) : wave (-ω) t = conj (wave ω t) := by
  simp [wave,← Complex.exp_conj]

theorem wave_add (ω s t : ℝ) : wave (ω+s) t = wave ω t * wave s t := by
  simp only [wave,add_mul,Complex.ofReal_add,Complex.exp_add]

def spectrum (w : ℝ → ℂ) (ω : ℝ) : ℂ := ∫ t, wave ω t * w t

theorem integrate_wave {w : ℝ → ℂ} (h : Integrable w) (ω : ℝ) :
    Integrable (fun t => wave ω t * w t) := by
  refine h.norm.mono' ((wave_cont ω).aestronglyMeasurable.mul h.1) ?_
  exact Filter.Eventually.of_forall fun t => by rw [norm_mul,wave_norm,one_mul]

theorem real_spectrum {w : ℝ → ℂ} (h : Integrable w) (ω : ℝ) :
    freq (fun t => (w t).re) ω = (spectrum w ω + conj (spectrum w (-ω)))/2 := by
  have hc : Integrable (fun t => conj (wave (-ω) t * w t)) :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp (integrate_wave h (-ω))
  rw [freq,spectrum,spectrum,← integral_conj,← integral_add (integrate_wave h ω)
    hc,← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [map_mul,wave_neg,starRingEnd_self_apply,← mul_add,Complex.add_conj]
  push_cast
  ring

theorem spectrum_fourier (f : SchwartzMap ℝ ℂ) (ω : ℝ) :
    spectrum ⇑(𝓕 f : SchwartzMap ℝ ℂ) ω = f (ω/(2*π)) := by
  have he : 𝓕⁻ (𝓕 (f:ℝ → ℂ)) = f :=
    f.continuous.fourierInv_fourier_eq f.integrable (by
      rw [← SchwartzMap.fourier_coe]
      exact (𝓕 f).integrable)
  have hh := congrFun he (ω/(2*π))
  rw [Real.fourierInv_eq'] at hh
  refine Eq.trans ?_ hh
  rw [spectrum,SchwartzMap.fourier_coe]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [smul_eq_mul,Real.inner_apply,show 2*π*(t*(ω/(2*π))) = ω*t by field_simp]
  rfl

theorem seed {d : ℝ} (hd : 0 < d) :
    ∃ w : ℝ → ℝ, Continuous w ∧ Integrable w ∧
    (∀ ω, |ω| ≤ d → freq w ω = 1) ∧ (∀ ω, 2*d ≤ |ω| → freq w ω = 0) := by
  let b : ContDiffBump (0:ℝ) := ⟨d/(2*π),2*d/(2*π),by positivity,by gcongr; linarith⟩
  let f : SchwartzMap ℝ ℂ := (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)
  let g : ℝ → ℂ := ⇑(𝓕 f : SchwartzMap ℝ ℂ)
  have hg : Integrable g := (𝓕 f).integrable
  have he (ω : ℝ) : freq (fun t => (g t).re) ω =
      ((b (ω/(2*π)):ℂ) + (b (-ω/(2*π)):ℂ))/2 := by
    rw [real_spectrum hg,spectrum_fourier f,spectrum_fourier f]
    exact congrArg (fun z : ℂ => ((b (ω/(2*π)):ℂ) + z)/2) (Complex.conj_ofReal _)
  refine ⟨fun t => (g t).re,Complex.continuous_re.comp (𝓕 f).continuous,Complex.reCLM.integrable_comp hg,?_,?_⟩
  · have hu (ω) (h : |ω| ≤ d) : b (ω/(2*π)) = 1 := by
      apply b.one_of_mem_closedBall
      rw [Metric.mem_closedBall,dist_zero_right,norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < 2*π)]
      exact div_le_div_of_nonneg_right h (by positivity)
    intro ω hω
    rw [he,hu _ hω,hu _ (by rwa [abs_neg])]
    norm_num
  · have hu (ω) (h : 2*d ≤ |ω|) : b (ω/(2*π)) = 0 := by
      apply b.zero_of_le_dist
      rw [dist_zero_right,norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < 2*π)]
      exact div_le_div_of_nonneg_right h (by positivity)
    intro ω hω
    rw [he,hu _ hω,hu _ (by rwa [abs_neg])]
    norm_num

end FCI.Filtering
