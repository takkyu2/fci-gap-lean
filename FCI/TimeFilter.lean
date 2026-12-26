module

public import FCI.FilterTail

/-!
# An exact spectral filter with a stretched exponential time moment
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Finset Filter Topology
open scoped ComplexConjugate
namespace FCI.Filtering

/-- The transform is in angular frequency. The first absolute time moment
permits the use of an integrated Heisenberg orbit in the generator. -/
structure Window (Δ : ℝ) where
  w : ℝ → ℝ
  κ : ℝ
  pos : 0 < κ
  measurable : Measurable w
  weight : Integrable (fun t => |w t| * (1+|t|) * exp (κ*√|t|))
  pass : ∀ ω, |ω| ≤ Δ/6 → freq w ω = 1
  stop : ∀ ω, Δ ≤ |ω| → freq w ω = 0

theorem stretch {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (1+|t|) * exp (r*√|t|) ≤ (1+2/r^2) * exp ((2*r)*√|t|) := by
  let s := r*√|t|
  have hs : 0 ≤ s := by unfold s; positivity
  have hh := pow_div_factorial_le_exp s hs 2
  rw [show s^2 = r^2*|t| by unfold s; rw [mul_pow,sq_sqrt (abs_nonneg _)]] at hh
  norm_num [Nat.factorial] at hh
  have ht : |t| ≤ 2/r^2 * exp s := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [hh]
  have hu : 1+|t| ≤ (1+2/r^2)*exp s := by
    rw [add_mul,one_mul]
    exact add_le_add (one_le_exp_iff.mpr hs) ht
  rw [show 2*r*√|t| = s+s by unfold s; ring,exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hu (exp_pos _).le

theorem weight_integrable {d : ℝ} {w : ℝ → ℝ} (hd : 0 < d) (hw : Integrable w)
    (hm : Measurable w) :
    Integrable (fun t => |damping d t*w t| * (1+|t|) * exp (rate d/2*√|t|)) := by
  let r := rate d/2
  have hr := half_pos (rate_pos hd)
  have hb := damping_meas d
  refine (hw.norm.const_mul ((1+2/r^2)*decline⁻¹)).mono' (by fun_prop) ?_
  refine Eventually.of_forall fun t => ?_
  rw [norm_eq_abs,abs_of_nonneg (by positivity),abs_mul,abs_of_nonneg (damping_range d t).1,
    norm_eq_abs,mul_assoc]
  have h := stretch hr t
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  have he := mul_le_mul_of_nonneg_left h
    (mul_nonneg (damping_range d t).1 (abs_nonneg (w t)))
  refine he.trans ?_
  have hz := mul_le_mul_of_nonneg_left (damping_bound hd t)
    (show 0 ≤ (1+2/r^2)*|w t| by positivity)
  unfold r at *
  linarith only [hz]

theorem window_exists {Δ : ℝ} (hΔ : 0 < Δ) : Nonempty (Window Δ) := by
  obtain ⟨w,hc,hi,hp,hs⟩ := seed (show 0 < Δ/3 by positivity)
  have he : 0 < Δ/6 := by positivity
  refine ⟨⟨fun t => damping (Δ/6) t*w t,rate (Δ/6)/2,half_pos (rate_pos he),
    (damping_meas _).mul hc.measurable,weight_integrable he hi hc.measurable,?_,?_⟩⟩
  · intro ω hω
    apply damping_freq he hi
    intro y hy
    exact hp y (by linarith only [abs_sub_abs_le_abs_sub y ω,hy,hω])
  · intro ω hω
    apply damping_freq he hi
    intro y hy
    apply hs
    have hh := abs_sub_abs_le_abs_sub ω y
    rw [abs_sub_comm] at hh
    linarith only [hh,hω,hy,hΔ]

namespace Window

variable {Δ : ℝ} (b : Window Δ)

def mass := ∫ t, |b.w t| * (1+|t|)*exp (b.κ*√|t|)

theorem mass_nn : 0 ≤ b.mass := integral_nonneg fun _ => by positivity

theorem total (t : ℝ) : |b.w t| * (1+|t|) ≤ |b.w t| * (1+|t|)*exp (b.κ*√|t|) :=
  le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr (mul_nonneg b.pos.le (sqrt_nonneg _)))

theorem integrable : Integrable b.w := by
  refine b.weight.mono' b.measurable.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [norm_eq_abs]
  exact (le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg _))).trans
    (b.total t)

theorem normalized (hd : 0 < Δ) : ∫ t, b.w t = 1 := by
  have hh := b.pass 0 (by rw [abs_zero]; positivity)
  simp only [freq,wave,zero_mul,Complex.ofReal_zero,Complex.exp_zero,one_mul,
    integral_complex_ofReal] at hh
  exact_mod_cast hh

end Window
end FCI.Filtering
