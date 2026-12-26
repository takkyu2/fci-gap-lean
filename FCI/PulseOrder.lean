module

public import FCI.PulseTime
public import FCI.PulseMinimum

/-!
# Order preservation in finite volume

At a negative space-time minimum the exponential rescaling has strictly
positive time derivative. The minimum may be on the final time slice.
-/

@[expose] public section
noncomputable section
open Filter Topology Metric
open scoped InnerProductSpace
namespace FCI.Cooling

theorem left_min {f : ℝ → ℝ} {a b : ℝ} (ha : 0 < a)
    (h : ∀ s ∈ Set.Ioo 0 a, f a ≤ f s) (hd : HasDerivAt f b a) : b ≤ 0 := by
  have ht : Tendsto (slope f a) (𝓝[<] a) (𝓝 b) :=
    hd.tendsto_slope.mono_left (nhdsWithin_mono _ (fun x hx => show x ≠ a from (show x < a from hx).ne))
  apply le_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT ha] with s hs
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (h _ hs)) (sub_nonpos.mpr hs.2.le)

namespace Pulse
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {A B : Obs E} {t : ℝ} (p : Pulse E)

theorem positive (ht : 0 ≤ t) (hA : ∀ v, 0 ≤ val A v) (v : E) :
    0 ≤ val (p.run t A) v := by
  by_contra! hh
  have hv : v ≠ 0 := fun h => by simp [val,h] at hh
  let u := (‖v‖⁻¹:ℂ) • v
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hv
  let f (x : ℝ × E) := Real.exp (-x.1) * val (p.run x.1 A) x.2
  have hf : Continuous f :=
    continuous_fst.neg.rexp.mul (Complex.continuous_re.comp (continuous_snd.inner
      (((p.time_cont A).comp continuous_fst).clm_apply continuous_snd)))
  have hs : (t,u) ∈ Set.Icc 0 t ×ˢ sphere (0:E) 1 :=
    ⟨⟨ht,le_rfl⟩,mem_sphere.mpr (by rw [dist_zero_right,hu])⟩
  obtain ⟨⟨s,w⟩,⟨⟨hs₁,hs₂⟩,hw⟩,hm⟩ :=
    (isCompact_Icc.prod (isCompact_sphere (0:E) 1)).exists_isMinOn ⟨_,hs⟩ hf.continuousOn
  have hw' : ‖w‖ = 1 := by simpa using hw
  have hn : val (p.run s A) w < 0 := by
    have h : f (s,w) < 0 := (hm hs).trans_lt (by
      dsimp only [f,u]
      rw [val_scale]
      exact mul_neg_of_pos_of_neg (Real.exp_pos _)
        (mul_neg_of_pos_of_neg (by rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm]; positivity) hh))
    exact neg_of_mul_neg_right h (Real.exp_pos _).le
  have hs' : 0 < s := lt_of_le_of_ne hs₁ fun he => by
    rw [← he,p.initial,one_apply_eq_self] at hn
    exact hn.not_ge (hA _)
  have hm' (y : E) (hy : ‖y‖ = 1) : val (p.run s A) w ≤ val (p.run s A) y :=
    le_of_mul_le_mul_left (hm (show (s,y) ∈ _ from ⟨⟨hs₁,hs₂⟩,by simpa using hy⟩)) (Real.exp_pos _)
  have hg := p.gen_min hw' hm'
  have hd := (Real.hasDerivAt_exp (-s) |>.comp s (hasDerivAt_id' s).neg).mul (p.derivative' A w s)
  have he := left_min (f := fun r => f (r,w)) hs' (fun r hr =>
    hm (show (r,w) ∈ _ from ⟨⟨hr.1.le,hr.2.le.trans hs₂⟩,hw⟩)) hd
  simp only [Function.comp_apply,mul_neg,mul_one,neg_mul] at he
  exact he.not_gt (add_pos_of_pos_of_nonneg
    (neg_pos.mpr (mul_neg_of_pos_of_neg (Real.exp_pos _) hn))
    (mul_nonneg (Real.exp_pos _).le hg))

theorem mono (ht : 0 ≤ t) (h : ∀ v, val A v ≤ val B v) (v : E) :
    val (p.run t A) v ≤ val (p.run t B) v := by
  have he (w) : 0 ≤ val (B-A) w := by rw [val_sub]; exact sub_nonneg.mpr (h w)
  simpa only [map_sub,val_sub,sub_nonneg] using p.positive ht he v

end Pulse
end FCI.Cooling
