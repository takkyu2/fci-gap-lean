module

public import FCI.DiagonalLoss

/-!
# Comparing losses with constant attenuation around one centre
-/

@[expose] public section
noncomputable section
open Finset Real
namespace FCI.Fock

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {d e : ι → ℝ} {fs : List (ι → ℂ)} {M δ : ℝ}

omit [DecidableEq ι] in
theorem boundedRows.faded_bound (h : boundedRows M fs) (hd : ∀ i, d i ∈ Set.Icc (0:ℝ) 1) :
    boundedRows M (faded d fs) := by
  intro g hg
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
  apply le_trans _ (h f hf)
  refine sum_le_sum fun i _ => ?_
  rw [fade,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hd i).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hd i).2

theorem fade_mode_diff {f : ι → ℂ} (h : ∑ i, |d i-e i| * ‖f i‖ ≤ δ) (v : State ι) :
    ‖mode (fade d f) v - mode (fade e f) v‖ ≤ δ * ‖v‖ := by
  have he : mode (fade d f) - mode (fade e f) =
      mode (fun i => ((d i-e i : ℝ):ℂ) * f i) := by
    simp only [mode,fade,Complex.ofReal_sub,sub_mul,sub_smul,sum_sub_distrib]
  rw [← LinearMap.sub_apply,he]
  exact l1_mode (by simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs] using h) _

theorem fade_word_diff (hm : 1 ≤ M) (hδ : 0 ≤ δ)
    (hd : ∀ i, d i ∈ Set.Icc (0:ℝ) 1) (he : ∀ i, e i ∈ Set.Icc (0:ℝ) 1)
    (ha : boundedRows M fs) (hb : ∀ f ∈ fs, ∑ i, |d i-e i| * ‖f i‖ ≤ δ) (v : State ι) :
    ‖word (faded d fs) v - word (faded e fs) v‖ ≤ wordPrice M fs.length * δ * ‖v‖ := by
  have hp := zero_le_one.trans hm
  induction fs with
  | nil => simp [faded,word,wordPrice]
  | cons f fs ih =>
    have h := ih ha.tail (fun w hw => hb w (List.mem_cons_of_mem _ hw))
    have hn := (ha.tail.faded_bound he).norm hp v
    rw [show (faded e fs).length = fs.length by simp [faded]] at hn
    have h₁ := (l1_mode ((ha.faded_bound hd).head) _).trans (mul_le_mul_of_nonneg_left h hp)
    have h₂ := (fade_mode_diff (hb f (by simp)) _).trans (mul_le_mul_of_nonneg_left hn hδ)
    have hc (d) : faded d (f::fs) = fade d f :: faded d fs := rfl
    rw [hc,hc,word,word,LinearMap.comp_apply,LinearMap.comp_apply,List.length_cons]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (mode (fade d f) (word (faded e fs) v)) _).trans
    rw [← map_sub]
    exact (add_le_add h₁ h₂).trans (price_succ hm _ _ _ hδ (norm_nonneg _))

theorem fade_uniform (fs : List (ι → ℂ)) (t : ℝ) (v : State ι) :
    word (faded (fun _ => t) fs) v = (t:ℂ)^fs.length • word fs v := by
  have he (f : ι → ℂ) : mode (fade (fun _ => t) f) = (t:ℂ) • mode f := by
    simp only [mode,fade,smul_sum,mul_smul]
  induction fs with
  | nil => simp [faded,word]
  | cons f fs ih =>
    rw [show faded (fun _ => t) (f::fs) =
          fade (fun _ => t) f :: faded (fun _ => t) fs from rfl,word,word,
      LinearMap.comp_apply,LinearMap.comp_apply,ih,he,LinearMap.smul_apply,map_smul,
      List.length_cons,pow_succ',mul_smul]

theorem fade_norm (fs : List (ι → ℂ)) (hl : 0 < fs.length) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) (v : State ι) :
    ‖word (faded (fun _ => t) fs) v‖ ≤ t * ‖word fs v‖ := by
  rw [fade_uniform,norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact mul_le_mul_of_nonneg_right (pow_le_of_le_one ht.1 ht.2 hl.ne') (norm_nonneg _)

theorem loss_scalar {u x y b c : ℝ} (hu : 0 ≤ 1-u^2)
    (hx : 0 ≤ x) (h : x ≤ (1-u^2)*y + u*b + c) :
    x^2 ≤ (1-u^2)*y^2 + b^2 + 2*c*x := by
  rcases le_total x c with hh|hh
  · linarith only [mul_nonneg hu (sq_nonneg y),sq_nonneg b,sq_nonneg x,
      mul_le_mul_of_nonneg_right hh hx]
  · have ht := pow_le_pow_left₀ (sub_nonneg.mpr hh) (sub_le_iff_le_add.mpr h) 2
    linarith only [ht,mul_nonneg hu (sq_nonneg (u*y-b)),sq_nonneg c]

theorem loss_price {u x y s e W V M z : ℝ} (hu : 0 ≤ 1-u^2)
    (hx : 0 ≤ x) (he : 0 ≤ e) (hw : 0 ≤ W) (hz : 0 ≤ z)
    (hh : x ≤ M*z) (hs : s^2 ≤ V*e)
    (h : x ≤ (1-u^2)*y + W*(2*u*s+e)*z) :
    x^2 ≤ (1-u^2)*y^2 + (4*W^2*V + 2*W*M) * e * z^2 := by
  have ht := loss_scalar (y := y) (b := 2*W*s*z) (c := W*e*z) hu hx (by linarith only [h])
  linarith only [ht,mul_le_mul_of_nonneg_left hs (sq_nonneg (W*z)),
    mul_le_mul_of_nonneg_left hh (mul_nonneg (mul_nonneg hw he) hz)]

end FCI.Fock
