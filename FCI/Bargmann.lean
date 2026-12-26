module

public import FCI.Circular
public import FCI.UnfoldDet

/-!
# Reproduction of the normalized contact on the plane

No decay is assumed for the unnormalized section. The translated
integrand has a Gaussian majorant from periodicity of the physical norm.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Metric
open scoped ComplexConjugate InnerProductSpace
namespace FCI.Radial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem mean {b : ℝ} (hb : 0 < b) {f : ℂ → E} (hf : Differentiable ℂ f)
    (hi : Integrable (fun z => bell b z • f z)) :
    ∫ z, bell b z • f z = (π / b) • f 0 := by
  have hc := (bell_cont b).smul hf.continuous
  rw [← bell_total hb,← integral_smul_const]
  refine plane_congr hc hi ((bell_cont b).smul continuous_const)
    ((bell_int hb).smul_const _) ?_
  intro r _
  have he (g : ℂ → E) : circleAverage (fun z => bell b z • g z) 0 r =
      exp (-b*|r|^2) • circleAverage g 0 r := by
    rw [← circleAverage_fun_smul]
    apply circleAverage_congr_sphere
    intro z hz
    dsimp only [bell]
    rw [mem_sphere_zero_iff_norm.mp hz]
  rw [he,he,hf.diffContOnCl.circleAverage,circleAverage_const]

end FCI.Radial

namespace FCI.Box
open _root_.FCI.Frame Radial

variable {L H : ℕ} (t : Deformation) (v : Space L H)

def directKernel (t : Deformation) (v : Space L H) (x y : ℂ) :=
  carrier x y ^ 2 * ⟪bn t v x,bn t v y⟫_ℂ

theorem direct_cont : Continuous (Function.uncurry (directKernel t v)) :=
  (carrier_cont.pow 2).mul (((bn_cont t v).comp continuous_fst).inner
    ((bn_cont t v).comp continuous_snd))

theorem direct_norm (x y : ℂ) : ‖directKernel t v x y‖ ≤
    bell 1 (y-x) * (‖bn t v x‖ * ‖bn t v y‖) := by
  rw [directKernel,norm_mul,norm_pow,carrier_norm,← exp_nat_mul,bell]
  push_cast
  rw [show 2*(-‖y-x‖^2/2) = -1*‖y-x‖^2 by ring]
  exact mul_le_mul_of_nonneg_left (norm_inner_le_norm ..) (exp_pos _).le

def holPair (t : Deformation) (v : Space L H) (x u : ℂ) :=
  (envelopeAt x:ℂ)^2 * Complex.exp (-2*conj x*u) * ⟪bn t v x,bx L H t (x+u) v⟫_ℂ

theorem holPair_diff (x : ℂ) : Differentiable ℂ (holPair t v x) := by
  have hh : Differentiable ℂ (fun u => bx L H t (x+u) v) :=
    (bx_diff t v).comp (differentiable_id.const_add x)
  exact (show Differentiable ℂ (fun u => (envelopeAt x:ℂ)^2 *
    Complex.exp (-2*conj x*u)) by fun_prop).mul ((innerSL ℂ (bn t v x)).differentiable.comp hh)

theorem holPair_zero (x : ℂ) : holPair t v x 0 = (mDensity t v x:ℂ) := by
  have he : ⟪bn t v x,bn t v x⟫_ℂ = (‖bn t v x‖:ℂ)^2 := inner_self_eq_norm_sq_to_K ..
  rw [← bn_density,Complex.ofReal_pow,← he,holPair,add_zero,
    mul_zero,Complex.exp_zero,mul_one]
  conv_rhs => rhs; rw [bn]
  rw [inner_smul_right]

theorem carrier_translate (x u : ℂ) :
    carrier x (x+u) ^ 2 * (envelopeAt (x+u):ℂ)^2 =
      (bell 2 u:ℂ) * ((envelopeAt x:ℂ)^2 * Complex.exp (-2*conj x*u)) := by
  simp only [carrier,env_complex,bell,Complex.ofReal_exp,← Complex.exp_nat_mul,
    ← Complex.exp_add]
  congr 1
  simp only [← Complex.normSq_eq_norm_sq,Complex.ofReal_mul,Complex.ofReal_neg,
    Complex.ofReal_ofNat,← Complex.mul_conj,map_add]
  push_cast
  ring

theorem direct_translate (x u : ℂ) :
    directKernel t v x (x+u) = bell 2 u • holPair t v x u := by
  rw [directKernel]
  conv_lhs => rhs; rhs; rw [bn]
  rw [inner_smul_right,← mul_assoc,carrier_translate,
    holPair,Complex.real_smul]
  ring

variable [NeZero L] [NeZero H]

theorem direct_int (x : ℂ) : Integrable (directKernel t v x) := by
  obtain ⟨M,hM,hb⟩ := bn_bounded t v
  refine (((bell_int zero_lt_one).comp_sub_right x).mul_const (M*M)).mono'
    ((direct_cont t v).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable ?_
  filter_upwards with y
  exact (direct_norm t v x y).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (hb x) (hb y) (norm_nonneg _) hM) (bell_pos ..).le)

theorem reproduce_pair (x : ℂ) :
    ∫ y, directKernel t v x y = ((π/2:ℝ):ℂ) * mDensity t v x := by
  have hi := (direct_int t v x).comp_add_left x
  rw [← integral_add_left_eq_self _ x]
  simp_rw [direct_translate] at hi ⊢
  rw [mean (by norm_num) (holPair_diff t v x) hi,holPair_zero,Complex.real_smul]

end FCI.Box
