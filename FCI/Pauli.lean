module

public import FCI.Model
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Pauli bounds and interband terms for one on-site pair

The upper-band vacuum condition is imposed only in the first estimate.
The comparison `bare_contact` applies to an arbitrary physical state.
-/

@[expose] public section
noncomputable section

open Real
open scoped InnerProductSpace

namespace FCI

theorem weight_range : 274/1000 < p₁ ∧ p₁ < 277/1000 := by
  have h := Real.sq_sqrt (by norm_num : 0 ≤ (3:ℝ))
  have h1 : (173:ℝ)/100 < √3 := by nlinarith [Real.sqrt_nonneg 3]
  have h2 : √3 < (1734:ℝ)/1000 := by nlinarith
  have hp : 0 < 2 * Real.pi := by positivity
  rw [p₁, lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor
  · linarith [Real.pi_lt_d2]
  · linarith [Real.pi_gt_d2]

theorem contact_weight : 21/100 ≤ (1-p₁) * p₁ / frameFloor^2 := by
  have ht := mul_le_mul (show (722:ℝ)/1000 ≤ 1-p₁ by linarith [weight_range.2])
    (weight_range.1.le) (by norm_num) (by linarith [weight_range.2])
  unfold frameFloor
  rw [le_div_iff₀ (by norm_num : 0 < ((967:ℝ)/1000)^2)]
  linarith

theorem derivative_weight : p₁/frameFloor * (1+1/100) ≤ 29/100 := by
  unfold frameFloor
  linarith [weight_range.2]

section Mode

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Diagonal CAR gives the Pauli estimate in any representation. -/
theorem mode_sq (a : E →L[ℂ] E) (q : ℝ)
    (car : ∀ x, a (a.adjoint x) + a.adjoint (a x) = (q:ℂ) • x)
    (x : E) : ‖a x‖^2 ≤ q * ‖x‖^2 := by
  have h := congrArg (fun y => ⟪x, y⟫_ℂ) (car x)
  change ⟪x, a (a.adjoint x) + a.adjoint (a x)⟫_ℂ = ⟪x, (q:ℂ) • x⟫_ℂ at h
  rw [inner_add_right, ← ContinuousLinearMap.adjoint_inner_left a (a.adjoint x) x,
    ContinuousLinearMap.adjoint_inner_right a x (a x), inner_smul_right] at h
  have he := congrArg Complex.re h
  rw [Complex.add_re, Complex.re_ofReal_mul] at he
  have re (y : E) : (⟪y, y⟫_ℂ).re = ‖y‖^2 :=
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) y).symm
  rw [re, re, re] at he
  linarith [sq_nonneg ‖a.adjoint x‖]

/-- Quantitative (N5), even for a non-translation-invariant conditional
vector. A one-percent error in the periodised one-body norm suffices. -/
theorem orbital_cap (physical lower upper : E →L[ℂ] E) (q : ℝ)
    (split : physical = lower + upper)
    (car : ∀ x, lower (lower.adjoint x) + lower.adjoint (lower x) = (q:ℂ) • x)
    (hrow : q ≤ p₁/frameFloor * (1+1/100))
    (x : E) (hv : upper x = 0) :
    ‖physical x‖^2 ≤ (29/100) * ‖x‖^2 := by
  rw [split, add_apply, hv, add_zero]
  exact (mode_sq lower q car x).trans
    (mul_le_mul_of_nonneg_right (hrow.trans derivative_weight) (sq_nonneg _))

end Mode

/-- The optimum over the two contamination terms is below 6.30 at 1.47. -/
theorem mixing_price {t x y z : ℝ} (ht : 0 ≤ t) (hb : t ≤ x+y+z) :
    100 * t^2 ≤ 147*x^2 + 630*(y^2+z^2) := by
  have h2 := pow_le_pow_left₀ ht hb 2
  nlinarith [sq_nonneg (47*x-100*(y+z)), sq_nonneg (y-z), sq_nonneg y, sq_nonneg z]

section Pair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- No lower-band condition on `ψ`. Moving the contamination past the
other annihilator is what makes its cost an upper-band particle number. -/
theorem bare_contact (a b p q u v : E →ₗ[ℂ] E) (ψ : E)
    (ha : a = p + u) (hb : b = q + v) (hcar : ∀ x, v (p x) = -p (v x))
    (ha' : ∀ x, ‖b x‖ ≤ ‖x‖) (hp : ∀ x, ‖p x‖ ≤ ‖x‖)
    {vc : ℝ} (hvc : 0 ≤ vc)
    (hc : ‖q (p ψ)‖^2 = (1-p₁) * p₁ / frameFloor^2 * vc) :
    vc ≤ 7 * ‖b (a ψ)‖^2 + 30 * (‖u ψ‖^2 + ‖v ψ‖^2) := by
  have he : q (p ψ) = b (a ψ) - b (u ψ) + p (v ψ) := by
    rw [ha, LinearMap.add_apply, map_add, add_sub_cancel_right, hb,
      LinearMap.add_apply, hcar]
    abel
  have hn : ‖q (p ψ)‖ ≤ ‖b (a ψ)‖ + ‖u ψ‖ + ‖v ψ‖ := by
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add le_rfl (ha' _))) (hp _))
  have hw := mul_le_mul_of_nonneg_right contact_weight hvc
  have hm := mixing_price (norm_nonneg _) hn
  rw [hc] at hm
  linarith

end Pair

end FCI
