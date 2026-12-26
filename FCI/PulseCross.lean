module

public import FCI.PulseBound

/-!
# A vanishing bound for observables nonpositive on the kernel

Only the quadratic form and orthogonal projection are used. In particular
this estimate does not introduce a dimension-dependent norm conversion.
-/

@[expose] public section
noncomputable section
open Real
open scoped InnerProductSpace
namespace FCI.Cooling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : Obs E} {M r : ℝ}

theorem val_scale_cross (A : Obs E) (x y : E) (r : ℝ) :
    r * val A (x+y) =
      val A ((r:ℂ) • x+y) + (r-r^2) * val A x + (r-1) * val A y := by
  simp only [val,map_add,map_smul,inner_add_left,inner_add_right,inner_smul_left,
    inner_smul_right,Complex.add_re,Complex.conj_ofReal,Complex.re_ofReal_mul]
  ring

theorem norm_scale_cross (x y : E) (h : ⟪x,y⟫_ℂ = 0) (r : ℝ) :
    ‖(r:ℂ) • x+y‖^2 = r^2 * ‖x‖^2 + ‖y‖^2 := by
  have he : ⟪(r:ℂ) • x,y⟫_ℂ = 0 := by rw [inner_smul_left,h,mul_zero]
  have ht := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ he
  rw [← sq,← sq,← sq,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] at ht
  exact ht

theorem val_cross (h : BoundedBy A M) (hM : 0 ≤ M) {x y : E} (hx : val A x ≤ 0)
    (ho : ⟪x,y⟫_ℂ = 0) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    r*val A (x+y) ≤ M*r^2*‖x‖^2 + 2*M*‖y‖^2 := by
  have hi := (abs_le.mp (h ((r:ℂ) • x+y))).2
  rw [norm_scale_cross _ _ ho] at hi
  have hj := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ r-r^2 by nlinarith [hr.1,hr.2]) hx
  have hk := mul_le_mul_of_nonpos_left (abs_le.mp (h y)).1 (sub_nonpos.mpr hr.2)
  rw [val_scale_cross]
  linarith only [hi,hj,hk,mul_nonneg (mul_nonneg hr.1 hM) (sq_nonneg ‖y‖)]

namespace Pulse

variable [FiniteDimensional ℂ E] {p : Pulse E} {γ a t : ℝ}

structure Gapped (p : Pulse E) (γ a : ℝ) : Prop where
  pos : 0 < γ
  speed : 0 < a
  gap : ∀ v, γ*‖v-(LinearMap.ker p.rate.toLinearMap).starProjection v‖^2 ≤ val p.rate v
  decay : ∀ t ≥ (0:ℝ), ∀ v, val (p.run t p.rate) v ≤ exp (-a*t)*val p.rate v

theorem Gapped.cross (h : Gapped p γ a) (hb : BoundedBy A M) (hM : 0 ≤ M)
    (hz : ∀ v, p.rate v = 0 → val A v ≤ 0) (hr : r ∈ Set.Icc (0:ℝ) 1) (v : E) :
    r*val A v ≤ M*r^2*‖v‖^2 + (2*M/γ)*val p.rate v := by
  let W := LinearMap.ker p.rate.toLinearMap
  let x := W.starProjection v
  have hx : x ∈ W := W.starProjection_apply_mem v
  have ho := (W.mem_orthogonal _).mp (W.sub_starProjection_mem_orthogonal v) x hx
  have hc := val_cross hb hM (hz x hx) ho hr
  rw [add_sub_cancel] at hc
  refine hc.trans (add_le_add (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (W.norm_starProjection_apply_le v) 2) (by positivity)) ?_)
  rw [div_mul_eq_mul_div,le_div_iff₀ h.pos]
  linarith only [mul_le_mul_of_nonneg_left (h.gap v) hM]

end Pulse
end FCI.Cooling
