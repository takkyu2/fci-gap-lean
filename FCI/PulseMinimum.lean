module

public import FCI.Pulse
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A minimum principle on real quadratic forms

Self-adjointness of the input is unnecessary. The generator is tangent
to the cone of operators whose real quadratic form is nonnegative.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace FCI.Cooling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {v : E} {A : Obs E}

theorem val_scale (A : Obs E) (a : ℂ) (v : E) : val A (a • v) = ‖a‖^2 * val A v := by
  rw [val,map_smul,inner_smul_left,inner_smul_right,← mul_assoc,
    Complex.conj_mul',← Complex.ofReal_pow,Complex.re_ofReal_mul,val]

theorem cross_at_zero (ha : ∀ w, 0 ≤ val A w) (hv : val A v = 0) (u : E) :
    (⟪u,A v⟫_ℂ).re + (⟪v,A u⟫_ℂ).re = 0 := by
  let f (r : ℝ) := v + r • u
  have hmin : IsLocalMin (fun r => val A (f r)) 0 := by
    apply Eventually.of_forall
    intro r
    change val A (f 0) ≤ val A (f r)
    simpa only [f,zero_smul,add_zero,hv] using ha (f r)
  have hd : HasDerivAt f u 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add v
  have hg : HasDerivAt (fun r => A (f r)) (A u) 0 :=
    ((A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _ hd)
  have hh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ (hd.inner ℂ hg)
  have he := hmin.hasDerivAt_eq_zero hh
  simpa only [Complex.reCLM_apply,Complex.add_re,f,zero_smul,add_zero,add_comm] using he

theorem val_min {a : ℝ} (h : ∀ w, ‖w‖ = 1 → a ≤ val A w) (u : E) :
    a*‖u‖^2 ≤ val A u := by
  by_cases hu : u = 0
  · simp [hu,val]
  have he := h ((‖u‖⁻¹:ℂ) • u) (norm_smul_inv_norm hu)
  rw [val_scale,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    inv_pow,← div_eq_inv_mul] at he
  exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hu) _)).mp he

namespace Pulse
variable [CompleteSpace E] (p : Pulse E)

theorem gen_min (hv : ‖v‖ = 1) (hm : ∀ u, ‖u‖ = 1 → val A v ≤ val A u) :
    0 ≤ val (p.gen A) v := by
  let C := A - ((val A v:ℝ):ℂ) • (1:Obs E)
  have hp (w) : 0 ≤ val C w := by
    rw [show C = A - ((val A v:ℝ):ℂ) • (1:Obs E) from rfl,val_sub,val_smul,val_one,sub_nonneg]
    exact val_min hm w
  have hz : val C v = 0 := by simp only [C,val_sub,val_smul,val_one,hv,one_pow,mul_one,sub_self]
  have he : p.gen A = p.gen C := by rw [show C = A - ((val A v:ℝ):ℂ) • (1:Obs E) from rfl,map_sub,map_smul,p.gen_one,smul_zero,sub_zero]
  have hx : val (p.rate*C+C*p.rate) v = 0 := by
    rw [val_add,val,val,mul_apply_eq_comp,mul_apply_eq_comp,← p.rate_symm]
    exact cross_at_zero hp hz _
  rw [he,gen_apply,val_sub,val_smul,hx,mul_zero,sub_zero,gain_val]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (p.pos j) (hp _)

end Pulse
end FCI.Cooling
