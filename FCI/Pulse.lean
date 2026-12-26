module

public import FCI.HitRule

/-!
# A finite set of weighted jumps and its Heisenberg generator
-/

@[expose] public section
noncomputable section
open Finset
open scoped InnerProductSpace
namespace FCI.Cooling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def val (A : Obs E) (v : E) := (⟪v,A v⟫_ℂ).re

theorem val_add (A B : Obs E) (v : E) : val (A+B) v = val A v + val B v := by
  simp [val,inner_add_right]

theorem val_sub (A B : Obs E) (v : E) : val (A-B) v = val A v - val B v := by
  simp [val,inner_sub_right]

theorem val_smul (a : ℝ) (A : Obs E) (v : E) : val ((a:ℂ) • A) v = a * val A v := by
  rw [val,smul_apply,inner_smul_right,Complex.re_ofReal_mul,val]

theorem val_one (v : E) : val 1 v = ‖v‖^2 :=
  (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) v).symm

structure Pulse (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  I : Type
  finite : Fintype I
  a : I → ℝ
  pos : ∀ j, 0 ≤ a j
  op : I → Obs E

attribute [instance] Pulse.finite

namespace Pulse
variable [CompleteSpace E] (p : Pulse E)

def gain : Channel E := ∑ j, (p.a j : ℂ) • pull (p.op j)
def rate := p.gain 1
def gen : Channel E :=
  p.gain - ((1/2:ℝ):ℂ) • (ContinuousLinearMap.mul ℂ (Obs E) p.rate +
    (ContinuousLinearMap.mul ℂ (Obs E)).flip p.rate)

theorem gain_inner (B : Obs E) (v w : E) :
    ⟪v,p.gain B w⟫_ℂ = ∑ j, (p.a j:ℂ) * ⟪p.op j v,B (p.op j w)⟫_ℂ := by
  simp only [gain,sum_apply,inner_sum,smul_apply,inner_smul_right,pull_inner]

theorem gain_val (B : Obs E) (v : E) :
    val (p.gain B) v = ∑ j, p.a j * val B (p.op j v) := by
  simp only [val,gain_inner,Complex.re_sum,Complex.re_ofReal_mul]

theorem rate_inner (v w : E) :
    ⟪v,p.rate w⟫_ℂ = ∑ j, (p.a j:ℂ) * ⟪p.op j v,p.op j w⟫_ℂ :=
  p.gain_inner 1 v w

theorem rate_val (v : E) : val p.rate v = ∑ j, p.a j * ‖p.op j v‖^2 := by
  simp only [rate,gain_val,val_one]

theorem rate_nn (v : E) : 0 ≤ val p.rate v := by
  rw [rate_val]
  exact sum_nonneg fun j _ => mul_nonneg (p.pos j) (sq_nonneg _)

theorem rate_symm (v w : E) : ⟪p.rate v,w⟫_ℂ = ⟪v,p.rate w⟫_ℂ := by
  rw [← inner_conj_symm,rate_inner,rate_inner]
  simp only [map_sum,map_mul,Complex.conj_ofReal,inner_conj_symm]

theorem gen_apply (B : Obs E) :
    p.gen B = p.gain B - ((1/2:ℝ):ℂ) • (p.rate*B+B*p.rate) := rfl

theorem gen_one : p.gen 1 = 0 := by
  rw [gen_apply,mul_one,one_mul,← two_smul ℂ p.rate,smul_smul,
    show ((1/2:ℝ):ℂ)*2 = 1 by norm_num,one_smul,rate,sub_self]

theorem gen_val (B : Obs E) (hb : ∀ v w, ⟪B v,w⟫_ℂ = ⟪v,B w⟫_ℂ) (v : E) :
    val (p.gen B) v = val (p.gain B) v - (⟪v,p.rate (B v)⟫_ℂ).re := by
  rw [gen_apply,val_sub,val_smul,val_add]
  have he : val (B*p.rate) v = val (p.rate*B) v := by
    rw [val,val,mul_apply_eq_comp,mul_apply_eq_comp,← hb,← rate_symm,← inner_conj_symm,Complex.conj_re]
  rw [he]
  simp only [val,mul_apply_eq_comp]
  ring

theorem gen_rate (v : E) : val (p.gen p.rate) v = val (p.gain p.rate) v - ‖p.rate v‖^2 := by
  rw [gen_val p _ p.rate_symm,← rate_symm]
  exact congrArg (val (p.gain p.rate) v - ·)
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

end Pulse
end FCI.Cooling
