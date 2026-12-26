module

public import FCI.LocalInverse

/-!
# Detecting a separation of two approximate eigenvalues by a bounded local test
-/

@[expose] public section
noncomputable section
open Real Finset Module MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Flow
open Cooling Level
namespace Resolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {A B H K U : Obs E} {s t c a b M ε η δ : ℝ}
    {V W : Submodule ℂ E} {u v : E}


omit [FiniteDimensional ℂ E]

theorem resolve_at (h : ∀ v, B (pencil A a b v) = (b:ℂ) • v) (v : E) :
    Complex.I • B (centered A a v) = (b:ℂ) • (v - B v) := by
  have he := h v
  rw [pencil,add_apply,smul_apply,one_apply_eq_self,smul_apply,map_add,map_smul,map_smul] at he
  rw [smul_sub]
  exact eq_sub_of_add_eq' he

theorem near_signal (hb : ‖B‖ ≤ 1) (hp : 0 < b)
    (h : ∀ v, B (pencil A a b v) = (b:ℂ) • v)
    (hn : ‖v‖ = 1) (hv : ‖centered A a v‖ ≤ b/4) : 3/4 ≤ Cooling.val B v := by
  have he := congrArg norm (resolve_at h v)
  rw [norm_smul,Complex.norm_I,one_mul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hp] at he
  have hd : b*‖v - B v‖ ≤ b/4 := he.symm.trans_le
    ((B.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hb).trans hv))
  have hh : ‖v - B v‖ ≤ 1/4 := by
    exact le_of_mul_le_mul_left (hd.trans_eq (by ring)) hp
  have hl := (Complex.re_le_norm _).trans (norm_inner_le_norm v (v - B v))
  rw [hn,one_mul,inner_sub_right,Complex.sub_re,
    show (⟪v,v⟫_ℂ).re = ‖v‖^2 from (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm,
    hn,one_pow] at hl
  unfold Cooling.val
  linarith

theorem far_signal (hb : ‖B‖ ≤ 1) (hp : 0 < b)
    (h : ∀ v, B (pencil A a b v) = (b:ℂ) • v)
    (hn : ‖v‖ = 1) (hv : ‖centered A c v‖ ≤ b/4)
    (hs : 1/2 ≤ Cooling.val B v) : |c-a| ≤ 9*b/2 := by
  have he := congrArg norm (resolve_at h v)
  rw [norm_smul,Complex.norm_I,one_mul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hp] at he
  have hh : ‖B v‖ ≤ 1 := (B.le_opNorm v).trans (by rw [hn,mul_one]; exact hb)
  have hl := hs.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm v (B v)))
  rw [hn,one_mul] at hl
  have hf : ‖B (centered A a v)‖ ≤ b*2 :=
    he.trans_le (mul_le_mul_of_nonneg_left
      ((norm_sub_le ..).trans (by linarith only [hn,hh])) hp.le)
  have ht : ‖B (centered A c v)‖ ≤ b/4 :=
    (B.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hb).trans hv)
  have hq : B (centered A a v) - B (centered A c v) = ((c-a:ℝ):ℂ) • B v := by
    simp only [centered,sub_apply,smul_apply,one_apply_eq_self,map_sub,map_smul,Complex.ofReal_sub,
      sub_smul,sub_sub_sub_cancel_left]
  have hx := (norm_sub_le (B (centered A a v)) (B (centered A c v))).trans (add_le_add hf ht)
  rw [hq,norm_smul,Complex.norm_real,Real.norm_eq_abs] at hx
  linarith only [hx,mul_le_mul_of_nonneg_left hl (abs_nonneg (c-a))]

end Resolution
end FCI.Flow
