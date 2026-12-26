module

public import FCI.Slater
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable

/-!
# A nonzero section for the one-flux subcell

The horizontal period is split into N equal pieces. The vertical
period is unchanged, so the area of a subcell is 3π.
-/

@[expose] public section
noncomputable section
open Real
open scoped ComplexConjugate
namespace FCI.Box
open _root_.FCI.Frame

def stepX (H : ℕ) := 3*a/H
def slope (L H : ℕ) := offset L H (0,1) / (stepX H:ℂ)

theorem theta_large {τ : ℂ} (h : 1 ≤ τ.im) : jacobiTheta₂ 0 τ ≠ 0 := by
  rw [← jacobiTheta_eq_jacobiTheta₂]
  have hx : exp (-π * τ.im) < 1/3 := by
    rw [neg_mul,exp_neg,inv_eq_one_div]
    apply one_div_lt_one_div_of_lt (by norm_num)
    nlinarith [Real.add_one_le_exp (π*τ.im),pi_gt_three]
  have he := norm_jacobiTheta_sub_one_le (τ := τ) (by linarith)
  intro h0
  rw [h0,zero_sub,norm_neg,norm_one,div_mul_eq_mul_div,
    le_div_iff₀ (by linarith : 0 < 1 - exp (-π * τ.im))] at he
  linarith

variable (L H : ℕ) [NeZero H]

theorem stepX_pos : 0 < stepX H := by
  have := a_pos
  have := Nat.pos_of_ne_zero (NeZero.ne H)
  unfold stepX
  positivity

omit [NeZero H] in
theorem vertical_im : (offset L H (0,1)).im = height H := by
  simp [offset,Z,turn,height]

theorem subcell_area : stepX H * (offset L H (0,1)).im = 3*π := by
  rw [vertical_im,stepX,height,← cell_area]
  have hp : (H:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne H
  field_simp

theorem first_subcell {N : ℕ} (hm : L*H = 3*N) :
    offset L H (1,0) = ((N:ℂ)*stepX H) := by
  have he : (L:ℝ)*H = 3*N := by exact_mod_cast hm
  have hp : (H:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne H
  apply Complex.ext
  · simp [offset,Z,turn,stepX]
    field_simp
    linear_combination a * he
  · simp [offset,Z,turn]

theorem slope_im : (slope L H).im = √3 * (H:ℝ)^2 / 6 := by
  rw [slope, Complex.div_ofReal_im,vertical_im,stepX,height]
  have hp : (H:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne H
  have ha := a_pos.ne'
  field_simp
  norm_num

theorem slope_pos : 0 < (slope L H).im := by
  rw [slope_im]
  have := Nat.pos_of_ne_zero (NeZero.ne H)
  positivity

theorem theta_base : jacobiTheta₂ 0 (slope L H) ≠ 0 := by
  have hl : (3:ℝ)/2 < √3 := by nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (3:ℝ)), sqrt_nonneg 3]
  by_cases hh : 2 ≤ H
  · apply theta_large
    rw [slope_im]
    have he : 2 ≤ (H:ℝ) := by exact_mod_cast hh
    have hsq : 4 ≤ (H:ℝ)^2 := by nlinarith
    nlinarith
  have ho : H = 1 := by have := NeZero.ne H; omega
  subst H
  have hi := slope_im L 1
  have hr : (slope L 1).re = 1/6 := by
    rw [slope, Complex.div_ofReal_re]
    simp [offset,turn,Z,stepX]
    have := a_pos.ne'
    field_simp
    norm_num
  have hb : 1 ≤ (-1/slope L 1).im := by
    rw [Complex.div_im,Complex.normSq_apply,hr,hi]
    norm_num
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (3:ℝ))]
  have hn : slope L 1 ≠ 0 := fun h => (slope_pos L 1).ne' (by rw [h];rfl)
  rw [jacobiTheta₂_functional_equation,zero_div]
  exact mul_ne_zero (mul_ne_zero (div_ne_zero one_ne_zero
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hn))))
    (Complex.exp_ne_zero _)) (theta_large hb)

def seed (z : ℂ) := Complex.exp (z^2/6) * jacobiTheta₂ (z/(stepX H:ℂ)) (slope L H)

theorem seed_zero : seed L H 0 ≠ 0 := by
  unfold seed
  rw [zero_div]
  exact mul_ne_zero (Complex.exp_ne_zero _) (theta_base L H)

theorem seed_diff : Differentiable ℂ (seed L H) := by
  have ht : Differentiable ℂ (fun z => jacobiTheta₂ z (slope L H)) :=
    fun z => differentiableAt_jacobiTheta₂_fst z (slope_pos L H)
  exact ((differentiable_id.pow 2).div_const 6).cexp.mul
    (ht.comp (differentiable_id.div_const (stepX H:ℂ)))


theorem exponent_eq (d z : ℂ) : exponent d z = conj d*z + conj d*d/2 := by
  rw [exponent,Complex.conj_mul',Complex.ofReal_pow]

theorem seed_horizontal (z : ℂ) (n : ℕ) :
    seed L H (z+(n:ℂ)*stepX H) =
      Complex.exp (exponent ((n:ℂ)*stepX H) z/3) * seed L H z := by
  have hp := Complex.ofReal_ne_zero.mpr (stepX_pos H).ne'
  have hx (i : ℕ) :
      jacobiTheta₂ (z/(stepX H:ℂ)+i) (slope L H) =
        jacobiTheta₂ (z/(stepX H:ℂ)) (slope L H) := by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.cast_succ,← add_assoc,jacobiTheta₂_add_left,ih]
  rw [seed,seed,add_div,mul_div_cancel_right₀ _ hp,hx,← mul_assoc,← Complex.exp_add,
    exponent_eq,map_mul,map_natCast,Complex.conj_ofReal]
  congr 2
  ring

theorem seed_vertical (z : ℂ) :
    seed L H (z+offset L H (0,1)) =
      Complex.exp (exponent (offset L H (0,1)) z/3) * seed L H z := by
  let d := offset L H (0,1)
  have hp := Complex.ofReal_ne_zero.mpr (stepX_pos H).ne'
  have he : (stepX H:ℂ)*(d-conj d) = 6*π*Complex.I := by
    rw [Complex.sub_conj]
    push_cast
    have he : (stepX H:ℂ)*(d.im:ℂ) = 3*π := by exact_mod_cast subcell_area L H
    linear_combination 2*Complex.I*he
  rw [seed,seed,add_div,← slope,jacobiTheta₂_add_left',← mul_assoc,← mul_assoc,
    ← Complex.exp_add,← Complex.exp_add,exponent_eq,slope]
  congr 2
  change (z+d)^2/6 + -↑π * Complex.I * (d/↑(stepX H)+2*(z/↑(stepX H))) =
    (conj d*z+conj d*d/2)/3 + z^2/6
  field_simp
  linear_combination 6*(2*z+d) * he

end FCI.Box
