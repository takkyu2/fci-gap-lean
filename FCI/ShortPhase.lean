module

public import FCI.SlideTaylor

/-!
# Displacement of a normalized magnetic phase
-/

@[expose] public section
noncomputable section
open Real
open scoped ComplexConjugate
namespace FCI.Box
open _root_.FCI.Frame

theorem exp_drift {z : ℂ} (hz : z.re ≤ 0) : ‖Complex.exp z-1‖ ≤ 2*‖z‖ := by
  rcases le_total ‖z‖ 1 with h|h
  · exact Complex.norm_exp_sub_one_le h
  have he := norm_sub_le (Complex.exp z) 1
  rw [Complex.norm_exp,norm_one] at he
  linarith only [he,h,exp_le_one_iff.mpr hz]

theorem skew_bound (x y : ℂ) : ‖skew x y‖ ≤ 2*‖x‖*‖y‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,RCLike.norm_conj,RCLike.norm_conj]
  ring_nf
  exact le_rfl

theorem lattice_upper (z : Site) : ‖Z z‖ ≤ 2*((z.1.natAbs:ℝ)+z.2.natAbs) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [Z_norm]
  have he : (m z:ℝ) = (z.1:ℝ)^2+(z.1:ℝ)*z.2+(z.2:ℝ)^2 := by exact_mod_cast m_cast z
  have h₁ : (z.1:ℝ)^2 = (z.1.natAbs:ℝ)^2 := by
    rw [Nat.cast_natAbs,Int.cast_abs,sq_abs]
  have h₂ : (z.2:ℝ)^2 = (z.2.natAbs:ℝ)^2 := by
    rw [Nat.cast_natAbs,Int.cast_abs,sq_abs]
  have h₃ := le_abs_self ((z.1:ℝ)*z.2)
  rw [abs_mul,← Int.cast_abs,← Int.cast_abs,← Nat.cast_natAbs,← Nat.cast_natAbs] at h₃
  linarith only [he,h₁,h₂,h₃,mul_le_mul_of_nonneg_right
    (g_bounds.2.le.trans (by norm_num : (37:ℝ)/10 ≤ 4)) (Nat.cast_nonneg (α := ℝ) (m z)),
    show 0 ≤ (z.1.natAbs:ℝ)*z.2.natAbs by positivity]

variable {L H : ℕ}

theorem anchor_bound (x : Cell L H) : ‖Z (loc x)‖ ≤ 2*((L:ℝ)+H) := by
  refine (lattice_upper _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  simp only [loc,Int.natAbs_natCast]
  exact add_le_add (by exact_mod_cast x.1.isLt.le) (by exact_mod_cast x.2.isLt.le)

theorem translation_eq (x : Cell L H) (u : ℂ) :
    translationFactor x u = Complex.exp (skew (Z (loc x)) u - (‖u‖:ℂ)^2/2) := by
  simp only [translationFactor,shiftAmp,mul_zero,zero_add,← Complex.exp_add,Complex.ofReal_pow,
    sub_eq_add_neg]

theorem translation_real (x u : ℂ) :
    (skew x u - (‖u‖:ℂ)^2/2).re ≤ 0 := by
  rw [skew_eq,Complex.sub_re,Complex.div_ofNat_re,← Complex.ofReal_pow,Complex.ofReal_re]
  simp [Complex.mul_re]
  positivity

theorem translation_norm (x : Cell L H) (u : ℂ) : ‖translationFactor x u‖ ≤ 1 := by
  rw [translation_eq,Complex.norm_exp]
  exact exp_le_one_iff.mpr (translation_real ..)

theorem translation_error (x : Cell L H) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖translationFactor x u-1‖ ≤ (8*((L:ℝ)+H)+1)*‖u‖ := by
  rw [translation_eq]
  refine (exp_drift (translation_real ..)).trans ((mul_le_mul_of_nonneg_left
    (norm_sub_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
  rw [norm_div,norm_pow,Complex.norm_real,norm_norm]
  norm_num
  linarith only [skew_bound (Z (loc x)) u,
    mul_le_mul_of_nonneg_right (anchor_bound x) (norm_nonneg u),
    mul_le_mul_of_nonneg_left hu (norm_nonneg u)]

end FCI.Box
