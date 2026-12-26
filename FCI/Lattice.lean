module

public import FCI.Frame
import Mathlib.Tactic.LinearCombination

/-!
# Triangular auxiliary coordinates and the cancellation of the Weyl phase

Translations of a full physical cell commute. The sign in (O2) is
essential for the following exact identity.
-/

@[expose] public section
noncomputable section
open Real
open scoped ComplexConjugate
namespace FCI.Frame

theorem g_pos : 0 < g := by unfold g; positivity
theorem a_pos : 0 < a := Real.sqrt_pos_of_pos g_pos
theorem a_sq : a^2 = g := Real.sq_sqrt g_pos.le

theorem g_bounds : 3 < g ∧ g < 37/10 := by
  have h := Real.sq_sqrt (by norm_num : 0 ≤ (3:ℝ))
  have hlo : (173:ℝ)/100 < √3 := by nlinarith [Real.sqrt_nonneg 3]
  have hhi : √3 < 174/100 := by nlinarith
  unfold g
  rw [lt_div_iff₀ (by positivity : 0 < √3), div_lt_iff₀ (by positivity : 0 < √3)]
  constructor <;> linarith [Real.pi_gt_d4, Real.pi_lt_d4]

@[simp] theorem Z_zero : Z 0 = 0 := by apply Complex.ext <;> simp [Z]
theorem Z_add (z w : Site) : Z (z+w) = Z z + Z w := by
  apply Complex.ext <;> simp [Z] <;> ring
@[simp] theorem Z_neg (z : Site) : Z (-z) = -Z z := by
  apply Complex.ext <;> simp [Z]
  ring

theorem Z_injective : Function.Injective Z := by
  intro z w h
  have h2 := congrArg Complex.im h
  have h1 := congrArg Complex.re h
  simp only [Z] at h1 h2
  have h2' : (z.2:ℝ) = w.2 :=
    mul_left_cancel₀ (show a*√3/2 ≠ 0 by have := a_pos; positivity) h2
  rw [h2'] at h1
  have h1' := add_right_cancel (mul_left_cancel₀ a_pos.ne' h1)
  apply Prod.ext
  · exact_mod_cast h1'
  · exact_mod_cast h2'

theorem Z_norm (z : Site) : ‖Z z‖^2 = g * m z := by
  have h : (m z:ℝ) = (z.1:ℝ)^2 + (z.1:ℝ)*z.2 + (z.2:ℝ)^2 := by
    exact_mod_cast m_cast z
  rw [Complex.sq_norm, Complex.normSq_apply, h, ← a_sq]
  unfold Z
  dsimp
  linear_combination (a^2*(z.2:ℝ)^2/4) * Real.sq_sqrt (by norm_num : 0 ≤ (3:ℝ))

theorem cell_area : a^2 * √3 / 2 = π := by
  rw [a_sq, g, div_mul_cancel₀ _ (by positivity : √3 ≠ 0)]
  ring

def wedge (z w : Site) := z.1*w.2-z.2*w.1

theorem symplectic (z w : Site) :
    (conj (Z z) * Z w).im = π * (wedge z w : ℤ) := by
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Z, wedge]
  push_cast
  linear_combination ((z.1:ℝ)*w.2 - (z.2:ℝ)*w.1) * cell_area

theorem decay (z : Site) : Real.exp (-(‖Z z‖^2)/2) = q^(m z) := by
  rw [Z_norm, q, ← Real.exp_nat_mul, g]
  congr 1
  ring

theorem parity_pow (z : Site) : (parity z : ℂ) = (-1:ℂ)^(z.1*z.2) := by
  simp only [neg_one_zpow_eq_ite, Int.even_iff]
  unfold parity
  split <;> simp

theorem parity_add (z w : Site) :
    (parity (z+w):ℂ) = parity z * (parity w : ℂ) * (-1:ℂ)^(wedge z w) := by
  rw [parity_pow, parity_pow, parity_pow]
  have hn : (-1:ℂ) ≠ 0 := by norm_num
  rw [← zpow_add₀ hn, ← zpow_add₀ hn]
  have he : (z+w).1*(z+w).2 =
      z.1*z.2+w.1*w.2+wedge z w + (z.2*w.1+z.2*w.1) := by
    simp [wedge]; ring
  rw [he, zpow_add₀ hn, (show Even (z.2*w.1+z.2*w.1) from ⟨_, rfl⟩).neg_one_zpow,
    mul_one]

theorem phase_norm (x y : ℝ) (z : Site) : ‖phase x y z‖ = 1 := by
  rw [phase, norm_mul, Complex.norm_exp]
  simp [parity]
  split <;> norm_num

theorem phase_add (x y : ℝ) (z w : Site) :
    phase x y (z+w) = phase x y z * phase x y w *
    Complex.exp (((conj (Z z)*Z w).im:ℂ)*Complex.I) := by
  rw [phase, phase, phase, parity_add, symplectic, Complex.ofReal_mul,
    Complex.ofReal_intCast, mul_comm (π:ℂ), mul_assoc _ (π:ℂ) Complex.I, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  have he : (((z+w).1:ℝ)*x+((z+w).2:ℝ)*y) =
      ((z.1:ℝ)*x+(z.2:ℝ)*y) + ((w.1:ℝ)*x+(w.2:ℝ)*y) := by simp; ring
  rw [he, Complex.ofReal_add, neg_add, add_mul, Complex.exp_add]
  ring

end FCI.Frame
