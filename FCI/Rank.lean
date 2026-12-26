module

public import FCI.Period
public import FCI.HalfZero
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Vanishing of the one-cell Wronskian

At every half lattice point the two columns pick up the same multiplier
under reflection. The resulting odd entire function must vanish everywhere.
Differentiating once gives the missing rank-one identity.
-/

@[expose] public section
noncomputable section
open Matrix Real
open scoped ComplexConjugate
namespace FCI.Frame

theorem re_correction (u v : ℂ) :
    (↑((conj u*v).im) : ℂ)*Complex.I + conj v*u = ↑((u*conj v).re) := by
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

theorem translate_expo (u v w : ℂ) :
    (↑((conj u*v).im) : ℂ)*Complex.I + expo (u+v) (w+u) =
    conj u*w + ((‖u‖^2:ℝ):ℂ)/2 + expo v w := by
  unfold expo
  rw [Complex.sq_norm (u+v), Complex.normSq_add, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, map_add]
  push_cast
  linear_combination re_correction u v + Complex.conj_mul' u

def multiplier (x y : ℝ) (s : Site) (w : ℂ) :=
  phase x y s * Complex.exp (conj (Z s)*w + ((‖Z s‖^2:ℝ):ℂ)/2)

theorem translate_part (j : Fin 2) (x y : ℝ) (s z : Site) (w : ℂ) :
    part j x y (s+z) (w+Z s) = multiplier x y s w * part j x y z w := by
  unfold part wave multiplier
  rw [phase_add, Z_add, show w+Z s-(Z s+Z z) = w-Z z by ring, mul_assoc _ (Complex.exp _) (Complex.exp _),
    ← Complex.exp_add, translate_expo, Complex.exp_add]
  ring

theorem translate_theta (j : Fin 2) (x y : ℝ) (s : Site) (w : ℂ) :
    theta j x y (w+Z s) = multiplier x y s w * theta j x y w := by
  unfold theta
  rw [← (Equiv.addLeft s).tsum_eq, ← tsum_mul_left]
  apply tsum_congr
  exact fun z => translate_part j x y s z w

def cross (x y : ℝ) (w : ℂ) :=
  theta 0 x y w * theta 1 x y (-w) - theta 1 x y w * theta 0 x y (-w)

theorem cross_half (x y : ℝ) (s : Site) : cross x y (Z s/2) = 0 := by
  have h (j : Fin 2) := translate_theta j x y s (-(Z s/2))
  simp only [show -(Z s/2)+Z s = Z s/2 by ring] at h
  rw [cross, h 0, h 1]
  ring

theorem cross_zero (x y : ℝ) : ∀ w, cross x y w = 0 := by
  let K := ∑' z, rho z
  have he : Differentiable ℂ (cross x y) := by
    unfold cross
    have hd (j : Fin 2) := entire j x y
    exact ((hd 0).mul ((hd 1).comp differentiable_id.neg)).sub
      ((hd 1).mul ((hd 0).comp differentiable_id.neg))
  have hp : 0 ≤ K := tsum_nonneg fun _ => (exp_pos _).le
  apply half_zero he (C := 128*K^2+1) (by positivity) _ (cross_half x y)
  intro w
  have aux (i j : Fin 2) :
      ‖theta i x y w * theta j x y (-w)‖ ≤ 64*K^2 * exp (21/20 * ‖w‖^2) := by
    rw [norm_mul]
    have hj := theta_bound j x y (-w)
    rw [norm_neg] at hj
    apply (mul_le_mul (theta_bound i x y w) hj (norm_nonneg _)
      (by change 0 ≤ K * envelope ‖w‖; unfold envelope; positivity)).trans_eq
    unfold envelope
    rw [show (21:ℝ)/20 * ‖w‖^2 = 21/40*‖w‖^2+21/40*‖w‖^2 by ring, Real.exp_add]
    unfold K
    ring
  rw [cross]
  apply (norm_sub_le _ _).trans
  linarith [aux 0 1, aux 1 0, Real.exp_pos (21/20 * ‖w‖^2)]

theorem G_det (x y : ℝ) : (G x y).det = 0 := by
  have h (j : Fin 2) : HasDerivAt (theta j x y) (G x y 1 j) 0 := theta_deriv j x y 0
  have hneg (j : Fin 2) :
      HasDerivAt (fun w => theta j x y (-w)) (-(G x y 1 j)) (0:ℂ) := by
    have d : HasDerivAt (theta j x y) (G x y 1 j) (-(0:ℂ)) := by rw [neg_zero]; exact h j
    simpa only [mul_neg_one, Function.comp_def] using! d.comp 0 (hasDerivAt_id' (0:ℂ)).neg
  have hz : HasDerivAt (cross x y) 0 0 := by
    rw [show cross x y = fun _ => 0 from funext (cross_zero x y)]
    exact hasDerivAt_const _ _
  have hu := ((h 0).mul (hneg 1) |>.sub ((h 1).mul (hneg 0))).unique hz
  simp only [neg_zero] at hu
  rw [Matrix.det_fin_two]
  change theta 0 x y 0 * G x y 1 1 - theta 1 x y 0 * G x y 1 0 = 0
  linear_combination (-1/2:ℂ) * hu

end FCI.Frame
