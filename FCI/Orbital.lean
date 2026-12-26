module

public import FCI.Parent

/-!
# The derivative-orbital occupation bound in every twist

Discrete Fourier cancellation removes the six nearest neighbours as well
as the small nonconstant shells. A fixed Gaussian majorant controls every
remaining winding simultaneously.
-/

@[expose] public section
noncomputable section
open Matrix Finset Real
open scoped ComplexConjugate
namespace FCI.Box

open _root_.FCI.Frame Fock

variable {L H : ℕ}

theorem fold_entry (θ : Twist) (A : ℝ → ℝ → Two) (x y : Cell L H) (i j : Fin 2) :
    fold L H θ A (x,i) (y,j) = (scale L H : ℂ)^2 *
      ∑ k : Cell L H, chi θ k (-loc x+loc y) * fibre θ A k i j := by
  have aux (k : Cell L H) (l : Fin 2) :
      (U L H θ * blocks (fibre (L := L) (H := H) θ A)) (x,i) (k,l) =
        scale L H * chi θ k (-loc x) * fibre θ A k i l := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_eq_single k]
    · simp [U, blocks, ite_mul]
    · intro t _ ht
      simp [blocks, ht]
    · simp
  rw [fold, Matrix.mul_apply, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_eq_single j]
  · rw [aux, Matrix.conjTranspose_apply, ← starRingEnd_apply]
    simp only [U, Matrix.of_apply, ite_true, map_mul, Complex.conj_ofReal, ← chi_neg,
      neg_neg, chi_add]
    ring
  · intro t _ ht
    simp [U, Ne.symm ht]
  · simp

theorem lower_diagonal (θ : Twist) (x : Cell L H) (i : Fin 2) :
    lower L H θ (x,i) (x,i) =
      (scale L H : ℂ)^2 * ∑ k : Cell L H, fibre θ P k i i := by
  rw [lower, fold_entry]
  simp

theorem bound_one (x y : ℝ) :
    frameFloor * (P x y 1 1).re ≤ p₁ * (G x y 1 1).re := by
  have h0 : 0 ≤ (P x y 1 1).re := by
    rw [← (P_proj x y).weight_diag, Complex.ofReal_re]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have he : (F x y:ℂ) * P x y 1 1 = (p₁:ℂ)*G x y 1 1 := by
    rw [P, Matrix.smul_apply, smul_eq_mul, mul_inv_cancel_left₀
      (Complex.ofReal_ne_zero.mpr (positive x y).ne'), scaled, Matrix.of_apply]
    have h1 : (c 1:ℂ)^2 = ↑p₁ := by
      rw [← Complex.ofReal_pow]
      simp [c, Real.sq_sqrt (show 0 ≤ p₁ by linarith [weight_range.1])]
    rw [← h1]
    ring
  have hr := congrArg Complex.re he
  rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hr
  exact (mul_le_mul_of_nonneg_right (uniform x y).1.le h0).trans_eq hr

theorem jet_one (z : Site) : jet 1 1 (Z z) = ↑(1-g*m z:ℝ) := by
  simp [jet, orb, FCI.Frame.slope, Complex.conj_mul', ← Complex.ofReal_pow, Z_norm, sub_eq_add_neg, add_comm]

theorem winding_bound {z : Site} (hm : 7 ≤ m z) (x y : ℝ) :
    ‖overlap x y 1 1 z‖ ≤ 5 * major z := by
  have hm' : (7:ℝ) ≤ m z := by exact_mod_cast hm
  have hl := mul_le_mul_of_nonneg_right g_bounds.1.le (Nat.cast_nonneg (α := ℝ) (m z))
  have hu := mul_le_mul_of_nonneg_right g_bounds.2.le (Nat.cast_nonneg (α := ℝ) (m z))
  have he : |1-g*m z| ≤ 5 * |1-(m z:ℝ)| := by
    rw [abs_of_nonpos (by linarith : 1-g*m z ≤ 0), abs_of_nonpos (by linarith : 1-(m z:ℝ) ≤ 0)]
    linarith
  rw [overlap, norm_mul, norm_mul, phase_norm, one_mul, jet_one, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos q_pos _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (tail_bound hm) (by norm_num : (0:ℝ) ≤ 5))
  rw [← mul_assoc, mul_comm]
  exact mul_le_mul_of_nonneg_right he (pow_pos q_pos _).le

def atOne (θ : Twist) (k : Cell L H) := overlap (freq θ.1 k.1) (freq θ.2 k.2) 1 1

variable [NeZero L] [NeZero H]

theorem one_alias (θ : Twist) (hL : 3 ≤ L) (hH : 3 ≤ H) (z : Site) :
    ‖(∑ k : Cell L H, atOne θ k z) - (if z = 0 then (L:ℂ)*H else 0)‖ ≤
      ((L:ℝ)*H*5)*major z := by
  have hmn := major_nonneg z
  rcases le_or_gt 7 (m z) with hm|hm
  · have hn : z ≠ 0 := by intro ht; subst z; norm_num [m] at hm
    rw [ite_eq_right hn, sub_zero]
    apply (norm_sum_le _ _).trans
    have hh := sum_le_sum (s := (univ : Finset (Cell L H))) (fun k _ =>
      show ‖atOne θ k z‖ ≤ 5 * major z from winding_bound hm _ _)
    simp only [sum_const, card_univ, nsmul_eq_mul, Cell, Fintype.card_prod, Fintype.card_fin,
      Nat.cast_mul] at hh
    exact hh.trans_eq (by ring)
  have aux (n : ℤ) (h : 3*(n.natAbs:ℤ)^2 ≤ 4*(m z:ℤ)) : n.natAbs ≤ 2 := by
    have : (m z:ℤ) ≤ 6 := by omega
    have : (n.natAbs:ℤ) < 3 := by nlinarith
    omega
  have hx := aux z.1 (coordinate z).1
  have hy := aux z.2 (coordinate z).2
  have he := chi_sum (L := L) (H := H) θ (-z) (by simp; omega) (by simp; omega)
  simp only [atOne, overlap, chi_phase, ← sum_mul, ← mul_sum, he]
  by_cases hz : z = 0
  · subst z
    simp [parity, m, jet, orb, FCI.Frame.slope]
    positivity
  · simp [hz]
    positivity

theorem sum_G (θ : Twist) (hL : 3 ≤ L) (hH : 3 ≤ H) :
    ∑ k : Cell L H, (fibre θ G k 1 1).re ≤ L*(H:ℝ)*(1+1/100) := by
  have ha : HasSum (fun z : Site => ∑ k : Cell L H, atOne θ k z)
      (∑ k : Cell L H, fibre θ G k 1 1) :=
    hasSum_sum (f := fun k => atOne θ k) (fun k _ => overlap_sum _ _ _ _)
  have hu := (ha.sub (hasSum_ite_eq (0:Site) ((L:ℂ)*H))).norm_le_of_bounded
    (major_sum.mul_left ((L:ℝ)*H*5)) (one_alias θ hL hH)
  have hi := (Complex.re_le_norm _).trans hu
  rw [Complex.sub_re, Complex.re_sum] at hi
  have he : ((L:ℂ)*H).re = (L:ℝ)*H := by norm_cast
  rw [he] at hi
  have hs : 5 * (6*q^7 * (15/2 * (15/2))) ≤ 1/100 := by
    linarith [pow_le_pow_left₀ q_pos.le q_bounds.2.le 7]
  linarith [mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ L*(H:ℝ))]

theorem lower_row (θ : Twist) (hL : 3 ≤ L) (hH : 3 ≤ H) (x : Cell L H) :
    weight (lower L H θ (x,1)) ≤ p₁ / frameFloor * (1+1/100) := by
  have hs := sum_le_sum (s := univ) (fun k _ =>
    show frameFloor * (fibre θ P (k : Cell L H) 1 1).re ≤
      p₁ * (fibre θ G k 1 1).re from bound_one _ _)
  rw [← mul_sum, ← mul_sum] at hs
  have ht := hs.trans (mul_le_mul_of_nonneg_left (sum_G θ hL hH)
    (by linarith [weight_range.1] : 0 ≤ p₁))
  have h := (lower_proj (L := L) (H := H) θ).weight_diag (x,1)
  rw [lower_diagonal, ← Complex.ofReal_pow] at h
  have h' := congrArg Complex.re h
  rw [Complex.ofReal_re, Complex.re_ofReal_mul, Complex.re_sum] at h'
  have he : scale L H ^ 2 * (L*(H:ℝ)) = 1 := by
    apply Complex.ofReal_injective
    push_cast
    exact scale_sq
  rw [h', div_mul_eq_mul_div, le_div_iff₀ (by norm_num [frameFloor] : 0 < frameFloor)]
  linarith [mul_le_mul_of_nonneg_left ht (sq_nonneg (scale L H)),
    congrArg (fun t => t*p₁) he]

theorem cap (θ : Twist) (hL : 3 ≤ L) (hH : 3 ≤ H) (x : Cell L H)
    {ψ : State (Orb (Cell L H))} (hu : energy (dΓ (1-lower L H θ)) ψ = 0) :
    ‖ann (x,1) ψ‖^2 ≤ 29/100 * ‖ψ‖^2 :=
  physical_cap (lower_proj θ) hu x (lower_row θ hL hH x)

end FCI.Box
