module

public import FCI.Orbital
public import FCI.Wronskian

/-!
# Sampling the entire row on the physical finite torus

We work directly with the periodised orbitals. The derivative in a fixed
global gauge contains a multiple of the value. This triangular correction
drops out of the pair and is retained in the one-particle action.
-/

@[expose] public section
noncomputable section
open Matrix Finset Real
open scoped ComplexConjugate
namespace FCI.Box

open _root_.FCI.Frame Fock Jets

variable {L H : ℕ}

def gauge (s : Site) (w : ℂ) := (√frameFloor : ℂ) * parity s *
  Complex.exp (conj (Z s)*w + ((‖Z s‖^2:ℝ):ℂ)/2)

def factor (s : Site) (i : Fin 2) := gauge s 0 / (c i:ℂ)

theorem c_pos (i : Fin 2) : 0 < c i := by
  unfold c
  split <;> apply Real.sqrt_pos_of_pos <;> linarith [weight_range.1,weight_range.2]

theorem c_ne (i : Fin 2) : (c i:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (c_pos i).ne'

theorem factor_ne (s : Site) (i : Fin 2) : factor s i ≠ 0 := by
  apply div_ne_zero _ (c_ne _)
  unfold gauge
  apply mul_ne_zero _ (Complex.exp_ne_zero _)
  apply mul_ne_zero
  · apply Complex.ofReal_ne_zero.mpr
    exact (Real.sqrt_pos_of_pos (by norm_num [frameFloor] : 0 < frameFloor)).ne'
  · rw [parity_pow]
    exact zpow_ne_zero _ (by norm_num)

theorem row_diff (θ : Twist) (p : Orb (Cell L H)) : Differentiable ℂ (row θ p) := by
  unfold row unscaled
  apply Differentiable.const_mul
  apply Differentiable.const_mul
  apply Differentiable.fun_sum
  intro k _
  exact (entire _ _ _).const_mul _

theorem shift_row (θ : Twist) (s : Site) (p : Orb (Cell L H)) (w : ℂ) :
    row θ p (w+Z s) = gauge s w * unscaled θ s p w := by
  unfold row gauge unscaled
  simp only [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [translate_theta, multiplier, chi_phase, chi_add]
  simp only [chi_zero, neg_zero, chi_add]
  ring

theorem unscaled_sample (θ : Twist) (x : Cell L H) (p : Orb (Cell L H)) (i : Fin 2) :
    (scale L H:ℂ)^2 * (∑ k : Cell L H,
      chi θ k (-loc x+loc p.1) * (F (freq θ.1 k.1) (freq θ.2 k.2) : ℂ)⁻¹ *
      (c p.2 : ℂ) * G (freq θ.1 k.1) (freq θ.2 k.2) i p.2) =
      lower L H θ (x,i) p / (c i:ℂ) := by
  rw [eq_div_iff (c_ne i)]
  obtain ⟨y,j⟩ := p
  rw [lower, fold_entry, mul_assoc, sum_mul]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  simp only [fibre, P, scaled, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  ring

theorem unscaled_zero (θ : Twist) (x : Cell L H) (p : Orb (Cell L H)) :
    unscaled θ (loc x) p 0 = lower L H θ (x,0) p / (c 0:ℂ) :=
  unscaled_sample θ x p 0

theorem unscaled_deriv (θ : Twist) (x : Cell L H) (p : Orb (Cell L H)) :
    HasDerivAt (unscaled θ (loc x) p) (lower L H θ (x,1) p / (c 1:ℂ)) 0 := by
  rw [← unscaled_sample]
  unfold unscaled
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro k _
  exact (theta_deriv _ _ _ 0).const_mul _

theorem gauge_deriv (s : Site) : HasDerivAt (gauge s) (conj (Z s)*gauge s 0) 0 := by
  have h := ((((hasDerivAt_id' (0:ℂ)).const_mul (conj (Z s))).add_const
    (((‖Z s‖^2:ℝ):ℂ)/2)).cexp.const_mul ((√frameFloor:ℂ)*parity s))
  unfold gauge
  convert h using 1
  ring

theorem row_zero (θ : Twist) (x : Cell L H) (p : Orb (Cell L H)) :
    row θ p (Z (loc x)) = factor (loc x) 0 * lower L H θ (x,0) p := by
  have h := shift_row θ (loc x) p 0
  rw [zero_add, unscaled_zero] at h
  rw [h, factor]
  ring

theorem row_first (θ : Twist) (x : Cell L H) (p : Orb (Cell L H)) :
    deriv (row θ p) (Z (loc x)) = factor (loc x) 1 * lower L H θ (x,1) p +
      conj (Z (loc x)) * row θ p (Z (loc x)) := by
  have hd := ((row_diff θ p) (0+Z (loc x))).hasDerivAt.comp (0:ℂ)
    ((hasDerivAt_id' (0:ℂ)).add_const (Z (loc x)))
  have h := (gauge_deriv (loc x)).mul (unscaled_deriv θ x p)
  simp only [Function.comp_def, shift_row, zero_add, mul_one] at hd
  have he := hd.unique h
  rw [he, unscaled_zero, row_zero, factor, factor]
  ring

theorem sample_first (θ : Twist) (x : Cell L H) :
    jets (row θ) (Z (loc x)) 0 = factor (loc x) 0 • mode (lower L H θ (x,0)) := by
  simp only [jets, iteratedDeriv_zero, row_zero, mode, smul_sum, mul_smul]

theorem sample_second (θ : Twist) (x : Cell L H) :
    jets (row θ) (Z (loc x)) 1 = factor (loc x) 1 • mode (lower L H θ (x,1)) +
      conj (Z (loc x)) • jets (row θ) (Z (loc x)) 0 := by
  simp only [jets, iteratedDeriv_one, iteratedDeriv_zero, row_first, mode, smul_sum,
    add_smul, mul_smul, sum_add_distrib]

theorem sample_pair (θ : Twist) (x : Cell L H) (ψ : State (Orb (Cell L H))) :
    Jets.pair (row θ) ψ (Z (loc x)) = -(factor (loc x) 0 * factor (loc x) 1) •
      mode (lower L H θ (x,1)) (mode (lower L H θ (x,0)) ψ) := by
  rw [Jets.pair, w₂, sample_second, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, map_add, map_smul, map_smul, square (anti _ _), smul_zero,
    add_zero, sample_first, LinearMap.smul_apply, mode_mode, smul_neg,
    neg_smul, mul_smul, smul_comm, smul_neg]

theorem gauge_norm (s : Site) : ‖gauge s 0‖^2 = frameFloor * exp (‖Z s‖^2) := by
  have hp : ‖(parity s:ℂ)‖ = 1 := by
    unfold parity
    split <;> simp
  have hf : 0 ≤ frameFloor := by norm_num [frameFloor]
  rw [gauge, norm_mul, norm_mul, hp, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sqrt_nonneg _), Complex.norm_exp, mul_zero, zero_add, Complex.div_ofNat_re,
    Complex.ofReal_re, mul_pow, Real.sq_sqrt hf, sq (exp _), ← Real.exp_add, add_halves]

theorem sample_norm (θ : Twist) (x : Cell L H) (ψ : State (Orb (Cell L H))) :
    exp (-2 * ‖Z (loc x)‖^2) * ‖Jets.pair (row θ) ψ (Z (loc x))‖^2 =
    sample (lower L H θ) ψ x := by
  have h0 : ‖(c 0:ℂ)‖^2 = 1-p₁ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (c_pos _)]
    simp [c, Real.sq_sqrt (show 0 ≤ 1-p₁ by linarith [weight_range.2])]
  have h1 : ‖(c 1:ℂ)‖^2 = p₁ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (c_pos _)]
    simp [c, Real.sq_sqrt (show 0 ≤ p₁ by linarith [weight_range.1])]
  rw [sample_pair, norm_smul, norm_neg, norm_mul, factor, factor, norm_div, norm_div,
    mul_pow, mul_pow, div_pow, div_pow, gauge_norm, h0, h1, sample, pairScale]
  rw [show -2 * ‖Z (loc x)‖^2 = -(‖Z (loc x)‖^2+‖Z (loc x)‖^2) by ring, exp_neg, exp_add]
  have hp : 0 < p₁ := by linarith [weight_range.1]
  have hp' : 0 < 1-p₁ := by linarith [weight_range.2]
  have hf : 0 < frameFloor := by norm_num [frameFloor]
  field_simp

end FCI.Box
