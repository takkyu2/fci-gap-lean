module

public import FCI.Sample
public import FCI.Degree

/-!
# Twisted translations of jets

The multiplier has the same phase for every allowed momentum. In the
transformation of the first two derivatives the coefficient matrix is
triangular. Thus all lower order corrections drop out of each Wronskian.
-/

@[expose] public section
noncomputable section
open Finset Real
open scoped ComplexConjugate
namespace FCI.Box
open _root_.FCI.Frame Fock Jets

variable {L H : ℕ}

theorem wind_cis {N : ℕ} (θ : ℝ) (k : Fin N) (n : ℤ) :
    cis (freq θ k * ((N:ℤ)*n:ℤ)) = cis (θ*n) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by intro h; have := k.isLt; omega)
  rw [show freq θ k * ((↑N*n:ℤ):ℝ) = 2*π*((k.val:ℤ)*n:ℤ) + θ*n by
    unfold freq; push_cast; field_simp, cis_add, cis_one, one_mul]

def twistFactor (θ : Twist) (L H : ℕ) (j : Site) (w : ℂ) :=
  (parity (turn L H j):ℂ) * conj (cis (θ.1*j.1) * cis (θ.2*j.2)) *
  Complex.exp (conj (Z (turn L H j))*w + ((‖Z (turn L H j)‖^2:ℝ):ℂ)/2)

theorem common_multiplier (θ : Twist) (k : Cell L H) (j : Site) (w : ℂ) :
    multiplier (freq θ.1 k.1) (freq θ.2 k.2) (turn L H j) w =
    twistFactor θ L H j w := by
  rw [multiplier, chi_phase, chi_neg, twistFactor]
  simp only [chi, turn, wind_cis]

theorem twist_norm (θ : Twist) (L H : ℕ) (j : Site) (w : ℂ) :
    ‖twistFactor θ L H j w‖ = exp ((‖w+Z (turn L H j)‖^2-‖w‖^2)/2) := by
  have hp : ‖(parity (turn L H j):ℂ)‖ = 1 := by
    unfold parity
    split <;> simp
  rw [twistFactor, norm_mul, norm_mul, hp, Complex.norm_conj, norm_mul, cis_norm,
    cis_norm, one_mul, one_mul, one_mul, Complex.norm_exp, Complex.add_re,
    Complex.div_ofNat_re, Complex.ofReal_re, Complex.sq_norm (w+_), Complex.normSq_add,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  congr 1
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem twist_deriv (θ : Twist) (L H : ℕ) (j : Site) (w : ℂ) :
    HasDerivAt (twistFactor θ L H j)
      (conj (Z (turn L H j))*twistFactor θ L H j w) w := by
  have h := ((((hasDerivAt_id' w).const_mul (conj (Z (turn L H j)))).add_const
    (((‖Z (turn L H j)‖^2:ℝ):ℂ)/2)).cexp.const_mul
    ((parity (turn L H j):ℂ) * conj (cis (θ.1*j.1)*cis (θ.2*j.2))))
  unfold twistFactor
  convert h using 1
  ring

theorem period_row (θ : Twist) (p : Orb (Cell L H)) (j : Site) (w : ℂ) :
    row θ p (w+Z (turn L H j)) = twistFactor θ L H j w * row θ p w := by
  unfold row unscaled
  simp only [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [translate_theta, common_multiplier]
  ring

theorem period_first (θ : Twist) (p : Orb (Cell L H)) (j : Site) (w : ℂ) :
    deriv (row θ p) (w+Z (turn L H j)) = twistFactor θ L H j w *
      (deriv (row θ p) w + conj (Z (turn L H j))*row θ p w) := by
  have hd := ((row_diff θ p) (w+Z (turn L H j))).hasDerivAt.comp w
    ((hasDerivAt_id' w).add_const (Z (turn L H j)))
  have h := (twist_deriv θ L H j w).mul ((row_diff θ p) w).hasDerivAt
  simp only [Function.comp_def, period_row, mul_one] at hd
  rw [hd.unique h]
  ring

theorem period_second (θ : Twist) (p : Orb (Cell L H)) (j : Site) (w : ℂ) :
    deriv (deriv (row θ p)) (w+Z (turn L H j)) = twistFactor θ L H j w *
      (deriv (deriv (row θ p)) w + 2*conj (Z (turn L H j))*deriv (row θ p) w +
        conj (Z (turn L H j))^2 * row θ p w) := by
  have hh : Differentiable ℂ (deriv (row θ p)) := (row_diff θ p).deriv
  have hd := (hh (w+Z (turn L H j))).hasDerivAt.comp w
    ((hasDerivAt_id' w).add_const (Z (turn L H j)))
  have h := (twist_deriv θ L H j w).mul
    ((hh w).hasDerivAt.add (((row_diff θ p) w).hasDerivAt.const_mul (conj (Z (turn L H j)))))
  simp only [Function.comp_def, period_first, mul_one] at hd
  rw [hd.unique h, Pi.add_apply]
  ring

def modes (L H : ℕ) (θ : Twist) (w : ℂ) : ℕ → Op (Orb (Cell L H)) := jets (row θ) w

theorem shift_zero (L H : ℕ) (θ : Twist) (j : Site) (w : ℂ) :
    modes L H θ (w+Z (turn L H j)) 0 =
      twistFactor θ L H j w • modes L H θ w 0 := by
  simp only [modes, jets, iteratedDeriv_zero, period_row, mode, smul_sum, mul_smul]

theorem shift_one (L H : ℕ) (θ : Twist) (j : Site) (w : ℂ) :
    modes L H θ (w+Z (turn L H j)) 1 = twistFactor θ L H j w •
      (modes L H θ w 1 + conj (Z (turn L H j)) • modes L H θ w 0) := by
  simp only [modes, jets, iteratedDeriv_zero, iteratedDeriv_one, period_first, mode,
    smul_sum, mul_smul, add_smul, sum_add_distrib, smul_add]

theorem shift_two (L H : ℕ) (θ : Twist) (j : Site) (w : ℂ) :
    modes L H θ (w+Z (turn L H j)) 2 = twistFactor θ L H j w •
      (modes L H θ w 2 + (2*conj (Z (turn L H j))) • modes L H θ w 1 +
       conj (Z (turn L H j))^2 • modes L H θ w 0) := by
  simp only [modes, jets, show (2:ℕ) = 1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_zero,
    period_second, mode, smul_sum, mul_smul, add_smul, sum_add_distrib, smul_add]

end FCI.Box
