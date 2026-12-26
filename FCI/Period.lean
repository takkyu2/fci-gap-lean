module

public import FCI.Lattice
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# The first two Bargmann orbitals periodised over a single cell

The same majorant bounds either orbital and, with one extra factor on a
compact ball, its derivative. All estimates are independent of the twists.
-/

@[expose] public section
noncomputable section
open Real Metric
open scoped ComplexConjugate
namespace FCI.Frame

def rho (z : Site) := Real.exp (-‖Z z‖^2/80)

theorem rho_sum : Summable rho := by
  let d := exp (-1/80)
  let t := fun i : ℤ => d^i.natAbs
  have hd : 0 < d := exp_pos _
  have h : HasSum (fun i : ℕ => t i) (1-d)⁻¹ := by
    simpa [t] using hasSum_geometric_of_lt_one hd.le
      (show d < 1 from exp_lt_one_iff.mpr (by norm_num))
  have h' : HasSum (fun i : ℕ => t (-↑i)) (1-d)⁻¹ := by simpa [t] using h
  have s := (HasSum.of_nat_of_neg (f := t) h h').summable
  have ht : 0 ≤ t := fun _ => pow_nonneg hd.le _
  apply (s.mul_of_nonneg s ht ht).of_nonneg_of_le (fun z => (exp_pos _).le)
  intro z
  have hu : (z.1.natAbs:ℤ)+z.2.natAbs ≤ 3*(m z:ℤ) := by
    obtain ⟨hx,hy⟩ := coordinate z
    have hs (n : ℤ) : n ≤ n^2 := by
      rcases le_or_gt n 0 with h|h
      · exact h.trans (sq_nonneg _)
      · have : 1 ≤ n := by omega
        nlinarith
    nlinarith [hs z.1.natAbs, hs z.2.natAbs, Int.natCast_nonneg (m z)]
  have hr : (z.1.natAbs:ℝ)+z.2.natAbs ≤ 3*(m z:ℝ) := by exact_mod_cast hu
  change Real.exp (-‖Z z‖^2/80) ≤ d^z.1.natAbs * d^z.2.natAbs
  rw [Z_norm, ← pow_add, show d = Real.exp (-1/80) from rfl, ← Real.exp_nat_mul, Real.exp_le_exp]
  push_cast
  linarith [mul_le_mul_of_nonneg_right g_bounds.1.le (Nat.cast_nonneg (α := ℝ) (m z))]

theorem coeff_bound (j : Fin 2) (u : ℂ) :
    ‖orb j u‖ ≤ 1+‖u‖ ∧ ‖slope j‖ ≤ 1 := by
  by_cases h : j = 0 <;> simp [orb,slope,h, norm_nonneg]

theorem part_deriv (j : Fin 2) (x y : ℝ) (z : Site) (w : ℂ) :
    HasDerivAt (part j x y z) (gradient j x y z w) w := by
  have a : HasDerivAt (fun w => orb j (w-Z z)) (slope j) w := by
    by_cases h : j = 0
    · simpa [orb, slope, h] using (hasDerivAt_const (𝕜 := ℂ) w (1:ℂ))
    · simpa [orb, slope, h] using (hasDerivAt_id' w).sub_const (Z z)
  have b : HasDerivAt (expo (Z z)) (conj (Z z)) w := by
    unfold expo
    simpa only [mul_one] using! (((hasDerivAt_id' w).const_mul (conj (Z z))).sub_const
      (((‖Z z‖^2:ℝ):ℂ)/2))
  have e : gradient j x y z w =
      phase x y z * (Complex.exp (expo (Z z) w) * conj (Z z)) * orb j (w-Z z)
      + phase x y z * Complex.exp (expo (Z z) w) * slope j := by
    unfold gradient wave
    ring
  rw [e]
  exact ((b.cexp.const_mul (phase x y z)).mul a)

theorem wave_abs (x y : ℝ) (z : Site) (w : ℂ) :
    ‖wave x y z w‖ = exp (‖w‖^2/2 - ‖w-Z z‖^2/2) := by
  rw [wave, norm_mul, phase_norm, one_mul, Complex.norm_exp]
  congr 1
  rw [expo, Complex.sub_re, Complex.div_ofNat_re, Complex.ofReal_re, mul_comm,
    Complex.sq_norm (w-Z z), Complex.normSq_sub, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq]
  ring

def envelope (R : ℝ) := 8 * exp (21/40 * R^2)

theorem wave_bound (x y : ℝ) (z : Site) (w : ℂ) :
    ‖wave x y z w‖ * (1+‖w-Z z‖)^2 ≤ rho z * envelope ‖w‖ := by
  have hp : (1+‖w-Z z‖)^2 ≤ 8 * exp (‖w-Z z‖^2/4) := by
    nlinarith [sq_nonneg (‖w-Z z‖-1), Real.add_one_le_exp (‖w-Z z‖^2/4)]
  apply (mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans
  rw [wave_abs, rho, envelope, mul_left_comm _ 8, mul_left_comm _ 8, ← Real.exp_add,
    ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  have hz := norm_le_norm_sub_add (Z z) w
  rw [norm_sub_rev] at hz
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hz 2, sq_nonneg (‖w-Z z‖-‖w‖),
    sq_nonneg ‖w-Z z‖]

theorem part_bound (j : Fin 2) (x y : ℝ) (z : Site) (w : ℂ) :
    ‖part j x y z w‖ ≤ rho z * envelope ‖w‖ := by
  rw [part, norm_mul]
  apply le_trans _ (wave_bound x y z w)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  nlinarith [(coeff_bound j (w-Z z)).1, norm_nonneg (w-Z z), sq_nonneg ‖w-Z z‖]

theorem gradient_bound (j : Fin 2) (x y : ℝ) (z : Site) (w : ℂ) :
    ‖gradient j x y z w‖ ≤ (1+‖w‖)*(rho z * envelope ‖w‖) := by
  have ht := coeff_bound j (w-Z z)
  have hz := norm_le_norm_sub_add (Z z) w
  rw [norm_sub_rev] at hz
  have h : ‖conj (Z z) * orb j (w-Z z) + slope j‖ ≤ (1+‖w‖)*(1+‖w-Z z‖)^2 := by
    apply (norm_add_le _ _).trans
    rw [norm_mul, Complex.norm_conj]
    have h1 := mul_le_mul hz ht.1 (norm_nonneg _) (by positivity)
    nlinarith [ht.2, mul_nonneg (norm_nonneg w) (sq_nonneg ‖w-Z z‖),
      mul_nonneg (norm_nonneg w) (norm_nonneg (w-Z z)), norm_nonneg (w-Z z)]
  rw [gradient, norm_mul]
  apply (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (wave_bound x y z w) (by positivity)

theorem part_sum (j : Fin 2) (x y : ℝ) (w : ℂ) :
    Summable fun z => part j x y z w :=
  Summable.of_norm_bounded (rho_sum.mul_right _) (fun z => part_bound j x y z w)

theorem gradient_sum (j : Fin 2) (x y : ℝ) (w : ℂ) :
    Summable fun z => gradient j x y z w :=
  Summable.of_norm_bounded ((rho_sum.mul_right _).mul_left _) (fun z => gradient_bound j x y z w)

theorem theta_bound (j : Fin 2) (x y : ℝ) (w : ℂ) :
    ‖theta j x y w‖ ≤ (∑' z, rho z) * envelope ‖w‖ :=
  (part_sum j x y w).hasSum.norm_le_of_bounded (rho_sum.hasSum.mul_right _)
    (fun z => part_bound j x y z w)

theorem theta_deriv (j : Fin 2) (x y : ℝ) (w : ℂ) :
    HasDerivAt (theta j x y) (∑' z, gradient j x y z w) w := by
  let R := ‖w‖+1
  have hw : w ∈ ball (0:ℂ) R := by simp [R]
  refine hasDerivAt_tsum_of_isPreconnected
    ((rho_sum.mul_right (envelope R)).mul_left (1+R)) isOpen_ball
    (convex_ball (0:ℂ) R).isPreconnected
    (fun z u _ => part_deriv j x y z u) ?_ hw (part_sum j x y w) hw
  intro z u hu
  have h := (mem_ball_zero_iff.mp hu).le
  apply (gradient_bound j x y z u).trans
  have he : envelope ‖u‖ ≤ envelope R := by
    unfold envelope
    gcongr
  have hr : 0 ≤ rho z := (exp_pos _).le
  have hh : 0 ≤ envelope ‖u‖ := by unfold envelope; positivity
  gcongr

theorem entire (j : Fin 2) (x y : ℝ) : Differentiable ℂ (theta j x y) :=
  fun w => (theta_deriv j x y w).differentiableAt

end FCI.Frame
