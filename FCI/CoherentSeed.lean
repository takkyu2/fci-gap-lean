module

public import FCI.RowSpace

/-!
# The coherent kernel in a single cell

The second argument of the exponential is conjugated. Each term
is translated in the first variable with the same phase as the
two physical orbitals.
-/

@[expose] public section
noncomputable section
open Real Metric
open scoped ComplexConjugate
namespace FCI.Frame

def seed (x y : ℝ) (s : Site) (w z : ℂ) :=
  wave x y s z * Complex.exp ((z-Z s)*conj w)

def source (x y : ℝ) (w z : ℂ) := ∑' s, seed x y s w z

theorem seed_abs (x y : ℝ) (s : Site) (w z : ℂ) :
    ‖seed x y s w z‖ = exp ((z*conj w).re) * ‖wave x y s (z-w)‖ := by
  rw [seed,wave,wave,norm_mul,norm_mul,norm_mul,phase_norm,one_mul,one_mul,
    Complex.norm_exp,Complex.norm_exp,Complex.norm_exp,← Real.exp_add,← Real.exp_add]
  congr 1
  simp only [expo,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem seed_deriv (x y : ℝ) (s : Site) (w z : ℂ) :
    HasDerivAt (seed x y s w) (seed x y s w z * conj (Z s + w)) z := by
  have hh : HasDerivAt (wave x y s) (wave x y s z * conj (Z s)) z := by
    have he : part 0 x y s = wave x y s := by funext u; simp [part,orb]
    simpa only [he,orb,ite_true,mul_one,gradient,slope,add_zero] using part_deriv 0 x y s z
  have he := hh.mul ((((hasDerivAt_id' z).sub_const (Z s)).mul_const (conj w)).cexp)
  simp only [seed,map_add]
  convert he using 1 <;> first | rfl | ring

theorem seed_bound (x y : ℝ) (s : Site) (w z : ℂ) :
    ‖seed x y s w z‖ * (1+‖z-w-Z s‖)^2 ≤
      exp ((z*conj w).re) * (rho s * envelope ‖z-w‖) := by
  rw [seed_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (wave_bound ..) (exp_pos _).le

theorem seed_sum (x y : ℝ) (w z : ℂ) :
    Summable fun s => seed x y s w z := by
  apply Summable.of_norm_bounded ((rho_sum.mul_right (envelope ‖z-w‖)).mul_left
    (exp ((z*conj w).re)))
  intro s
  apply le_trans _ (seed_bound x y s w z)
  exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))

theorem source_deriv (x y : ℝ) (w z : ℂ) :
    HasDerivAt (source x y w) (∑' s, seed x y s w z * conj (Z s + w)) z := by
  let R := ‖z‖+1
  have hz : z ∈ ball (0:ℂ) R := by simp [R]
  refine hasDerivAt_tsum_of_isPreconnected
    (((rho_sum.mul_right (envelope (R+‖w‖))).mul_left (exp (R*‖w‖))).mul_left (1+R)) isOpen_ball
    (convex_ball (0:ℂ) R).isPreconnected
    (fun s u _ => seed_deriv x y s w u) ?_ hz (seed_sum x y w z) hz
  intro s u hu
  have h := (mem_ball_zero_iff.mp hu).le
  have hr : 0 ≤ R := (norm_nonneg _).trans h
  have hb : ‖Z s+w‖ ≤ ‖u‖ + ‖u-w-Z s‖ := by
    rw [show u-w-Z s = u-(Z s+w) by abel,norm_sub_rev,add_comm ‖u‖]
    exact norm_le_norm_sub_add (Z s + w) u
  have he : (u * conj w).re ≤ R*‖w‖ := by
    apply (Complex.re_le_norm _).trans
    rw [norm_mul,Complex.norm_conj]
    gcongr
  have hw := (norm_sub_le u w).trans (add_le_add_left h ‖w‖)
  have hh : envelope ‖u-w‖ ≤ envelope (R+‖w‖) := by unfold envelope; gcongr
  have hs : 0 ≤ rho s := (exp_pos _).le
  have hf : 0 ≤ envelope ‖u-w‖ := by unfold envelope; positivity
  rw [norm_mul,Complex.norm_conj]
  calc
    _ ≤ ‖seed x y s w u‖ * ((1+R)*(1+‖u-w-Z s‖)^2) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      nlinarith [norm_nonneg (u-w-Z s),sq_nonneg ‖u-w-Z s‖,mul_nonneg hr
        (sub_nonneg.mpr (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg (u-w-Z s))) (n := 2)))]
    _ = (1+R)*(‖seed x y s w u‖*(1+‖u-w-Z s‖)^2) := mul_left_comm ..
    _ ≤ (1+R)*(exp ((u*conj w).re) * (rho s * envelope ‖u-w‖)) :=
      mul_le_mul_of_nonneg_left (seed_bound ..) (by positivity)
    _ ≤ _ := by gcongr

end FCI.Frame
