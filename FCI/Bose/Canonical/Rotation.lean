module

public import FCI.Bose.Canonical.QuadNorm
public import FCI.Bose.Canonical.RadialPair

/-!
# Jacobian and integrability for the two relative displacements
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Twist} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

def kernel4 (t : Twist) (v : Full L H K) (a b : ℂ) :=
  bell (21/76) a * gauss (10/19) (shape t v a) b

variable (t : Twist) (v : Full L H K)

theorem kernel4_cont : Continuous (Function.uncurry (kernel4 t v)) :=
  ((bell_cont _).comp continuous_fst).mul
    (((bell_cont _).comp continuous_snd).mul ((shape_cont t v).norm.pow 2))

theorem kernel4_nn (a b : ℂ) : 0 ≤ kernel4 t v a b :=
  mul_nonneg (bell_pos ..).le (mul_nonneg (bell_pos ..).le (sq_nonneg _))

theorem half_shear (f : ℂ → ℝ) (a : ℂ) :
    ∫ u, f (-a-2*u) = 1/4 * ∫ b, f b := by
  have h := Measure.integral_comp_smul (volume : Measure ℂ) (fun z => f (-a-z)) 2
  rw [integral_sub_left_eq_self,Complex.finrank_real_complex,smul_eq_mul] at h
  simpa only [Complex.real_smul,Complex.ofReal_ofNat,show |((2:ℝ)^2)⁻¹| = 1/4 by norm_num] using h

theorem rotate {f : ℂ → ℂ → ℝ} (hi : Integrable
    (Function.uncurry (fun u a => f a (-a-2*u))) (volume.prod volume)) :
    ∫ u, ∫ s, f (-(s+u)) (s-u) = 1/4 * ∫ a, ∫ b, f a b := by
  have he (u : ℂ) : ∫ s, f (-(s+u)) (s-u) = ∫ a, f a (-a-2*u) := by
    rw [← integral_sub_left_eq_self (fun a => f a (-a-2*u)) volume (-u)]
    congr 1
    funext s
    ring_nf
  simp_rw [he]
  rw [integral_integral_swap hi]
  simp only [half_shear,integral_const_mul]

variable [NeZero L] [NeZero H]

theorem bell_kernel4 (s u : ℂ) :
    bell (1/38) (-(s+u)) * bell (1/38) (s-u) * quadMean t v u s =
      weight * kernel4 t v (-(s+u)) (s-u) := by
  rw [quadMean_relative,kernel4,gauss,show (21/76:ℝ) = 1/38 + 1/4 by norm_num,
    show (10/19:ℝ) = 1/38 + 1/2 by norm_num]
  simp only [bell,neg_add,add_mul,exp_add]
  ring

theorem kernel4_bound : ∃ C : ℝ, ∀ a b,
    ‖kernel4 t v a b‖ ≤ bell (1/38) a * bell (1/38) b * C := by
  obtain ⟨C,hC,h⟩ := quadMean_bound t v
  refine ⟨C/weight,fun a b => ?_⟩
  have hh := bell_kernel4 t v ((-a+b)/2) ((-a-b)/2)
  rw [show -((-a+b)/2+(-a-b)/2) = a by ring,show (-a+b)/2-(-a-b)/2=b by ring] at hh
  rw [Real.norm_eq_abs,abs_of_nonneg (kernel4_nn ..),← mul_div_assoc,le_div_iff₀ weight_pos,
    mul_comm _ weight,← hh]
  exact mul_le_mul_of_nonneg_left (h _ _) (mul_nonneg (bell_pos ..).le (bell_pos ..).le)

end FCI.Bose.Canonical
