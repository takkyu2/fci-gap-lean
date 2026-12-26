module

public import FCI.Bose.Interpolation
public import FCI.Images

/-!
# The reproducing kernel at arbitrary points of the rectangular lattice cell
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock

open _root_.FCI.Frame
variable {L H : ℕ} {x y : ℝ} {z w u : ℂ} {i j : Site} {α β : Fin 2}

def coherentSeed (x y : ℝ) (i : Site) (w z : ℂ) :=
  blochTerm x y i z * Complex.exp ((z-pos i) * conj w / 2)

def source (x y : ℝ) (w z : ℂ) := ∑' i, coherentSeed x y i w z

theorem coherentSeed_norm (x y : ℝ) (i : Site) (w z : ℂ) :
    ‖coherentSeed x y i w z‖ = exp ((‖z‖^2 + ‖w‖^2 - ‖z-w-pos i‖^2)/4) := by
  rw [coherentSeed,blochTerm,norm_mul,norm_mul,phase_norm,one_mul,gaussian_norm,Complex.norm_exp,
    ← exp_add]
  congr 1
  simp only [Complex.div_ofNat_re,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  ring

theorem coherentSeed_bound (x y : ℝ) (i : Site) (w : ℂ) {R : ℝ} (h : ‖z‖ ≤ R) :
    ‖coherentSeed x y i w z‖ ≤ rho (wide i) * exp (R^2 + ‖w‖^2) := by
  rw [coherentSeed_norm,rho,← exp_add,exp_le_exp]
  have hv : ‖pos i‖ ≤ (‖z‖ + ‖w‖) + ‖z-w-pos i‖ := by
    refine le_trans ?_ (add_le_add_left (norm_sub_le z w) ‖z-w-pos i‖)
    simpa only [sub_sub_cancel] using norm_sub_le (z-w) (z-w-pos i)
  change (‖z‖^2 + ‖w‖^2 - ‖z-w-pos i‖^2)/4 ≤ -‖pos i‖^2/80 + (R^2 + ‖w‖^2)
  nlinarith [sq_nonneg (‖z‖-‖w‖),sq_nonneg (‖z‖+‖w‖-‖z-w-pos i‖),
    sq_nonneg ‖z-w-pos i‖,pow_le_pow_left₀ (norm_nonneg _) h 2,
    pow_le_pow_left₀ (norm_nonneg _) hv 2]

theorem coherentSeed_sum (x y : ℝ) (w z : ℂ) : Summable fun i => coherentSeed x y i w z :=
  ((rho_sum.comp_injective wide_inj).mul_right (exp (‖z‖^2 + ‖w‖^2))).of_norm_bounded
    (fun i => coherentSeed_bound x y i w le_rfl)

theorem source_diff (x y : ℝ) (w : ℂ) : Differentiable ℂ (source x y w) := by
  intro z
  let R := ‖z‖+1
  have hz : z ∈ Metric.ball (0:ℂ) R := by simp [R]
  have he (i : Site) : Differentiable ℂ (coherentSeed x y i w) := by
    unfold coherentSeed blochTerm gaussian expo
    fun_prop
  have hd : DifferentiableOn ℂ (source x y w) (Metric.ball (0:ℂ) R) :=
    Complex.differentiableOn_tsum_of_summable_norm
      ((rho_sum.comp_injective wide_inj).mul_right (exp (R^2 + ‖w‖^2)))
      (fun i => (he i).differentiableOn) Metric.isOpen_ball
      (fun i _ h => coherentSeed_bound x y i w (mem_ball_zero_iff.mp h).le)
  exact hd.differentiableAt (Metric.isOpen_ball.mem_nhds hz)

end FCI.Bose
