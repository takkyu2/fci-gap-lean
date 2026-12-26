module

public import FCI.Bose.Lattice
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Normal convergence at all two-orbital sampling points
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock

open _root_.FCI.Frame
variable {L H : ℕ} {x y : ℝ} {z w u : ℂ} {i j : Site} {α β : Fin 2}

theorem atom_bound (β : Fin 2) (x y : ℝ) (i : Site) {R : ℝ} (h : ‖w‖ ≤ R) :
    ‖atom β x y i w‖ ≤ rho (wide i + point β) * exp (R^2) := by
  rw [atom_norm,rho,← exp_add,exp_le_exp]
  let v := Z (wide i + point β)
  have hv : ‖v‖ ≤ ‖w‖ + ‖w-v‖ := by
    simpa only [sub_sub_cancel,norm_neg] using norm_sub_le w (w-v)
  have hh := pow_le_pow_left₀ (norm_nonneg _) hv 2
  change ‖w‖^2/4-‖w-v‖^2/4 ≤ -‖v‖^2/80+R^2
  nlinarith [sq_nonneg (‖w‖-‖w-v‖),sq_nonneg ‖w‖,sq_nonneg ‖w-v‖,
    pow_le_pow_left₀ (norm_nonneg _) h 2]

theorem atom_sum (β : Fin 2) (x y : ℝ) (w : ℂ) :
    Summable fun i => atom β x y i w :=
  ((rho_sum.comp_injective (locate_inj β)).mul_right (exp (‖w‖^2))).of_norm_bounded
    (fun i => atom_bound β x y i le_rfl)

theorem atom_diff (β : Fin 2) (x y : ℝ) (i : Site) : Differentiable ℂ (atom β x y i) := by
  unfold atom blochTerm gaussian expo
  fun_prop

theorem periodize_diff (β : Fin 2) (x y : ℝ) : Differentiable ℂ (periodize β x y) := by
  intro w
  let R := ‖w‖+1
  have hw : w ∈ Metric.ball (0:ℂ) R := by simp [R]
  have hd : DifferentiableOn ℂ (periodize β x y) (Metric.ball (0:ℂ) R) :=
    Complex.differentiableOn_tsum_of_summable_norm
      ((rho_sum.comp_injective (locate_inj β)).mul_right (exp (R^2)))
      (fun i => (atom_diff β x y i).differentiableOn) Metric.isOpen_ball
      (fun i _ h => atom_bound β x y i (mem_ball_zero_iff.mp h).le)
  exact hd.differentiableAt (Metric.isOpen_ball.mem_nhds hw)

end FCI.Bose
