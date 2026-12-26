module

public import FCI.MotionEnergy

/-!
# The full isometric Hamiltonian remains gapped above all zero sectors
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

namespace Motion

open Matrix
variable [NeZero L] [NeZero H] (θ : Twist) (u v z : ℂ)

open Flow Screen

open MetricPath
def dark (L H : ℕ) (θ : Twist) := LinearMap.ker (iso L H θ).toLinearMap

theorem square_estimate (w : Space L H)
    (h : 1/200 * mContact (isometryData θ) w ≤ ‖mOperator L H (isometryData θ) w‖^2) :
    1/200 * Cooling.val (iso L H θ) w ≤ ‖iso L H θ w‖^2 := by
  have ht : energy (high L H θ) w ≤ ‖high L H θ w‖^2 := by
    rw [high,(lower_proj θ).compl.square]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => (lower_proj θ).compl.nonneg _)
  have hn : 0 ≤ energy (high L H θ) w := (lower_proj θ).compl.nonneg _
  rw [energy_at]
  change _ ≤ ‖mOperator L H (isometryData θ) w + high L H θ w‖^2
  rw [norm_add_sq (𝕜 := ℂ)]
  change _ ≤ _ + 2*(⟪mOperator L H (isometryData θ) w,high L H θ w⟫_ℂ).re + _
  linarith only [cross θ w,ht,hn,h]

theorem uniform_iso_floor :
    ∃ m₀ : ℕ, ∀ (L H : ℕ) [NeZero L] [NeZero H], m₀ ≤ L → m₀ ≤ H →
      ∀ θ, Floor (dark L H θ) cutoff (iso L H θ) := by
  obtain ⟨m,h⟩ := metric_square
  refine ⟨m,fun L H _ _ hl hh θ =>
    ⟨positive,self θ,nonneg θ,fun _ hv => hv,fun v hv => ?_⟩⟩
  rw [show 2*cutoff = (1:ℝ)/200 by norm_num [cutoff]]
  refine Level.gap_of_eigen (to_symm (self θ)) ?_ v hv
  intro a w hw hn
  change iso L H θ w = (a:ℂ) • w at hw
  by_cases ha : a = 0
  · left
    exact LinearMap.mem_ker.mpr (show iso L H θ w = 0 by simp [hw,ha])
  right
  have he : Cooling.val (iso L H θ) w = a*‖w‖^2 := by
    rw [Cooling.val,hw,inner_smul_right,Complex.re_ofReal_mul]
    exact congrArg (a * ·) (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  have hp := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn)
  have ha' := lt_of_le_of_ne (nonneg_of_mul_nonneg_left ((nonneg θ w).trans he.le) hp)
    (Ne.symm ha)
  have hi := square_estimate θ w (h L H hl hh _ w)
  rw [hw,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,he] at hi
  apply le_of_mul_le_mul_right _ (mul_pos ha' hp)
  linarith only [hi]

end Motion
end FCI.Box
