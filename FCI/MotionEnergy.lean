module

public import FCI.MotionIso

/-!
# Positive cross term and the precise zero sectors of the moving Hamiltonian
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
variable (w : Space L H)

theorem cross :
    0 ≤ (⟪mOperator L H (isometryData θ) w,high L H θ w⟫_ℂ).re := by
  let t := isometryData θ
  rw [m_symm,pair_inner]
  refine le_trans ?_ (integral_re ((pairing_cont t w (high L H θ w)).continuousOn.integrableOn_compact
    (μ := volume) (compact_tile L H 0))).le
  apply integral_nonneg
  intro z
  have he : bx L H t z (high L H θ w) = high L H θ (bx L H t z w) := global_comm t w z
  change 0 ≤ (pairing t w (high L H θ w) z).re
  rw [pairing,he,Complex.re_ofReal_mul]
  exact mul_nonneg (intensity_nn ..) ((lower_proj θ).compl.nonneg _)

theorem self : star (iso L H θ) = iso L H θ := by
  rw [iso,star_add,high_self]
  congr 1
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  exact m_symm (isometryData θ) y x

omit [NeZero L] [NeZero H] in
theorem energy_at : Cooling.val (iso L H θ) w =
    mContact (isometryData θ) w + energy (high L H θ) w := by
  rw [iso,Cooling.val,add_apply,inner_add_right,Complex.add_re,← m_energy]
  rfl

theorem nonneg : 0 ≤ Cooling.val (iso L H θ) w := by
  rw [energy_at]
  exact add_nonneg (mContact_nonneg ..) ((lower_proj θ).compl.nonneg _)

theorem kernel_iff {n : ℕ} (hw : Sector n w) :
    iso L H θ w = 0 ↔ IsoZero θ n w := by
  constructor
  · intro hh
    have he := energy_at θ w
    rw [Cooling.val,hh,inner_zero_right,Complex.zero_re] at he
    have h₁ := mContact_nonneg (isometryData θ) w
    have h₂ : 0 ≤ energy (high L H θ) w := (lower_proj θ).compl.nonneg w
    refine ⟨hw,low_iff.mpr (show energy (high L H θ) w = 0 from by linarith only [he,h₁,h₂]),
      (contact_kernel θ w).mp (by linarith only [he,h₁,h₂])⟩
  · intro hh
    have h₀ : high L H θ w = 0 := dΓ_mul_zero (lower_proj θ).compl.idem hh.low
    change mOperator L H (isometryData θ) w + high L H θ w = 0
    rw [h₀,add_zero]
    apply ext_inner_left ℂ
    intro x
    simp only [pair_inner,pairing,hh.pair,inner_zero_right,mul_zero,integral_zero]

end Motion
end FCI.Box
