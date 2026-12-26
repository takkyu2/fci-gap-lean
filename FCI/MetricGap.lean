module

public import FCI.DoubleCells
public import FCI.MinimalLevel

/-!
# A common gap for all admissible one-body inner products
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets

variable {L H : ℕ}

variable [NeZero L] [NeZero H] (t : Deformation) (v : Space L H)

theorem masked_le (hl : 130 ≤ L) (hh : 130 ≤ H) (x : ℂ) :
    localPair t v x ≤ mContact t v := by
  rw [localPair_eq t v hl hh,mContact]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold pairWeight; positivity)
  apply integral_mono ((maskDensity_cont t v hl hh x).continuousOn.integrableOn_compact
    (compact_tile ..)) (mDensity_integrable t v)
  intro y
  exact mul_le_of_le_one_left (mDensity_nonneg t v _) (wrapped_le hl hh _)

theorem near_le_double (hl : 130 ≤ L) (hh : 130 ≤ H) :
    nearDouble t v ≤ doublePair t v := by
  rw [near_cells t v hl hh,double_cells,← cell_integral (nearAt_cont t v hl hh) (nearAt_move t v),
    ← cell_integral (afterPair_cont t v) (afterPair_move t v)]
  apply mul_le_mul_of_nonneg_left _ (by unfold pairWeight; positivity)
  apply integral_mono
    ((nearAt_cont t v hl hh).continuousOn.integrableOn_compact (compact_tile ..))
    ((afterPair_cont t v).continuousOn.integrableOn_compact (compact_tile ..))
  intro x
  exact masked_le t _ hl hh x

theorem metric_square :
    ∃ m₀ : ℕ, ∀ (L H : ℕ) [NeZero L] [NeZero H], m₀ ≤ L → m₀ ≤ H →
      ∀ t : Deformation, ∀ v : Space L H, 1/200 * mContact t v ≤ ‖mOperator L H t v‖^2 := by
  obtain ⟨m,h⟩ := cross_paid
  refine ⟨max 130 m,fun L H _ _ hl hh t v => ?_⟩
  linarith only [h L H (le_of_max_le_right hl) (le_of_max_le_right hh) t v, near_lower t v,
    near_le_double t v (le_of_max_le_left hl) (le_of_max_le_left hh)]

theorem metric_gap :
    ∃ m₀ : ℕ, ∀ (L H : ℕ) [NeZero L] [NeZero H], m₀ ≤ L → m₀ ≤ H →
      ∀ t : Deformation, ∀ v ∈ (LinearMap.ker (mOperator L H t))ᗮ, 1/200 * ‖v‖^2 ≤ mContact t v := by
  obtain ⟨m,h⟩ := metric_square
  refine ⟨m,fun L H _ _ hl hh t v hv => ?_⟩
  rw [← m_energy]
  refine Level.gap_of_eigen (m_symm t) ?_ v hv
  intro a w hw hn
  by_cases ha : a = 0
  · exact Or.inl (LinearMap.mem_ker.mpr (by simp [hw,ha]))
  right
  have he : mContact t w = a*‖w‖^2 := by
    rw [← m_energy,energy,hw,inner_smul_right,Complex.re_ofReal_mul]
    exact congrArg (a * ·) (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  have hp := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn)
  have ha' := lt_of_le_of_ne (nonneg_of_mul_nonneg_left ((mContact_nonneg t w).trans he.le) hp)
    (Ne.symm ha)
  have hi := h L H hl hh t w
  rw [hw,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,he] at hi
  apply le_of_mul_le_mul_right _ (mul_pos ha' hp)
  linarith only [hi]

end FCI.Box
