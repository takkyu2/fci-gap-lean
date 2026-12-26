module

public import FCI.MetricHigh
public import FCI.FlatCarry
public import FCI.PhysicalIsland

/-!
# A smooth flat path with the physical and isometric endpoints
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

namespace MetricPath

open Flow Cooling
variable (θ : Twist) (v : Space L H)

theorem same_contact {a b : Deformation} (he : a.angle = b.angle)
    (hm : ∀ k, multiplierValue a k = multiplierValue b k) : mContact a v = mContact b v := by
  have he' : (mRow a : Index L H → ℂ → ℂ) = mRow b := by
    funext i w
    simp only [mRow_decomp,atten_eq,he,hm]
  simp only [mContact,mDensity,he']

variable [NeZero L] [NeZero H]

theorem energy_at {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Cooling.val (hamiltonian L H θ s) v = mContact (path θ hs) v := by
  rw [hamiltonian,assembled_eq θ L H hs]
  exact m_energy _ _

theorem start : Cooling.val (hamiltonian L H θ 0) v = contact θ v := by
  rw [energy_at θ v (Set.left_mem_Icc.mpr zero_le_one)]
  exact same_contact (b := original θ) v rfl fun k => by
    simp [path,original,mix,multiplierValue]

theorem finish : Cooling.val (hamiltonian L H θ 1) v = mContact (isometryData θ) v := by
  rw [energy_at θ v (Set.right_mem_Icc.mpr zero_le_one)]
  exact same_contact v rfl fun k => by simp [path,isometryData,mix,multiplierValue]

def cutoff : ℝ := 1/400
theorem positive : 0 < cutoff := by norm_num [cutoff]

theorem flat :
    ∃ m₀ : ℕ, ∀ (L H : ℕ) [NeZero L] [NeZero H], m₀ ≤ L → m₀ ≤ H →
      ∀ θ, Flat cutoff (hamiltonian L H θ) (velocity L H θ) := by
  obtain ⟨m₀,h⟩ := metric_gap
  refine ⟨m₀,fun L H _ _ hl hh θ => ⟨derivative L H θ,v_cont L H θ,fun s hs => ?_⟩⟩
  rw [hamiltonian,assembled_eq θ L H hs]
  refine ⟨positive,?_,fun w => ?_,fun _ hw => hw,fun w hw => ?_⟩
  · apply ContinuousLinearMap.ext
    intro w
    apply ext_inner_left ℂ
    intro v
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
    exact m_symm (path θ hs) v w
  · change 0 ≤ energy (mOperator L H (path θ hs)) w
    rw [m_energy]
    exact mContact_nonneg ..
  · change 2*cutoff*‖w‖^2 ≤ energy (mOperator L H (path θ hs)) w
    rw [m_energy,show 2*cutoff = 1/200 by norm_num [cutoff]]
    exact h L H hl hh _ _ hw

theorem high_self : star (boundedOp (high L H θ)) = boundedOp (high L H θ) := by
  apply ContinuousLinearMap.ext
  intro w
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  exact high_symm θ u w

theorem contact_kernel :
    mContact (isometryData θ) v = 0 ↔ ∀ z, bx L H (isometryData θ) z v = 0 := by
  let t := isometryData θ
  rw [mContact, mul_eq_zero, or_iff_right (by positivity : (2:ℝ)/π ≠ 0),
    integral_eq_zero_iff_of_nonneg (mDensity_nonneg _ v) (mDensity_integrable _ v)]
  constructor
  · intro hh z
    have he := congrFun (periodic_zero (mDensity_continuous t v)
      (mDensity_periodic t v) hh) z
    simpa [mDensity,bx_apply,t] using he
  · intro h
    exact Filter.Eventually.of_forall fun z => by
      simp only [mDensity,← bx_apply,h,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
      rfl

end MetricPath
end FCI.Box
