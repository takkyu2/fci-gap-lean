module

public import FCI.MetricShift
public import FCI.FlatSymmetry
public import FCI.TranslateBody

/-!
# Covariance of the exact transport, including winding phases
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

namespace MetricPath

variable [NeZero L] [NeZero H] {t : Deformation} {θ : Twist}
  {u : Cell L H} {T : Op (Index L H)}


open Filtering Flow
theorem covariant (ht : Implements T (shiftCell u) (border t u)) :
    Commute (boundedOp T) (boundedOp (mOperator L H t)) := by
  rw [cells]
  have hu : Function.Surjective T :=
    LinearMap.injective_iff_surjective.mp (⟨T,ht.norm⟩ : Space L H →ₗᵢ[ℂ] Space L H).injective
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro y
  obtain ⟨w,rfl⟩ := hu y
  change ⟪T w,T ((∑ x, ∫ z in tile 1 1 0, square t x z) v)⟫_ℂ = ⟪T w,(∑ x, ∫ z in tile 1 1 0, square t x z) (T v)⟫_ℂ
  rw [ht.inner_eq,sum_apply,sum_apply,inner_sum,inner_sum,eq_comm]
  apply Fintype.sum_equiv (Equiv.addRight u)
  intro x
  have he (x) (w v : Space L H) :
      ⟪w,(∫ z in tile 1 1 0, square t x z) v⟫_ℂ =
      ∫ z in tile 1 1 0, ⟪w,square t x z v⟫_ℂ := by
    rw [ContinuousLinearMap.integral_apply
      ((square_cont t x).continuousOn.integrableOn_compact (compact_tile ..)),
      ← integral_inner (((square_cont t x).clm_apply (continuous_const (y := v))).continuousOn.integrableOn_compact
        (μ := volume) (compact_tile 1 1 0)) w]
  rw [he,he]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  rw [square_inner,square_inner,shift_pair (t := t) ht,shift_pair (t := t) ht,inner_smul_left,
    inner_smul_right,ht.inner_eq,← mul_assoc (conj _),Complex.conj_mul',norm_pow,border_norm]
  simp

theorem change_comm (b : Window cutoff)
    (h : Flat cutoff (hamiltonian L H θ) (velocity L H θ))
    (ht : Implements T (shiftCell u) (border θ u)) :
    Commute (boundedOp T) (change L H θ b) := by
  refine h.symmetry b (fun t hh => ?_) 1
  rw [hamiltonian,assembled_eq _ _ _ hh]
  exact covariant (t := path θ hh) ht

end MetricPath
end FCI.Box
