module

public import FCI.FourLegs

/-!
# Identifying the cellwise expansion with the global integral
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

namespace MetricPath

variable (t : Deformation) (θ : Twist) (x : Cell L H) (z : ℂ) {s : ℝ}

theorem square_cont : Continuous (square t x) :=
  (Complex.continuous_ofReal.comp (intensity_cont none)).smul
    ((localPair_cont t x).star.mul (localPair_cont t x))

theorem square_inner (v w : Space L H) :
    ⟪v,square t x z w⟫_ℂ =
    (intensity none z:ℂ) * ⟪localPairOp t x z v,localPairOp t x z w⟫_ℂ := by
  rw [square,smul_apply,inner_smul_right,mul_apply_eq_comp,
    ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]

theorem pairing_cell [NeZero L] [NeZero H] (v w : Space L H) :
    pairing t v w (z+Z (loc x)) = ⟪v,square t x z w⟫_ℂ := by
  simp only [square_inner,pairing,pair_global,inner_smul_left,inner_smul_right,← mul_assoc]
  congr 1
  rw [mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,bridge_norm,
    ← Complex.ofReal_mul]
  congr 1
  rw [intensity,intensity,mul_assoc,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
  push_cast
  ring_nf

theorem cells (L H : ℕ) [NeZero L] [NeZero H] :
    boundedOp (mOperator L H t) =
      ∑ x : Cell L H, ∫ z in tile 1 1 0, square t x z := by
  apply ContinuousLinearMap.ext
  intro w
  apply ext_inner_left ℂ
  intro v
  change ⟪v,mOperator L H t w⟫_ℂ = _
  rw [pair_inner,cell_integral (pairing_cont t v w) (pairing_twist t v w),sum_apply,inner_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [ContinuousLinearMap.integral_apply
    ((square_cont t x).continuousOn.integrableOn_compact (compact_tile ..)),
    ← integral_inner (((square_cont t x).clm_apply (continuous_const (y := w))).continuousOn.integrableOn_compact
      (μ := volume) (compact_tile 1 1 0)) v]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => pairing_cell ..)

def block (i : FourLeg) := ∫ z in tile 1 1 0, fourLeg θ x z i
def expand (a : FourLeg → ℂ) := ∑ i, a i • block θ x i
def assembled (L H : ℕ) (θ : Twist) (a : FourLeg → ℂ) := ∑ x : Cell L H, expand θ x a

theorem expand_eq (hs : s ∈ Set.Icc (0:ℝ) 1) :
    expand θ x (b₄ s) = ∫ z in tile 1 1 0, square (path θ hs) x z := by
  simp_rw [square_sum]
  rw [integral_finsetSum]
  · simp only [expand,block,integral_smul]
  intro i _
  exact ((continuous_const (y := b₄ s i)).smul (fourLeg_cont θ x i)).continuousOn.integrableOn_compact (compact_tile ..)

theorem assembled_eq (L H : ℕ) [NeZero L] [NeZero H] (hs : s ∈ Set.Icc (0:ℝ) 1) :
    assembled L H θ (b₄ s) = boundedOp (mOperator L H (path θ hs)) := by
  rw [cells,assembled]
  exact sum_congr rfl fun x _ => expand_eq θ x hs

end MetricPath
end FCI.Box
