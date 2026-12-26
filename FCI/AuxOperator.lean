module

public import FCI.Removal

/-!
# The auxiliary operator on the entire two-orbital Fock space
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame

variable {L H : ℕ}

def detectorC (t : Twist) (x : Cell L H) (i : Kind) (z : ℂ) : EndC L H :=
  LinearMap.toContinuousLinearMap (word (eventRows t x i z))

theorem detector_cont (t : Twist) (x : Cell L H) (i : Kind) :
    Continuous (detectorC t x i) :=
  continuous_clm_apply.mpr (hit_cont t x i)

def measured (t : Twist) (x : Cell L H) (i : Kind) (z : ℂ) : EndC L H :=
  (intensity i z : ℂ) • (ContinuousLinearMap.adjoint (detectorC t x i z)).comp (detectorC t x i z)

theorem measured_cont (t : Twist) (x : Cell L H) (i : Kind) :
    Continuous (measured t x i) := by
  have hd := detector_cont t x i
  exact (Complex.continuous_ofReal.comp (intensity_cont i)).smul
    ((ContinuousLinearMap.adjoint.continuous.comp hd).clm_comp hd)

def piece (t : Twist) (x : Cell L H) (i : Kind) : Op (Orb (Cell L H)) :=
  (∫ z in tile 1 1 0, measured t x i z).toLinearMap

def localOp (t : Twist) (x : Cell L H) : Op (Orb (Cell L H)) := ∑ i, piece t x i

def auxOp (L H : ℕ) (t : Twist) : Op (Orb (Cell L H)) := ∑ x, localOp t x

theorem piece_apply (t : Twist) (x : Cell L H) (i : Kind) (v : Space L H) :
    piece t x i v = ∫ z in tile 1 1 0, measured t x i z v :=
  ContinuousLinearMap.integral_apply
    ((measured_cont t x i).continuousOn.integrableOn_compact (compact_tile ..)) _

theorem piece_inner (t : Twist) (x : Cell L H) (i : Kind) (v w : Space L H) :
    ⟪v, piece t x i w⟫_ℂ =
      ∫ z in tile 1 1 0, (intensity i z : ℂ) * ⟪hit t x i z v,hit t x i z w⟫_ℂ := by
  have hi : IntegrableOn (fun z => measured t x i z w) (tile 1 1 0) :=
    ((measured_cont t x i).clm_apply continuous_const).continuousOn.integrableOn_compact
      (compact_tile ..)
  rw [piece_apply,← integral_inner hi v]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [measured,smul_apply,ContinuousLinearMap.comp_apply,
    inner_smul_right,ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem piece_symm (t : Twist) (x : Cell L H) (i : Kind) : (piece t x i).IsSymmetric := by
  intro v w
  rw [← inner_conj_symm,piece_inner,piece_inner,← integral_conj]
  simp only [map_mul,Complex.conj_ofReal,inner_conj_symm]

theorem aux_symm (t : Twist) : (auxOp L H t).IsSymmetric := by
  intro v w
  simp only [auxOp,localOp,LinearMap.sum_apply,sum_inner,inner_sum,piece_symm t _ _ v w]

theorem piece_re (t : Twist) (x : Cell L H) (i : Kind) (v w : Space L H) :
    (⟪v, piece t x i w⟫_ℂ).re =
      ∫ z in tile 1 1 0, intensity i z * (⟪hit t x i z v,hit t x i z w⟫_ℂ).re := by
  have hi : IntegrableOn (fun z => (intensity i z : ℂ) * ⟪hit t x i z v,hit t x i z w⟫_ℂ)
      (tile 1 1 0) := ((Complex.continuous_ofReal.comp (intensity_cont i)).mul
        ((hit_cont t x i v).inner (hit_cont t x i w))).continuousOn.integrableOn_compact
          (compact_tile ..)
  rw [piece_inner]
  exact (integral_re hi).symm.trans (integral_congr_ae
    (Filter.Eventually.of_forall fun z => Complex.re_ofReal_mul ..))

theorem cell_energy (t : Twist) (x : Cell L H) (v : Space L H) :
    energy (localOp t x) v = cellCost t x v := by
  have he (w : Space L H) : (⟪w,w⟫_ℂ).re = ‖w‖^2 :=
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) w).symm
  simp only [energy,localOp,LinearMap.sum_apply,inner_sum,Complex.re_sum,piece_re,he,cellCost]

theorem cell_cont (t : Twist) (x : Cell L H) : Continuous (cellCost t x) := by
  simp_rw [show cellCost t x = energy (localOp t x) from funext (fun v => (cell_energy ..).symm)]
  exact Complex.continuous_re.comp (continuous_id.inner (localOp t x).continuous_of_finiteDimensional)

variable [NeZero L] [NeZero H]

theorem far_cont (t : Twist) (u : Cell L H) (R : ℝ) : Continuous (far t u R) := by
  apply continuous_finsetSum
  intro x _
  by_cases hx : sep u x ≤ R
  · simpa only [hx,ite_true] using (continuous_const : Continuous (fun _ : Space L H => (0:ℝ)))
  · simpa only [hx,ite_false] using cell_cont t x

theorem aux_energy (t : Twist) (v : Space L H) : energy (auxOp L H t) v = aux t v := by
  rw [← cell_aux]
  simp only [energy,auxOp,LinearMap.sum_apply,inner_sum,Complex.re_sum]
  exact sum_congr rfl fun x _ => cell_energy t x v

end FCI.Box
