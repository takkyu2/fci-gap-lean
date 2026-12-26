module

public import FCI.MetricDensity

/-!
# The pair integral in a global gauge

The mixed matrix element is needed for normal ordering. Its definition
via cells is identical to a single integral over the sheared torus.
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets

abbrev Index (L H : ℕ) := Orb (Cell L H)
abbrev Endom (L H : ℕ) := Op (Index L H)

variable {L H : ℕ}

def bx (L H : ℕ) (t : Deformation) (z : ℂ) : Endom L H :=
  (mModes L H t z 0).comp (mModes L H t z 1)

theorem bx_apply (t : Deformation) (z : ℂ) (v : Space L H) : bx L H t z v = Jets.pair (mRow t) v z :=
  rfl

theorem bx_diff (t : Deformation) (v : Space L H) :
    Differentiable ℂ (fun z => bx L H t z v) := pair_diff (mRow_diff t) v

theorem bx_shift (t : Deformation) (v : Space L H) (z : ℂ) (j : Site) :
    bx L H t (z+periods L H j) v = twistFactor t L H j z ^ 2 • bx L H t z v :=
  m_pair t v j z

theorem bx_mode (t : Deformation) (z : ℂ) (f : Index L H → ℂ) (v : Space L H) :
    bx L H t z (mode f v) = mode f (bx L H t z v) := by
  change mode _ (mode _ (mode f v)) = mode f (mode _ (mode _ v))
  rw [mode_mode _ f,map_neg,mode_mode _ f,neg_neg]

def pairing (t : Deformation) (v w : Space L H) (z : ℂ) :=
  (intensity none z:ℂ) * ⟪bx L H t z v, bx L H t z w⟫_ℂ

theorem pairing_cont (t : Deformation) (v w : Space L H) : Continuous (pairing t v w) :=
  (Complex.continuous_ofReal.comp (intensity_cont none)).mul
    ((bx_diff t v).continuous.inner (bx_diff t w).continuous)

theorem pairing_twist (t : Deformation) (v w : Space L H) (z : ℂ) (j : Site) :
    pairing t v w (z+periods L H j) = pairing t v w z := by
  simp only [pairing,bx_shift,inner_smul_left,inner_smul_right,← mul_assoc]
  congr 1
  rw [mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,twist_norm,
    ← Complex.ofReal_mul,periods_pos]
  congr 1
  rw [intensity,intensity,mul_assoc,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
  push_cast
  ring_nf

def mMeasure (L H : ℕ) (t : Deformation) (z : ℂ) : EndC L H :=
  let D := LinearMap.toContinuousLinearMap (bx L H t z)
  (intensity none z:ℂ) • (ContinuousLinearMap.adjoint D).comp D

theorem mMeasure_cont (L H : ℕ) (t : Deformation) : Continuous (mMeasure L H t) := by
  have hd : Continuous (fun z => LinearMap.toContinuousLinearMap (bx L H t z)) :=
    continuous_clm_apply.mpr fun v => (bx_diff t v).continuous
  exact (Complex.continuous_ofReal.comp (intensity_cont none)).smul
    ((ContinuousLinearMap.adjoint.continuous.comp hd).clm_comp hd)

def mOperator (L H : ℕ) (t : Deformation) : Endom L H :=
  (∫ z in tile L H 0, mMeasure L H t z).toLinearMap

theorem pair_inner (t : Deformation) (v w : Space L H) :
    ⟪v,mOperator L H t w⟫_ℂ = ∫ z in tile L H 0, pairing t v w z := by
  have hi := ((mMeasure_cont L H t).clm_apply (continuous_const (y := w))).continuousOn.integrableOn_compact
    (μ := volume) (compact_tile L H 0)
  rw [mOperator,ContinuousLinearMap.coe_coe,ContinuousLinearMap.integral_apply
    ((mMeasure_cont L H t).continuousOn.integrableOn_compact (compact_tile ..)),← integral_inner hi v]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [mMeasure,smul_apply,ContinuousLinearMap.comp_apply,
    inner_smul_right,ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem m_symm (t : Deformation) : (mOperator L H t).IsSymmetric := by
  intro v w
  rw [← inner_conj_symm,pair_inner,pair_inner,← integral_conj]
  simp only [pairing,map_mul,Complex.conj_ofReal,inner_conj_symm]

theorem m_energy (t : Deformation) (v : Space L H) :
    energy (mOperator L H t) v = mContact t v := by
  rw [energy,pair_inner,mContact,← integral_const_mul]
  refine (integral_re ((pairing_cont t v v).continuousOn.integrableOn_compact (compact_tile ..))).symm.trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  change (pairing t v v z).re = (2/π)*mDensity t v z
  rw [pairing,Complex.re_ofReal_mul,← show ‖bx L H t z v‖^2 = (⟪bx L H t z v,bx L H t z v⟫_ℂ).re from
    InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _]
  rw [intensity,mul_assoc]
  rfl

variable [NeZero L] [NeZero H]

theorem pairing_shift (t : Twist) (x : Cell L H) (v w : Space L H) (z : ℂ) :
    pairing (original t) v w (z+Z (loc x)) =
      (intensity none z:ℂ) * ⟪hit t x none z v,hit t x none z w⟫_ℂ := by
  simp only [pairing,bx_apply,show mRow (L := L) (H := H) (original t) = row t by rfl,hit_global,inner_smul_left,inner_smul_right,← mul_assoc]
  congr 1
  rw [mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,bridge_norm,
    ← Complex.ofReal_mul]
  congr 1
  rw [intensity,intensity,mul_assoc,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
  push_cast
  ring_nf

theorem original_inner (t : Twist) (v w : Space L H) :
    ⟪v,pairOp L H t w⟫_ℂ = ∫ z in tile L H 0, pairing (original t) v w z := by
  rw [cell_integral (pairing_cont (original t) v w) (pairing_twist (original t) v w)]
  simp only [pairOp,LinearMap.sum_apply,inner_sum,piece_inner,pairing_shift]

theorem mOperator_original (t : Twist) :
    mOperator L H (original t) = pairOp L H t := by
  apply LinearMap.ext
  intro w
  apply ext_inner_left ℂ
  intro v
  rw [pair_inner,original_inner]

end FCI.Box
