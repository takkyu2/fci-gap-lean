module

public import FCI.Bose.Spin.Neutral
public import FCI.Compression

/-!
# The doublet trace and complex scalar compression
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Cooling
variable {L H : ℕ} (V : Submodule ℂ (Space L H)) (A : EndC L H)

def mean2 : ℂ :=
  (2:ℂ)⁻¹ * LinearMap.trace ℂ (Space L H) (V.starProjection * A).toLinearMap

def centeredPart : EndC L H :=
  V.starProjection * A * V.starProjection - mean2 V A • V.starProjection

theorem mean2_sum :
    mean2 V A = (2:ℂ)⁻¹ * ∑ i : Fin (finrank ℂ V),
      ⟪((stdOrthonormalBasis ℂ V) i).val,A ((stdOrthonormalBasis ℂ V) i).val⟫_ℂ := by
  have he : LinearMap.trace ℂ (Space L H) (V.starProjection*A).toLinearMap =
      LinearMap.trace ℂ V (Mesh.readout V A) :=
    LinearMap.trace_comp_comm' (V.orthogonalProjectionOnto.toLinearMap.comp A.toLinearMap) V.subtype
  let b := stdOrthonormalBasis ℂ V
  rw [mean2,he,LinearMap.trace_eq_matrix_trace ℂ b.toBasis,Matrix.trace]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis]
  exact (b.repr_apply_apply _ _).trans (Mesh.readout_inner (b i) (b i) A)

theorem mean2_re : (mean2 V A).re = Net.pairMean V A := by
  rw [mean2_sum,Net.pairMean,smul_apply,sum_apply,smul_eq_mul,
    show (2:ℂ)⁻¹ = (((2:ℝ)⁻¹):ℂ) by norm_num,← Complex.ofReal_inv,Complex.re_ofReal_mul,Complex.re_sum]
  rfl

theorem centeredPart_smul (c : ℂ) : centeredPart V (c • A) = c • centeredPart V A := by
  have he : mean2 V (c • A) = c*mean2 V A := by
    rw [mean2_sum,mean2_sum]
    simp only [smul_apply,inner_smul_right,← mul_sum]
    ring
  rw [centeredPart,centeredPart,he,mul_smul_comm,smul_mul_assoc,mul_smul,smul_sub]

theorem centeredPart_form (v : Space L H) :
    Cooling.val (centeredPart V A) v = Net.offsetMean V (V.starProjection v) A := by
  have he : ⟪v,V.starProjection v⟫_ℂ = (‖V.starProjection v‖^2:ℝ) := by
    have hh := V.inner_starProjection_left_eq_right v (V.starProjection v)
    rw [Submodule.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem v)] at hh
    rw [← hh,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
    rfl
  rw [centeredPart,val_sub,Cooling.val,Cooling.val,mul_apply_eq_comp,mul_apply_eq_comp,
    ← V.inner_starProjection_left_eq_right,smul_apply,inner_smul_right,he,Complex.mul_re,
    Complex.ofReal_im,mul_zero,sub_zero,Complex.ofReal_re,mean2_re,mul_comm (Net.pairMean V A)]
  rfl


end FCI.Bose.Spin
