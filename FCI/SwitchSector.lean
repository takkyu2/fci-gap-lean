module

public import FCI.LaplaceBlock
public import FCI.Canonical

/-!
# Compressing the resolvent and the measured current to a conserved sector
-/

@[expose] public section
noncomputable section
open Real Finset Module MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Switch
open Cooling Level Flow Flow.Resolution Filtering


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {A B H K U : Obs E} {s t c a b M ε η δ : ℝ}
    {V W : Submodule ℂ E} {u v : E}

variable {α β ω γ ξ : ℝ} {X Y Z P Q : Obs E}

def crop (V : Submodule ℂ E) (A : Obs E) : Obs V :=
  V.orthogonalProjectionOnto.comp (A.comp V.subtypeL)

theorem crop_eq (V : Submodule ℂ E) (A : Obs E) :
    crop V A = LinearMap.toContinuousLinearMap (compress V A.toLinearMap) := rfl

theorem crop_self (h : star H = H) (V : Submodule ℂ E) : star (crop V H) = crop V H := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  exact compress_symm V (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (show IsSelfAdjoint H from h))

theorem crop_apply (V : Submodule ℂ E) (A : Obs E) (x : V) :
    (crop V A x : E) = V.starProjection (A x) := rfl

theorem crop_add (V : Submodule ℂ E) (A B : Obs E) :
    crop V (A+B) = crop V A + crop V B := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  simp only [add_apply,Submodule.coe_add,crop_apply,map_add]

theorem crop_sub (V : Submodule ℂ E) (A B : Obs E) :
    crop V (A-B) = crop V A - crop V B := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  simp only [sub_apply,Submodule.coe_sub,crop_apply,map_sub]

theorem crop_smul (V : Submodule ℂ E) (a : ℂ) (A : Obs E) :
    crop V (a • A) = a • crop V A := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  simp only [smul_apply,Submodule.coe_smul_of_tower,crop_apply,map_smul]

theorem crop_mul (hc : Commute V.starProjection A) (B : Obs E) :
    crop V (A*B) = crop V A * crop V B := by
  have h (v : E) : V.starProjection (A v) = A (V.starProjection v) := DFunLike.congr_fun hc.eq v
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  simp only [mul_apply_eq_comp,crop_apply,h,Submodule.starProjection_eq_self_iff.mpr
    (V.starProjection_apply_mem (B x))]

theorem crop_laplace (h : star H = H) (he : 0 < η) (hc : Commute V.starProjection H)
    (ha : Commute V.starProjection A) :
    crop V (laplace H A η) = laplace (crop V H) (crop V A) η := by
  apply shift_injective (crop_self h V) he
  rw [shift_laplace (crop_self h V) he]
  have heq := congrArg (crop V) (shift_laplace h he A)
  rw [shift_apply,action,crop_add,crop_smul,crop_smul,crop_sub,crop_mul hc,
    crop_mul (laplace_comm h he hc ha)] at heq
  rwa [shift_apply,action]

theorem crop_response (h : star H = H) (he : 0 < η) (hc : Commute V.starProjection H)
    (ha : Commute V.starProjection A) (hb : Commute V.starProjection B)
    (hq : Commute V.starProjection Q) :
    crop V (response H A B Q η) = response (crop V H) (crop V A) (crop V B) (crop V Q) η := by
  have hx := laplace_comm h he hc ha
  have hy := laplace_comm h he hc hb
  have hd := (ha.mul_right hy).sub_right (hy.mul_right ha)
  have hj := (hb.mul_right hx).sub_right (hx.mul_right hb)
  simp only [response,crop_smul,crop_mul (hq.mul_right (hd.sub_right hj)),crop_mul hq,crop_sub,
    crop_mul ha,crop_mul hb,crop_mul hx,crop_mul hy,crop_laplace h he hc ha,crop_laplace h he hc hb]

end FCI.Switch
