module

public import FCI.MetricCost

/-!
# Preservation of the upper-band vacuum under the choice of metric
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

namespace MetricPath

open Matrix
variable [NeZero L] [NeZero H] (t : Deformation)

def rel (p : Index L H) := (atten t p:ℂ) / (shrink t p:ℂ)
def reorder (L H : ℕ) (t : Deformation) :=
  U L H t * Matrix.diagonal (rel t) * (U L H t)ᴴ

theorem commutes_lower :
    Commute (reorder L H t) (lower L H t) := by
  let D := Matrix.diagonal (rel (L := L) (H := H) t)
  let B := blocks (fibre (L := L) (H := H) t P)
  have he : D * B = B * D := by
    apply Matrix.ext
    rintro ⟨x,i⟩ ⟨y,j⟩
    unfold D B
    rw [diagonal_mul,mul_diagonal]
    by_cases h : x = y
    · subst y
      simp only [blocks,of_apply,ite_true,rel,atten_eq,shrink]
      exact mul_comm ..
    simp [blocks,h]
  let V := U L H t
  change V * D * Vᴴ * (V * B * Vᴴ) = V * B * Vᴴ * (V * D * Vᴴ)
  have hu : Vᴴ * V = 1 := unitary' t
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ V,hu,one_mul]
  rw [← Matrix.mul_assoc D B,he,Matrix.mul_assoc B D]

theorem reweighted (z : ℂ) :
    (fun i : Index L H => row t i z) ᵥ* reorder L H t = (fun i => mRow t i z) := by
  have he : (fun i : Index L H => row t i z) =
      (fun i => (shrink t i:ℂ) * basisRow t i z) ᵥ* (U L H t)ᴴ :=
    funext fun i => row_decomp t i z
  rw [he,reorder,← vecMul_vecMul,← vecMul_vecMul,
    vecMul_vecMul _ (U L H t)ᴴ (U L H t),unitary',vecMul_one]
  funext p
  rw [mRow_decomp,vecMul,dotProduct]
  refine sum_congr rfl fun i _ => ?_
  rw [vecMul_diagonal]
  have hn : (shrink t i:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (damping_pos _).ne'
  dsimp only [rel,packet]
  field_simp

theorem m_upper (z : ℂ) :
    (fun p : Index L H => mRow t p z) ᵥ* (1-lower L H t) = 0 := by
  have ho : (fun p : Index L H => row t p z) ᵥ* (1-lower L H t) = 0 :=
    funext fun p => congrFun (upper_scalar t p) z
  have he := commutes_lower (L := L) (H := H) t
  rw [← reweighted,vecMul_vecMul,Matrix.mul_sub,mul_one,he.eq]
  have hf : reorder L H t - lower L H t * reorder L H t = (1-lower L H t) * reorder L H t :=
    by rw [Matrix.sub_mul,one_mul]
  rw [hf,← vecMul_vecMul,ho,zero_vecMul]

end MetricPath
end FCI.Box
