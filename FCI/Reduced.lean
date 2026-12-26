module

public import FCI.Current

/-!
# The inverse on the complement of a degenerate ground sector

The inverse on excited states is constructed without separating eigenvectors
inside the triplet. All inverses used here have a checked determinant.
-/

@[expose] public section
noncomputable section
open Matrix
namespace FCI.Berry
open Box

variable {U : Type*} [Fintype U]

structure Kernel (H P : Matrix U U ℂ) : Prop where
  adj : Hᴴ = H
  symm : Pᴴ = P
  idem : P * P = P
  fixed : ∀ v, P *ᵥ v = v ↔ H *ᵥ v = 0

variable [DecidableEq U]

namespace Kernel
variable {H P : Matrix U U ℂ} (h : Kernel H P)
include h

omit [DecidableEq U] in
theorem kill : H * P = 0 := by
  apply mulVec_injective
  funext v
  rw [← mulVec_mulVec,zero_mulVec,← h.fixed,mulVec_mulVec,h.idem]

omit [DecidableEq U] in
theorem kill' : P * H = 0 := by
  have he := congrArg Matrix.conjTranspose h.kill
  rwa [conjTranspose_mul,h.symm,h.adj,conjTranspose_zero] at he

theorem nonsingular : IsUnit (H+P).det := by
  rw [← isUnit_iff_isUnit_det,← mulVec_injective_iff_isUnit]
  intro a b ha
  have he : (H+P) *ᵥ (a-b) = 0 := by rw [mulVec_sub,ha,sub_self]
  have hp : P *ᵥ (a-b) = 0 := by
    have hh := congrArg P.mulVec he
    rwa [mulVec_mulVec,Matrix.mul_add,h.kill',h.idem,zero_add,mulVec_zero] at hh
  rw [add_mulVec,hp,add_zero,← h.fixed,hp] at he
  exact sub_eq_zero.mp he.symm

theorem inv_proj : (H+P)⁻¹ * P = P := by
  calc
    _ = (H+P)⁻¹ * ((H+P)*P) := by rw [Matrix.add_mul,h.kill,h.idem,zero_add]
    _ = P := by rw [← Matrix.mul_assoc,nonsing_inv_mul _ h.nonsingular,Matrix.one_mul]

theorem proj_inv : P * (H+P)⁻¹ = P := by
  have he := congrArg Matrix.conjTranspose h.inv_proj
  rwa [conjTranspose_mul,conjTranspose_nonsing_inv,conjTranspose_add,h.symm,h.adj] at he

theorem reduced_adj : (reduced H P)ᴴ = reduced H P := by
  rw [reduced,conjTranspose_sub,conjTranspose_nonsing_inv,conjTranspose_add,h.symm,h.adj]

theorem reduced_proj : reduced H P * P = 0 := by
  rw [reduced,Matrix.sub_mul,h.inv_proj,h.idem,sub_self]

theorem proj_reduced : P * reduced H P = 0 := by
  rw [reduced,Matrix.mul_sub,h.proj_inv,h.idem,sub_self]

theorem H_reduced : H * reduced H P = 1-P := by
  have he := Matrix.mul_nonsing_inv _ h.nonsingular
  rw [Matrix.add_mul,h.proj_inv] at he
  rw [reduced,Matrix.mul_sub,h.kill,sub_zero,eq_sub_iff_add_eq,he]

theorem reduced_H : reduced H P * H = 1-P := by
  have he := congrArg Matrix.conjTranspose h.H_reduced
  rwa [conjTranspose_mul,h.reduced_adj,h.adj,conjTranspose_sub,conjTranspose_one,h.symm] at he

end Kernel

end FCI.Berry

namespace FCI.Box
open Berry

theorem GroundTriple.kernel {L H N : ℕ} {K : Twist → Module.End ℂ (Space L H)}
    {P : Family L H} {δ : ℝ} (hg : GroundTriple N K P δ)
    (t : Twist) : Kernel (matrixOf (K t)) (P t) := by
  obtain ⟨_,_,hp,hi,hv,_,_,⟨ha,_⟩,_⟩ := hg.2 t
  refine ⟨matrixOf_adj ?_,hp,hi,fun v => ?_⟩
  · exact LinearMap.IsSymmetric.adjoint_eq ha
  · have he := hv (WithLp.toLp 2 v)
    rw [← show ⇑(WithLp.toLp 2 v : Space L H) = v from rfl,matrixOf_apply]
    exact he.trans ⟨fun h => by rw [h]; rfl,fun h => PiLp.ext (congrFun h)⟩

end FCI.Box
