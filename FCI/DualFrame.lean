module

public import FCI.MatrixDiff

/-!
# Gram inverse, dual frame, and orthogonal projection

The frame need not be isometric in the physical metric.
-/

@[expose] public section
noncomputable section
open scoped ContDiff ComplexOrder
open Matrix
namespace FCI.Berry
open Box

variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]

def dual (Y : Twist → Matrix U V ℂ) (t : Twist) : Matrix V U ℂ :=
  ((Y t)ᴴ * Y t)⁻¹ * (Y t)ᴴ

def proj (Y : Twist → Matrix U V ℂ) (t : Twist) : Matrix U U ℂ :=
  Y t * dual Y t

structure Frame (Y : Twist → Matrix U V ℂ) : Prop where
  smooth : Smooth Y
  inj : ∀ t, Function.Injective (Y t).mulVec

namespace Frame
variable {Y : Twist → Matrix U V ℂ} (h : Frame Y)
include h

theorem gram (t : Twist) : IsUnit ((Y t)ᴴ * Y t).det := by
  rw [← isUnit_iff_isUnit_det,← mulVec_injective_iff_isUnit]
  intro a b hab
  have hh : ((Y t)ᴴ * Y t) *ᵥ (a-b) = 0 := by rw [mulVec_sub,hab,sub_self]
  rw [conjTranspose_mul_self_mulVec_eq_zero,mulVec_sub,sub_eq_zero] at hh
  exact h.inj t hh

theorem smooth_dual : Smooth (dual Y) :=
  ((h.smooth.adj.mul h.smooth).inv h.gram).mul h.smooth.adj

theorem smooth_proj : Smooth (proj Y) := h.smooth.mul h.smooth_dual

theorem left (t : Twist) : dual Y t * Y t = 1 := by
  unfold dual
  rw [Matrix.mul_assoc,nonsing_inv_mul _ (h.gram t)]

theorem proj_left (t : Twist) : proj Y t * Y t = Y t := by
  rw [proj,Matrix.mul_assoc,h.left,Matrix.mul_one]

theorem right_proj (t : Twist) : dual Y t * proj Y t = dual Y t := by
  rw [proj,← Matrix.mul_assoc,h.left,Matrix.one_mul]

theorem idem (t : Twist) : proj Y t * proj Y t = proj Y t := by
  conv_lhs => rhs; rw [proj]
  rw [← Matrix.mul_assoc,h.proj_left]
  rfl

omit h in
theorem adj (Y : Twist → Matrix U V ℂ) (t : Twist) : (proj Y t)ᴴ = proj Y t := by
  simp only [proj,dual,conjTranspose_mul,conjTranspose_nonsing_inv,
    conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem fixed (t : Twist) (v : U → ℂ) :
    proj Y t *ᵥ v = v ↔ v ∈ Set.range (Y t).mulVec := by
  constructor
  · intro hv
    exact ⟨dual Y t *ᵥ v,by rw [mulVec_mulVec]; exact hv⟩
  · rintro ⟨w,rfl⟩
    rw [mulVec_mulVec,h.proj_left]

theorem product {s t : Twist}
    (he : Set.range (Y s).mulVec ⊆ Set.range (Y t).mulVec) :
    proj Y t * proj Y s = proj Y s := by
  apply mulVec_injective
  funext v
  rw [← mulVec_mulVec,h.fixed]
  exact he ((h.fixed s _).mp (by rw [mulVec_mulVec,h.idem]))

theorem same {s t : Twist}
    (he : Set.range (Y s).mulVec = Set.range (Y t).mulVec) :
    proj Y s = proj Y t := by
  have hh := congrArg Matrix.conjTranspose (h.product he.ge)
  rw [conjTranspose_mul,adj,adj,h.product he.le] at hh
  exact hh

end Frame
end FCI.Berry
