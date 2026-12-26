module

public import FCI.Bose.Arc.Layers

/-!
# A uniformly coercive inverse on physical coordinates
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Box MeasureTheory Hol
open _root_.FCI.Frame
open Matrix
variable {L H : ℕ} {t : Twist} {z w : ℂ}
open Fock (Orb Hopping)
variable {X : Lift L H} {D : Drop L H}
variable [NeZero L] [NeZero H]

def metric (t : Twist) (X : Lift L H) := Xᴴ * X + (1-Bose.plane L H t)
def inverse (t : Twist) (X : Lift L H) := (metric t X)⁻¹ * Xᴴ

def Coercive {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :=
  ∀ v, 1/2 * sqv v ≤ quad A v

theorem Coercive.unit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (ha : Coercive A) : IsUnit A := by
  apply mulVec_injective_iff_isUnit.mp
  intro u v h
  have he := ha (u-v)
  rw [quad,mulVec_sub,h,sub_self,dotProduct_zero,Complex.zero_re] at he
  by_contra hn
  exact (not_lt.mpr he) (mul_pos (by norm_num) (sqv_pos (sub_ne_zero.mpr hn)))

theorem density_full (L H : ℕ) [NeZero L] [NeZero H] (t : Twist) :
    Coercive (density L H t + (1-Bose.plane L H t)) := by
  intro v
  have h := (density_law t v).1
  rw [quad_add,quad_sub,quad_one,← sqv_proj (plane_proj t)]
  unfold a₀ at h
  linarith only [h,sqv_le (plane_proj t) v,sqv_nn v]

theorem physical_preimage (t : Twist) (v : Index L H → ℂ) :
    ∃ w, Bose.plane L H t *ᵥ v = density L H t *ᵥ w := by
  obtain ⟨w,rfl⟩ := mulVec_surjective_iff_isUnit.mpr (density_full L H t).unit v
  exact ⟨w,by rw [mulVec_mulVec,Matrix.mul_add,lower_density,Matrix.mul_sub,Matrix.mul_one,
    (plane_proj t).idem,sub_self,add_zero]⟩

theorem Covered.coercive (h : Covered t X) (hs : Samples t X) : Coercive (metric t X) := by
  intro v
  obtain ⟨w,hw⟩ := physical_preimage t v
  have he : X *ᵥ v = (X * density L H t) *ᵥ w := by rw [← mulVec_mulVec,← hw,mulVec_mulVec,hs.lo]
  have hl := h.lower w
  have hu := (density_law t w).2.2.2
  rw [metric,quad_add,quad_sub,quad_one,← sqv_proj (plane_proj t),← sqv_mul,he]
  unfold reserve at hl
  unfold a₁ at hu
  have hp := sqv_le (plane_proj t) v
  rw [hw] at hp ⊢
  linarith only [hp,hl,hu,sqv_nn v]

theorem metric_adj (t : Twist) (X : Lift L H) : (metric t X)ᴴ = metric t X := by
  rw [metric,conjTranspose_add,conjTranspose_mul,conjTranspose_sub,conjTranspose_one,
    (plane_proj t).symm,conjTranspose_conjTranspose]

theorem Covered.inverts (h : Covered t X) (hs : Samples t X) : Inverts t X (inverse t X) := by
  have hU := (h.coercive hs).unit
  have hu : IsUnit (metric t X).det := by rw [← isUnit_iff_isUnit_det]; exact hU
  have he : metric t X * Bose.plane L H t = Xᴴ*X := by
    rw [metric,Matrix.add_mul,Matrix.mul_assoc,hs.lo,Matrix.sub_mul,Matrix.one_mul,
      (plane_proj t).idem,sub_self,add_zero]
  have hi : metric t X * inverse t X = Xᴴ := by
    rw [inverse,← Matrix.mul_assoc,mul_nonsing_inv _ hu,Matrix.one_mul]
  have hr : inverse t X * X = Bose.plane L H t := by
    apply hU.mul_left_cancel
    rw [← Matrix.mul_assoc,hi,he]
  have ha : (X * inverse t X)ᴴ = X * inverse t X := by
    rw [inverse,conjTranspose_mul,conjTranspose_mul,conjTranspose_nonsing_inv,metric_adj,
      conjTranspose_conjTranspose,Matrix.mul_assoc]
  refine ⟨hs.lo,?_,hr,ha⟩
  suffices e : metric t X * (Bose.plane L H t * inverse t X) = metric t X * inverse t X by
    simpa only [← Matrix.mul_assoc,nonsing_inv_mul _ hu,Matrix.one_mul] using
      congrArg (fun W => (metric t X)⁻¹ * W) e
  rw [← Matrix.mul_assoc,he,Matrix.mul_assoc,← ha,← conjTranspose_mul,Matrix.mul_assoc,
    hr,hs.lo,hi]

end FCI.Bose.Canonical.Arc
