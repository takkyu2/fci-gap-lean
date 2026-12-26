module

public import FCI.Bose.Arc.Inverse
public import FCI.Bose.Arc.SquareLaw

/-!
# The completed dual kernel stays inside the required interval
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

theorem sqv_vanish {ι : Type*} [Fintype ι] {v : ι → ℂ} (h : sqv v = 0) : v = 0 :=
  Classical.byContradiction fun e => (sqv_pos e).ne' h

theorem form_adj (t : Twist) (X : Lift L H) : (formMat t X)ᴴ = formMat t X := by
  rw [formMat,conjTranspose_mul,conjTranspose_mul,density_symm,conjTranspose_conjTranspose,
    Matrix.mul_assoc]

omit [NeZero L] [NeZero H] in
theorem form_quad (t : Twist) (X : Lift L H) (v : SiteId L H → ℂ) :
    quad (formMat t X) v = quad (density L H t) (Xᴴ *ᵥ v) := by
  rw [quad_mul,conjTranspose_conjTranspose,formMat]

omit [NeZero L] [NeZero H] in
theorem Inverts.cross (h : Inverts t X D) : (1-X*D)*formMat t X = 0 := by
  have he : (1-X*D)*X = 0 := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,h.retract,h.lo,sub_self]
  rw [formMat,← Matrix.mul_assoc,← Matrix.mul_assoc,he,Matrix.zero_mul,Matrix.zero_mul]

theorem Inverts.positive (h : Inverts t X D) (v : SiteId L H → ℂ) (hv : v ≠ 0) :
    0 < quad (formMat t X + (1-X*D)) v := by
  rw [quad_add,form_quad,← sqv_proj h.proj.compl]
  have e := (density_law t (Xᴴ *ᵥ v)).1
  have he : Bose.plane L H t * Xᴴ = Xᴴ := by
    simpa only [conjTranspose_mul,(plane_proj t).symm] using congrArg Matrix.conjTranspose h.lo
  rw [mulVec_mulVec,he] at e
  have hj : 0 ≤ quad (density L H t) (Xᴴ *ᵥ v) :=
    (mul_nonneg (by unfold a₀; norm_num) (sqv_nn _)).trans e
  by_contra! hh
  have ha := eq_of_le_of_ge hh (add_nonneg hj (sqv_nn _))
  obtain ⟨hb,hc⟩ := (add_eq_zero_iff_of_nonneg hj (sqv_nn _)).mp ha
  have hx : Xᴴ *ᵥ v = 0 := sqv_vanish (by
    unfold a₀ at e
    linarith [sqv_nn (Xᴴ *ᵥ v)])
  have hy := sqv_vanish hc
  rw [sub_mulVec,one_mulVec,← h.herm,conjTranspose_mul,← mulVec_mulVec,hx,mulVec_zero,sub_zero] at hy
  exact hv hy

theorem Covered.band (hc : Covered t X) (h : Inverts t X D) :
    Band (formMat t X + (1-X*D)) := by
  have he : (1-X*D)ᴴ = 1-X*D := h.proj.compl.symm
  have hb : (formMat t X + (1-X*D))ᴴ = formMat t X + (1-X*D) := by
    rw [conjTranspose_add,he,form_adj]
  apply band_from_square hb h.positive
  intro v
  have hz := congrArg Matrix.conjTranspose h.cross
  rw [conjTranspose_mul,he,form_adj,conjTranspose_zero] at hz
  have hn : 0 ≤ quad (1-X*D) v := by rw [← sqv_proj h.proj.compl]; exact sqv_nn _
  have hh : sqv ((formMat t X + (1-X*D)) *ᵥ v) =
      sqv ((X*density L H t) *ᵥ (Xᴴ *ᵥ v)) + quad (1-X*D) v := by
    rw [sqv_mul,hb,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,hz,h.cross,
      h.proj.compl.idem,add_zero,zero_add,quad_add,mulVec_mulVec,← formMat,sqv_mul,form_adj]
  rw [hh,quad_add,form_quad]
  have hl := hc.lower (Xᴴ *ᵥ v)
  have hu := hc.upper (Xᴴ *ᵥ v)
  unfold reserve ceiling
  unfold reserve at hl
  unfold ceiling at hu
  constructor <;> linarith only [hl,hu,hn]

end FCI.Bose.Canonical.Arc
