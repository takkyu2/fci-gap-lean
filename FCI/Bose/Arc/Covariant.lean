module

public import FCI.Bose.Arc.Translation

/-!
# Covariance of the Gaussian density, including all torus images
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
variable {s : Twist} {u : ℂ} [NeZero L] [NeZero H]

omit [NeZero L] [NeZero H] in
theorem moved_image (h : Bose.Sends L H t s u) (z w : ℂ) (j : Site) :
    Bose.imageTerm L H s j z w = displacer u z * conj (displacer u w) *
      Bose.imageTerm L H t j (z+u) (w+u) := by
  have e := h w j
  rw [offset,← pos_turn] at e
  rw [Bose.imageTerm,Bose.imageTerm,← mul_div_assoc,div_eq_div_iff
    (by simpa using seam_nonzero L H s j w)
    (by simpa using seam_nonzero L H t j (w+u)),← e]
  simp only [Bose.seam,displacer,map_mul,← Complex.exp_conj]
  have he (A B C D E F G : ℂ) (he : A+B = C+D+E+F+G) (q : ℂ) :
      Complex.exp A * (q*Complex.exp B) =
        Complex.exp C * Complex.exp D * Complex.exp E * (Complex.exp F * (q * Complex.exp G)) := by
    have hq : Complex.exp A * Complex.exp B =
        Complex.exp C * Complex.exp D * Complex.exp E * Complex.exp F * Complex.exp G := by
      simp only [← Complex.exp_add,he]
    linear_combination q*hq
  apply he
  simp only [skew,map_mul,map_div₀,map_ofNat,map_neg,map_add,map_sub,starRingEnd_self_apply,
    Complex.sq_norm,← Complex.mul_conj]
  ring

theorem moved_target (h : Bose.Sends L H t s u) (z w : ℂ) :
    target L H s z w = displacer u z * conj (displacer u w) * target L H t (z+u) (w+u) := by
  rw [target,target,mul_left_comm _ (2:ℂ)]
  exact congrArg (fun a : ℂ => 2*a) ((Bose.gram_images s z w).unique
    (((Bose.gram_images t (z+u) (w+u)).mul_left _).congr_fun fun j => moved_image h z w j))

theorem kernel_shift (t : Twist) (u : ℂ) (i j : Index L H) :
    (shift L H t u * density L H t * (shift L H t u)ᴴ) i j =
      (scalar (loc i.1) i.2)⁻¹ * conj (scalar (loc j.1) j.2)⁻¹ *
        (displacer u (Bose.tile i) * conj (displacer u (Bose.tile j)) *
          target L H t (Bose.tile i+u) (Bose.tile j+u)) := by
  have e (p : Index L H) : shift L H t u p =
      ((scalar (loc p.1) p.2)⁻¹ * displacer u (Bose.tile p)) •
        read L H t (Bose.tile p+u) := rfl
  change shift L H t u i ᵥ* density L H t ⬝ᵥ star (shift L H t u j) = _
  rw [e,e,smul_vecMul,star_smul,smul_dotProduct,dotProduct_smul,read_density,smul_eq_mul,
    smul_eq_mul,Complex.star_def,map_mul]
  ring

theorem covariance (h : Bose.Sends L H t s u) :
    shift L H t u * density L H t * (shift L H t u)ᴴ = density L H s := by
  apply Matrix.ext
  intro i j
  have hu := kernel_shift s 0 i j
  rw [shift_zero,lower_density,(plane_proj s).symm,density_lower,add_zero,add_zero,
    show displacer 0 (Bose.tile i) = 1 by simp [displacer],
    show displacer 0 (Bose.tile j) = 1 by simp [displacer],map_one,one_mul,one_mul] at hu
  rw [kernel_shift,hu,moved_target h]

theorem shift_dual (h : Bose.Sends L H t s u) :
    shift L H t u * density L H t = density L H s * (shift L H s (-u))ᴴ := by
  rw [← covariance h,Matrix.mul_assoc _ _ (shift L H s (-u))ᴴ,← conjTranspose_mul,
    shift_inverse h,(plane_proj t).symm,Matrix.mul_assoc,density_lower]

theorem shift_law (h : Bose.Sends L H t s u) (v : Index L H → ℂ) :
    a₀ * quad (density L H t) v ≤ sqv ((shift L H t u * density L H t) *ᵥ v) ∧
    sqv ((shift L H t u * density L H t) *ᵥ v) ≤ a₁ * quad (density L H t) v := by
  have e := (density_law s ((shift L H s (-u))ᴴ *ᵥ v)).2.2
  rw [quad_mul,conjTranspose_conjTranspose,covariance (reverse_sends h),mulVec_mulVec,
    ← shift_dual h] at e
  exact e

end FCI.Bose.Canonical.Arc
