module

public import FCI.Bose.Arc.Sampling

/-!
# Form estimates in the physical coordinates of both orbitals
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

section
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {P : Matrix ι ι ℂ}

theorem quad_add (A B : Matrix ι ι ℂ) (v : ι → ℂ) :
    quad (A+B) v = quad A v + quad B v := by
  rw [quad,add_mulVec,dotProduct_add,Complex.add_re]; rfl

theorem quad_sub (A B : Matrix ι ι ℂ) (v : ι → ℂ) :
    quad (A-B) v = quad A v - quad B v := by
  rw [quad,sub_mulVec,dotProduct_sub,Complex.sub_re]; rfl

theorem quad_one [DecidableEq ι] (v : ι → ℂ) : quad 1 v = sqv v := by
  rw [quad,one_mulVec,sqv]

theorem sqv_mul (A : Matrix ι κ ℂ) (v : κ → ℂ) :
    sqv (A *ᵥ v) = quad (Aᴴ*A) v := by
  rw [sqv,star_mulVec,← dotProduct_mulVec,mulVec_mulVec,quad]

theorem quad_mul (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (v : κ → ℂ) :
    quad A (B *ᵥ v) = quad (Bᴴ*A*B) v := by
  rw [quad,star_mulVec,← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec,quad]

theorem sqv_proj (hp : Fock.Projector P) (v : ι → ℂ) :
    sqv (P *ᵥ v) = quad P v := by rw [sqv_mul,hp.symm,hp.idem]

theorem sqv_le [DecidableEq ι] (hp : Fock.Projector P) (v : ι → ℂ) :
    sqv (P *ᵥ v) ≤ sqv v := by
  have h := sqv_nn ((1-P) *ᵥ v)
  rw [sqv_proj hp.compl,quad_sub,quad_one] at h
  rw [sqv_proj hp]
  exact sub_nonneg.mp h

theorem quad_diag [DecidableEq ι] (e : ι → ℝ) (v : ι → ℂ) :
    quad (Matrix.diagonal (fun i => (e i:ℂ))) v = ∑ i, e i * ‖v i‖^2 := by
  simp only [quad,dotProduct,Complex.re_sum,mulVec_diagonal,Pi.star_apply,Complex.star_def]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_left_comm,Complex.re_ofReal_mul,mul_comm (conj _),Complex.mul_conj,
    Complex.ofReal_re,Complex.sq_norm]

theorem sqv_diag [DecidableEq ι] (e : ι → ℝ) (v : ι → ℂ) :
    sqv (Matrix.diagonal (fun i => (e i:ℂ)) *ᵥ v) = ∑ i, (e i)^2 * ‖v i‖^2 := by
  simp only [sqv_sum,mulVec_diagonal,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

end

def a₀ : ℝ := 919/1000
def a₁ : ℝ := 1161/1000
theorem bounds (t : Twist) (i : Index L H) : a₀ ≤ level t i ∧ level t i ≤ a₁ :=
  ⟨(normalization _ _).1.le,(normalization _ _).2.le⟩

theorem diag_law (t : Twist) (v : Index L H → ℂ) :
    a₀ * sqv v ≤ quad (diag L H t) v ∧ quad (diag L H t) v ≤ a₁ * sqv v ∧
    a₀ * quad (diag L H t) v ≤ sqv (diag L H t *ᵥ v) ∧
    sqv (diag L H t *ᵥ v) ≤ a₁ * quad (diag L H t) v := by
  rw [diag,quad_diag,sqv_diag,sqv_sum]
  simp only [mul_sum,← mul_assoc]
  refine ⟨sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (bounds t i).1 (sq_nonneg _),
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (bounds t i).2 (sq_nonneg _),
    sum_le_sum fun i _ => ?_,sum_le_sum fun i _ => ?_⟩
  · rw [sq (level t i)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (bounds t i).1
      (denominator _ _).le) (sq_nonneg _)
  · rw [sq (level t i)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (bounds t i).2
      (denominator _ _).le) (sq_nonneg _)

variable [NeZero L] [NeZero H]

theorem density_law (t : Twist) (v : Index L H → ℂ) :
    a₀ * sqv (Bose.plane L H t *ᵥ v) ≤ quad (density L H t) v ∧
    quad (density L H t) v ≤ a₁ * sqv (Bose.plane L H t *ᵥ v) ∧
    a₀ * quad (density L H t) v ≤ sqv (density L H t *ᵥ v) ∧
    sqv (density L H t *ᵥ v) ≤ a₁ * quad (density L H t) v := by
  have hi (x : Index L H → ℂ) : sqv ((U L H t)ᴴ *ᵥ x) = sqv x := by
    rw [sqv_mul,conjTranspose_conjTranspose,Box.unitary,quad_one]
  have hu (x : Index L H → ℂ) : sqv (U L H t *ᵥ x) = sqv x := by
    rw [sqv_mul,unitary',quad_one]
  have h := diag_law t ((U L H t)ᴴ *ᵥ (Bose.plane L H t *ᵥ v))
  rw [hi,quad_mul,conjTranspose_conjTranspose,← meter,quad_mul,(plane_proj t).symm,
    ← density_rev,density_lower] at h
  have he : sqv (density L H t *ᵥ v) =
      sqv (diag L H t *ᵥ ((U L H t)ᴴ *ᵥ (Bose.plane L H t *ᵥ v))) := by
    rw [density,meter,← mulVec_mulVec,← mulVec_mulVec,← mulVec_mulVec,hu]
  rwa [he]

end FCI.Bose.Canonical.Arc
