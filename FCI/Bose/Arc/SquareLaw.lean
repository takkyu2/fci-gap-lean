module

public import FCI.Bose.Arc.Layers

/-!
# Recovering both endpoints from the square of a strictly positive form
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
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {C B r s δ : ℝ}

variable [DecidableEq ι] {A : Matrix ι ι ℂ}

theorem band_from_square (h : A.IsHermitian) (hp : ∀ v, v ≠ 0 → 0 < quad A v)
    (hs : ∀ v, reserve*quad A v ≤ sqv (A *ᵥ v) ∧ sqv (A *ᵥ v) ≤ ceiling*quad A v) :
    Band A := by
  have he (i : ι) : reserve ≤ h.eigenvalues i ∧ h.eigenvalues i ≤ ceiling := by
    let v := h.eigenvectorBasis i
    have hv : v.ofLp ≠ 0 := fun e => h.eigenvectorBasis.orthonormal.ne_zero i
      (PiLp.ext fun j => congrFun e j)
    have hu := h.mulVec_eigenvectorBasis i
    have hf : sqv (A *ᵥ v.ofLp) = h.eigenvalues i * quad A v.ofLp := by
      rw [sqv_mul,show Aᴴ = A from h,quad,← mulVec_mulVec,hu,mulVec_smul,
        dotProduct_smul,Complex.real_smul,Complex.re_ofReal_mul,quad,hu]
    have hh := hs v.ofLp
    rw [hf] at hh
    exact ⟨le_of_mul_le_mul_right hh.1 (hp _ hv),le_of_mul_le_mul_right hh.2 (hp _ hv)⟩
  let U : Matrix ι ι ℂ := h.eigenvectorUnitary
  have hr : U*Uᴴ = 1 := Unitary.coe_mul_star_self _
  have hd : A = U * Matrix.diagonal (fun i => (h.eigenvalues i:ℂ)) * Uᴴ := h.spectral_theorem
  refine ⟨h,fun v => ?_⟩
  have hx : quad A v = ∑ i, h.eigenvalues i * ‖(Uᴴ *ᵥ v) i‖^2 := by
    rw [← quad_diag,quad_mul,conjTranspose_conjTranspose,← hd]
  have hy : sqv v = ∑ i, ‖(Uᴴ *ᵥ v) i‖^2 := by
    rw [← sqv_sum,sqv_mul,conjTranspose_conjTranspose,hr,quad_one]
  rw [hx,hy,mul_sum,mul_sum]
  exact ⟨sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (he i).1 (sq_nonneg _),
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (he i).2 (sq_nonneg _)⟩

end FCI.Bose.Canonical.Arc
