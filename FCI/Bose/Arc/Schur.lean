module

public import FCI.Bose.Arc.Covariant

/-!
# Uniform Euclidean form and Schur estimates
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

def ipr (v w : ι → ℂ) := (star v ⬝ᵥ w).re

theorem ipr_sub (v u w : ι → ℂ) : ipr v (u-w) = ipr v u - ipr v w := by
  rw [ipr,dotProduct_sub,Complex.sub_re]; rfl

theorem ipr_swap (v w : ι → ℂ) : ipr v w = ipr w v := by
  rw [ipr,Matrix.star_dotProduct,Complex.star_def,Complex.conj_re,ipr]

theorem ipr_sq (v w : ι → ℂ) : ipr v w ^ 2 ≤ sqv v * sqv w := by
  rw [sqv_sum,sqv_sum,← sq_abs,ipr]
  refine le_trans ?_ (sum_mul_sq_le_sq_mul_sq univ (fun i => ‖v i‖) (fun i => ‖w i‖))
  apply pow_le_pow_left₀ (abs_nonneg _)
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [dotProduct]
  exact (norm_sum_le ..).trans_eq (sum_congr rfl fun i _ => by
    rw [norm_mul,Pi.star_apply,norm_star])

theorem ipr_bound {v w : ι → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hc : 0 ≤ C) (hb : 0 ≤ B) (hv : sqv v ≤ C^2 * M) (hw : sqv w ≤ B^2 * M) :
    |ipr v w| ≤ C*B*M := by
  have h := (ipr_sq v w).trans (mul_le_mul hv hw (sqv_nn _) (by positivity))
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs]
  exact h.trans_eq (by ring)

theorem ipr_self (v : ι → ℂ) : ipr v v = sqv v := rfl

theorem sum_schur (A : Matrix ι κ ℂ) (h : 0 ≤ C)
    (hr : ∀ i, ∑ j, ‖A i j‖ ≤ C) (hc : ∀ j, ∑ i, ‖A i j‖ ≤ C)
    (v : κ → ℂ) : sqv (A *ᵥ v) ≤ C^2 * sqv v := by
  have he (i : ι) : ‖(A *ᵥ v) i‖^2 ≤ C * ∑ j, ‖A i j‖ * ‖v j‖^2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (hr i) (sum_nonneg fun _ _ => by positivity))
    have hv := sum_mul_sq_le_sq_mul_sq univ (fun j => √‖A i j‖)
      (fun j => √‖A i j‖ * ‖v j‖)
    simp only [mul_pow,Real.sq_sqrt (norm_nonneg _)] at hv
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) hv
    rw [mulVec,dotProduct]
    exact (norm_sum_le ..).trans_eq (sum_congr rfl fun j _ => by
      rw [norm_mul,← mul_assoc,← sq,Real.sq_sqrt (norm_nonneg _)])
  rw [sqv_sum,sqv_sum,sq,mul_assoc]
  apply le_trans (sum_le_sum fun i _ => he i)
  rw [← mul_sum,sum_comm]
  apply mul_le_mul_of_nonneg_left _ h
  rw [mul_sum]
  exact sum_le_sum fun j _ => by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hc j) (sq_nonneg _)

variable [NeZero L] [NeZero H]

def Fast (r C : ℝ) (A : Mono L H) :=
  ∀ i j, ‖A i j‖ ≤ C * decay r i.1 j.1

variable {A T : Mono L H}

theorem Fast.adj (h : Fast r C A) : Fast r C Aᴴ := by
  intro i j
  rw [conjTranspose_apply,norm_star,Box.decay,sep_symm]
  exact h j i

theorem Fast.mono (h : Fast r C A) (hs : s ≤ r) (hc : 0 ≤ C) (hb : C ≤ B) : Fast s B A :=
  fun i j => (h i j).trans (mul_le_mul hb (decay_mono hs _ _) (decay_pos ..).le
    (hc.trans hb))

theorem Fast.bound (h : Fast r C A) (hr : 0 < r) (hc : 0 ≤ C) (v : Index L H → ℂ) :
    sqv (A *ᵥ v) ≤ rowSum r C ^ 2 * sqv v := by
  apply sum_schur A (rowSum_nn hc)
  · exact fun i => Rooted.sum hr hc (h i)
  · intro j
    simpa only [conjTranspose_apply,norm_star] using
      Rooted.sum hr hc (show Rooted r C j.1 (Aᴴ j) from h.adj j)

theorem Fast.prod (h : Fast r C A) (g : Fast r B T) (hr : 0 < r) (hc : 0 ≤ C) (hb : 0 ≤ B) :
    Fast (r/2) (C*B*rowSum (r/2) 1) (A*T) := by
  intro i j
  have hp := half_pos hr
  have hs : ∑ k : Index L H, decay (r/2) i.1 k.1 ≤ rowSum (r/2) 1 := by
    rw [Fintype.sum_prod_type]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,← mul_sum,
      rowSum,one_mul]
    exact mul_le_mul_of_nonneg_left (decay_sum hp _) (by norm_num)
  rw [Matrix.mul_apply]
  refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs (mul_nonneg hc hb)) (decay_pos ..).le))
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun k _ => ?_
  rw [norm_mul]
  refine (mul_le_mul (h i k) (g k j) (norm_nonneg _) (mul_nonneg hc (decay_pos ..).le)).trans ?_
  have he : decay r i.1 k.1 = decay (r/2) i.1 k.1 * decay (r/2) i.1 k.1 := by
    rw [Box.decay,Box.decay,← exp_add]; congr 1; ring
  rw [he]
  have hx := (mul_le_mul_of_nonneg_left (decay_mono (half_le_self hr.le) k.1 j.1)
    (decay_pos (r/2) i.1 k.1).le).trans (decay_comp hp.le _ _ _)
  convert mul_le_mul_of_nonneg_left hx (mul_nonneg (mul_nonneg hc hb)
    (decay_pos (r/2) i.1 k.1).le) using 1; ring

end FCI.Bose.Canonical.Arc
