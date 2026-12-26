module

public import FCI.Bose.Arc.Gap

/-!
# Spectral normalization with slack at both ends of the sampling interval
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

def reserve : ℝ := 918/1000
def ceiling : ℝ := 1162/1000
def factor : ℝ := √(reserve/2)

theorem factor_sq : factor ^ 2 = reserve/2 := Real.sq_sqrt (by unfold reserve; norm_num)
theorem factor_pos : 0 < factor := by unfold factor reserve; positivity

def change : ℝ := factor/contactScale
theorem change_pos : 0 < change := div_pos factor_pos (by unfold contactScale; positivity)
theorem change_rule : (contactScale:ℂ)*change = factor := by
  rw [change,Complex.ofReal_div,mul_div_cancel₀ _ contact_ne]

section
variable {ι : Type*} [Fintype ι]
def sqv (v : ι → ℂ) := (star v ⬝ᵥ v).re
def quad (A : Matrix ι ι ℂ) (v : ι → ℂ) := (star v ⬝ᵥ A *ᵥ v).re

theorem sqv_sum (v : ι → ℂ) : sqv v = ∑ i, ‖v i‖^2 := by
  simp only [sqv,dotProduct,Complex.re_sum,Pi.star_apply,Complex.star_def,
    Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  exact sum_congr rfl fun i _ => by ring

theorem sqv_nn (v : ι → ℂ) : 0 ≤ sqv v := by
  rw [sqv_sum]; exact sum_nonneg fun _ _ => sq_nonneg _

theorem sqv_pos {v : ι → ℂ} (hv : v ≠ 0) : 0 < sqv v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  rw [sqv_sum]
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,pow_pos (norm_pos_iff.mpr hi) _⟩

theorem quad_eig {A : Matrix ι ι ℂ} {v : ι → ℂ} {e : ℝ}
    (h : A *ᵥ v = e • v) : quad A v = e*sqv v := by
  rw [quad,h,dotProduct_smul,Complex.real_smul,Complex.re_ofReal_mul,sqv]

structure Band (A : Matrix ι ι ℂ) : Prop where
  symm : Aᴴ = A
  form : ∀ v, reserve*sqv v ≤ quad A v ∧ quad A v ≤ ceiling*sqv v

variable [DecidableEq ι] {A : Matrix ι ι ℂ}

theorem Band.eig (h : Band A) (he : A.IsHermitian) (i : ι) :
    reserve ≤ he.eigenvalues i ∧ he.eigenvalues i ≤ ceiling := by
  let v := he.eigenvectorBasis i
  have hn : v.ofLp ≠ 0 := fun e => he.eigenvectorBasis.orthonormal.ne_zero i
    (PiLp.ext fun j => congrFun e j)
  have hb := h.form v.ofLp
  rw [quad_eig (he.mulVec_eigenvectorBasis i)] at hb
  exact ⟨le_of_mul_le_mul_right hb.1 (sqv_pos hn),le_of_mul_le_mul_right hb.2 (sqv_pos hn)⟩

theorem Band.decompose (h : Band A) : ∃ (V : Matrix ι ι ℂ) (e : ι → ℝ),
    Vᴴ*V = 1 ∧ V*Vᴴ = 1 ∧ (∀ i, reserve ≤ e i ∧ e i ≤ ceiling) ∧
    A = V * Matrix.diagonal (fun i => (e i:ℂ)) * Vᴴ := by
  have he : A.IsHermitian := h.symm
  exact ⟨he.eigenvectorUnitary,he.eigenvalues,Unitary.coe_star_mul_self _,
    Unitary.coe_mul_star_self _,h.eig he,he.spectral_theorem⟩

def shrinkage (e : ℝ) := factor / √(e/2)

theorem shrinkage_bounds {e : ℝ} (he : reserve ≤ e ∧ e ≤ ceiling) :
    79/100 ≤ shrinkage e ^ 2 ∧ shrinkage e ^ 2 ≤ 1 := by
  have hp : 0 < e := lt_of_lt_of_le (by unfold reserve; norm_num) he.1
  rw [shrinkage,div_pow,factor_sq,Real.sq_sqrt (by positivity),
    le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  unfold reserve ceiling at *
  constructor <;> linarith

theorem shrinkage_cancel {e : ℝ} (he : reserve ≤ e) :
    (shrinkage e:ℂ) * (√(e/2):ℂ) = factor := by
  have hp : 0 < e := lt_of_lt_of_le (by unfold reserve; norm_num) he
  rw [← Complex.ofReal_mul,shrinkage,div_mul_cancel₀ _ (by positivity)]
end

end FCI.Bose.Canonical.Arc
