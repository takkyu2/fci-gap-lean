module

public import FCI.Diagonal
public import FCI.BinaryForm

/-!
# Real bilinear tests of homogeneous components
-/

@[expose] public section
noncomputable section
open Finset
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Hol
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def ip (a b : E) := (⟪a,b⟫_ℂ).re

theorem ip_self (a : E) : ip a a = ‖a‖^2 := by
  rw [ip,inner_self_eq_norm_sq_to_K]
  exact (congrArg Complex.re (Complex.ofReal_pow ‖a‖ 2).symm).trans (Complex.ofReal_re _)

theorem ip_swap (a b : E) : ip a b = ip b a := by
  rw [ip,← inner_conj_symm,Complex.conj_re,ip]

theorem ip_left (a b : E) (c : ℝ) : ip ((c:ℂ) • a) b = c * ip a b := by
  simp only [ip,inner_smul_left,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem ip_right (a b : E) (c : ℝ) : ip a ((c:ℂ) • b) = c * ip a b := by
  rw [ip_swap,ip_left,ip_swap]

theorem ip_scale (a b : E) (c : ℝ) : ip (c • a) b = c * ip a b := by
  rw [← Complex.coe_smul,ip_left]

theorem ip_scale' (a b : E) (c : ℝ) : ip a (c • b) = c * ip a b := by
  rw [← Complex.coe_smul,ip_right]

theorem ip_sum {ι : Type*} (s : Finset ι) (f : ι → E) (a : E) :
    ip (∑ i ∈ s, f i) a = ∑ i ∈ s, ip (f i) a := by
  simp only [ip,sum_inner,Complex.re_sum]

theorem ip_sum' {ι : Type*} (s : Finset ι) (f : ι → E) (a : E) :
    ip a (∑ i ∈ s, f i) = ∑ i ∈ s, ip a (f i) := by
  simp only [ip,inner_sum,Complex.re_sum]

theorem ip_diag [CompleteSpace E] {P Q F G : ℂ → E} (hp : Differentiable ℂ P)
    (hq : Differentiable ℂ Q) (hf : Differentiable ℂ F) (hg : Differentiable ℂ G)
    (c : ℝ) (h : ∀ x y, ⟪P x,Q y⟫_ℂ =
      Complex.exp (c*conj x*y) * ⟪F x,G y⟫_ℂ) (n : ℕ) :
    ip (tay P n) (tay Q n) = ∑ i ∈ range (n+1),
      c^(n-i) / (n-i).factorial * ip (tay F i) (tay G i) := by
  rw [ip,diagonal_tay hp hq hf hg c h n,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_natCast,← Complex.ofReal_pow,← Complex.ofReal_div]
  simp only [ip,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem ip_factor [CompleteSpace E] {P Q F : ℂ → E} (hp : Differentiable ℂ P)
    (hq : Differentiable ℂ Q) (hf : Differentiable ℂ F)
    (a b c : ℝ) (h : ∀ x y, ⟪P x,Q y⟫_ℂ =
      Complex.exp (c*conj x*y) * ⟪F (a*x),F (b*y)⟫_ℂ) (n : ℕ) :
    ip (tay P n) (tay Q n) = ∑ i ∈ range (n+1),
      c^(n-i) / (n-i).factorial * (a^i * (b^i * ‖tay F i‖^2)) := by
  have hd (x : ℝ) : Differentiable ℂ (fun z => F (x*z)) :=
    hf.comp (differentiable_id.const_mul _)
  rw [ip_diag hp hq (hd a) (hd b) c h]
  simp only [tay_scale hf,← Complex.ofReal_pow,ip_left,ip_right,ip_self]
  exact sum_congr rfl fun i _ => by ring

end FCI.Hol
