module

public import FCI.Bose.Shell

/-!
# Volume-independent bounds on the bosonic frame operator
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock

open _root_.FCI.Frame
variable {L H : ℕ} {x y : ℝ} {z w u : ℂ} {i j : Site} {α β : Fin 2}

open Matrix

theorem trace_real (x y : ℝ) : (gram x y).trace = ↑(normalizer x y) := by
  have he : conj (gram x y).trace = (gram x y).trace := by
    rw [starRingEnd_apply,← trace_conjTranspose,(gram_hermitian x y).eq]
  exact (Complex.conj_eq_iff_re.mp he).symm

theorem trace_term_re (x y : ℝ) (z : Site) :
    (traceTerm x y z).re = cos (z.1*x+2*z.2*y)*(q^(m z))^2 := by
  have he : parity (tall z) = 1 := by
    apply ite_eq_left
    rw [← Int.even_iff]
    exact Even.mul_left (show Even (tall z).2 from ⟨z.2,two_mul _⟩) _
  rw [traceTerm,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,phase_re,he,one_mul]
  simp [tall]

set_option maxHeartbeats 900000 in
theorem shell_re (x y : ℝ) :
    (∑ z ∈ first, traceTerm x y z).re = 1 + 2*shell4 (x/2) y * q^2 := by
  rw [Complex.re_sum]
  simp_rw [trace_term_re]
  norm_num [first,sum_insert,m,shell4,← sub_eq_add_neg,mul_sub]
  have rev (a b : ℝ) : cos (-a + b) = cos (a-b) := by
    rw [show -a+b= -(a-b) by ring,cos_neg]
  simp only [rev]
  ring_nf

theorem normalization (x y : ℝ) :
    919/1000 < normalizer x y ∧ normalizer x y < 1161/1000 := by
  have ht := (Complex.abs_re_le_norm _).trans (trace_tail x y)
  rw [Complex.sub_re,shell_re,abs_le] at ht
  have hx := mul_le_mul_of_nonneg_right (shell4_range (x/2) y).1 (sq_nonneg q)
  have hy := mul_le_mul_of_nonneg_right (shell4_range (x/2) y).2 (sq_nonneg q)
  have hq := q_pos
  have ha := pow_le_pow_left₀ hq.le q_bounds.2.le 2
  have hb := pow_le_pow_left₀ hq.le q_bounds.2.le 3
  have hc := mul_le_mul_of_nonneg_left price.le (by positivity : 0 ≤ q^3)
  unfold normalizer
  constructor <;> linarith only [ht,hx,hy,ha,hb,hc]

end FCI.Bose
