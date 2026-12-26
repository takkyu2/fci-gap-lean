module

public import FCI.Bose.Canonical.FourGram
public import FCI.Bose.Canonical.Rotated

/-!
# Bidegree prices and the full even trace up to a given degree
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Twist} {x y z : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Twist) (v : Full L H K)
open Cert (Index₂ orders u rot jointFact splitFact)
open EvenCert (dim)

def fourMass (d h : ℕ) := 4^d / u d (2*h) * relGram t v d h h
def fourTrace (T : ℕ) := ∑ d ∈ range (T+1), ∑ h ∈ range (dim d), fourMass t v d h

theorem fourMass_nn (d h : ℕ) : 0 ≤ fourMass t v d h :=
  mul_nonneg (div_nonneg (by positivity) (Cert.u_pos ..).le) (relGram_nn ..)

theorem prefactor_pos : 0 < prefactor := by unfold prefactor weight; positivity

theorem price_eq (j h : ℕ) :
    prefactor * pricedMode t v (21/76) (10/19) (2*h) j =
    EvenCert.w₄ (j+2*h) (2*h) * fourMass t v (j+2*h) h := by
  rw [fourMass,relGram_diag,mixed_column]
  unfold prefactor pricedMode bicoeff Hol.mass EvenCert.w₄ EvenCert.t Cert.u splitFact
  rw [Nat.add_sub_cancel,pow_add (4:ℝ)]
  have hx : (4:ℝ)^j = ((21/76)^j)⁻¹ / ((19/20)/(2-19/20))^j := by
    rw [← inv_pow,← div_pow]
    norm_num
  have hy : (4:ℝ)^(2*h) = (2^(2*h) * ((10/19)^(2*h))⁻¹) / (19/20)^(2*h) := by
    rw [← inv_pow,← mul_pow,← div_pow]
    norm_num
  rw [hx,hy,div_div_eq_mul_div]
  have hu := pi_pos.ne'
  unfold weight
  field_simp
  ring

theorem even_triangle (N : ℕ) (f : ℕ → ℕ → ℝ) (hf : ∀ r j, 0 ≤ f r j) :
    ∑ d ∈ range N, ∑ h ∈ range (dim d), f (2*h) (d-2*h) ≤
      ∑ r ∈ range N, ∑ j ∈ range N, f r j := by
  let S := (range N ×ˢ range N).filter fun i => i.1%2 = 0 ∧ i.1+i.2 < N
  rw [← sum_product' (f := f)]
  trans ∑ i ∈ S, f i.1 i.2
  · apply le_of_eq
    rw [sum_sigma' (f := fun d h => f (2*h) (d-2*h))]
    refine sum_bij' (fun i _ => (2*i.2,i.1-2*i.2))
      (fun i _ => ⟨i.1+i.2,i.1/2⟩) ?_ ?_ ?_ ?_ ?_
    all_goals
      intro i hi
      obtain ⟨i,j⟩ := i
      simp only [S,mem_filter,mem_product,mem_sigma,mem_range,dim] at hi ⊢
    all_goals first | omega | (congr 1 <;> omega)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun i _ _ => hf ..

theorem fourth_lower [NeZero L] [NeZero H] (N : ℕ) :
    ∑ d ∈ range N, ∑ h ∈ range (dim d), EvenCert.w₄ d (2*h) * fourMass t v d h ≤
      fourth t v := by
  rw [fourth_integral]
  have he := two_gauss t v (by norm_num) (by norm_num) (kernel4_row t v) (kernel4_outer t v) N
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he prefactor_pos.le)
  rw [mul_sum]
  simp_rw [mul_sum]
  have hf (r j : ℕ) : 0 ≤ prefactor * pricedMode t v (21/76) (10/19) r j :=
    mul_nonneg prefactor_pos.le (mul_nonneg (bic_pos (by norm_num) r).le
      (mul_nonneg (by positivity) (Hol.mass_nn (by norm_num) _ _)))
  refine le_trans ?_ (even_triangle N _ hf)
  exact le_of_eq (sum_congr rfl fun d _ => sum_congr rfl fun h hh => by
    rw [price_eq,Nat.sub_add_cancel (by simp only [mem_range,dim] at hh; omega : 2*h ≤ d)])

theorem trace_upper [NeZero L] [NeZero H] :
    1/40000 * fourTrace t v 17 ≤ EvenCert.quadCost * fourth t v := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (fourth_lower t v (17+1)) EvenCert.price_four.1)
  simp only [fourTrace,mul_sum]
  refine sum_le_sum fun d hd => sum_le_sum fun h hh => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (EvenCert.quad_trace
    (Nat.le_of_lt_succ (mem_range.mp hd)) (by simp only [mem_range,dim] at hh; omega))
    (fourMass_nn ..)

end FCI.Bose.Canonical
