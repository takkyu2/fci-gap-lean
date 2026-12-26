module

public import FCI.CommWeight

/-!
# A finite weighted Schur estimate with separate row and column bounds
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Cooling

variable {X I : Type*} [Fintype X] [Fintype I]

theorem weightedSchur {a : I → ℝ} {f : X → I → ℝ} {u : X → ℝ} {v : I → ℝ}
    {R C : ℝ} (ha : ∀ i, 0 ≤ a i) (hf : ∀ x i, 0 ≤ f x i)
    (hr : ∀ x, ∑ i, a i * f x i ≤ R) (hc : ∀ i, ∑ x, f x i ≤ C)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ i, 0 ≤ v i) :
    ∑ x, ∑ i, a i * (f x i * u x * v i) ≤
      √(R * ∑ x, u x ^ 2) * √(C * ∑ i, a i * v i ^ 2) := by
  let w (j : X × I) := a j.2 * f j.1 j.2
  have hw (j : X × I) : 0 ≤ w j := mul_nonneg (ha j.2) (hf j.1 j.2)
  have h := Real.sum_sqrt_mul_sqrt_le (f := fun j => w j * u j.1 ^ 2)
    (g := fun j => w j * v j.2 ^ 2) univ
    (fun j => mul_nonneg (hw j) (sq_nonneg _)) (fun j => mul_nonneg (hw j) (sq_nonneg _))
  refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul
    (sqrt_le_sqrt ?_) (sqrt_le_sqrt ?_) (sqrt_nonneg _) (sqrt_nonneg _)))
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
    rw [sqrt_mul (show 0 ≤ w (x,i) from hw _),sqrt_mul (show 0 ≤ w (x,i) from hw _),
      sqrt_sq (hu x),sqrt_sq (hv i),mul_mul_mul_comm,← sq,sq_sqrt (hw _)]
    unfold w
    ring
  · rw [Fintype.sum_prod_type,mul_sum]
    refine sum_le_sum fun x _ => ?_
    simp only [w,← sum_mul]
    exact mul_le_mul_of_nonneg_right (hr _) (sq_nonneg _)
  · rw [Fintype.sum_prod_type,sum_comm,mul_sum]
    refine sum_le_sum fun i _ => ?_
    simp only [w,← sum_mul,← mul_sum]
    rw [mul_comm C,mul_right_comm]
    exact mul_le_mul_of_nonneg_left (hc i) (mul_nonneg (ha i) (sq_nonneg _))

end FCI.Cooling
