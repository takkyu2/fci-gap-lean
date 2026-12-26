module

public import FCI.Bose.Loss.Modes

/-!
# Absolute coefficient cost for perturbing one-particle and contact rows
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Loss
open Canonical Cap Hol
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : ℕ}
    {i j : ι} {v w : Ket ι K} {s u : Config ι K} {S T : Finset ι}
    {d e : ℤ} {A B : Act ι K} {a b : ℝ}
variable {f g : ι → ℝ}
variable {x y : ι → ℂ} {M : ℝ}

def expand (double : Bool) (x : ι → ℂ) := if double then twoWord x else oneWord x

omit [DecidableEq ι] in
theorem one_diff (x y : ι → ℂ) : size (oneWord x - oneWord y) = ∑ i, ‖x i-y i‖ := by
  simp [size,Fintype.sum_sum_type,oneWord]

theorem coeff_diff (x y z w : ℂ) :
    ‖(Canonical.coeff:ℂ)*(x*y) - (Canonical.coeff:ℂ)*(z*w)‖ ≤
      ‖x-z‖*‖y‖ + ‖z‖*‖y-w‖ := by
  rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (norm_nonneg _) coeff_abs).trans ?_
  rw [show x*y-z*w = (x-z)*y+z*(y-w) by ring,←norm_mul,←norm_mul]
  exact norm_add_le ..

omit [DecidableEq ι] in
theorem two_diff (x y : ι → ℂ) :
    size (twoWord x - twoWord y) ≤
      (∑ i, ‖x i-y i‖)*(∑ i, ‖x i‖) + (∑ i, ‖y i‖)*(∑ i, ‖x i-y i‖) := by
  rw [size,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [Pi.sub_apply,twoWord,Sum.elim_inl,Sum.elim_inr,sub_zero,norm_zero,sum_const_zero,zero_add]
  refine (sum_le_sum (fun i _ => sum_le_sum (fun j _ => coeff_diff (x i) (x j) (y i) (y j)))).trans_eq ?_
  simp only [sum_add_distrib,←mul_sum,←sum_mul]

omit [DecidableEq ι] in
theorem expand_diff (hM : 1 ≤ M) (hx : ∑ i, ‖x i‖ ≤ M) (hy : ∑ i, ‖y i‖ ≤ M)
    (double : Bool) :
    size (expand double x - expand double y) ≤ 2*M * ∑ i, ‖x i-y i‖ := by
  have hd : 0 ≤ ∑ i, ‖x i-y i‖ := sum_nonneg fun _ _ => norm_nonneg _
  unfold expand
  split
  · refine (two_diff x y).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hx hd,mul_le_mul_of_nonneg_right hy hd]
  rw [one_diff]
  exact le_mul_of_one_le_left hd (by linarith)

omit [DecidableEq ι] in
theorem expand_size (hM : 1 ≤ M) (hx : ∑ i, ‖x i‖ ≤ M) (double : Bool) :
    size (expand double x) ≤ M^2 := by
  unfold expand
  split
  · exact (size_two _).trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) hx _)
  rw [size_one]
  exact hx.trans (by nlinarith)

end FCI.Bose.Loss
