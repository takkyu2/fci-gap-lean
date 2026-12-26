module

public import FCI.Cert.Retained
public import Mathlib.Algebra.CharZero.Infinite
public import FCI.Cert.Coefficients
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# Homogeneous binary forms in the contact certificate
-/

@[expose] public section
noncomputable section
open Finset Polynomial
namespace FCI.Cert

def binary (c : ℝ) (a b p : ℕ) := ∑ k ∈ range (min p a+1),
  c^(a-k) * a.choose k * b.choose (p-k)

theorem binary_coeff (c y : ℝ) (a b p : ℕ) :
    ((X+C (c*y))^a * (X+C y)^b).coeff p = binary c a b p * y^(a+b-p) := by
  have h := Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => ((X+C (c*y))^a).coeff i * ((X+C y)^b).coeff j) p
  rw [Polynomial.coeff_mul,h,
    binary,sum_mul]
  simp only [coeff_X_add_C_pow]
  rw [← sum_subset (range_mono (Nat.succ_le_succ (min_le_left p a)))]
  · refine sum_congr rfl fun k hk => ?_
    simp only [mem_range] at hk
    by_cases h : p-k ≤ b
    · rw [mul_pow,show a+b-p = a-k+(b-(p-k)) by omega,pow_add]
      ring
    · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]
  · intro k hk hn
    simp only [mem_range] at hk hn
    simp [Nat.choose_eq_zero_of_lt (show a < k by omega)]

theorem binary_form (c x y : ℝ) (a b : ℕ) :
    (x+c*y)^a*(x+y)^b = ∑ p ∈ range (a+b+1), x^p*y^(a+b-p)*binary c a b p := by
  have hn : ((X+C (c*y))^a * (X+C y)^b).natDegree < a+b+1 :=
    lt_of_le_of_lt natDegree_mul_le (by simp only [natDegree_pow,natDegree_X_add_C,mul_one]; omega)
  have h := eval_eq_sum_range' hn x
  simp only [eval_mul,eval_pow,eval_add,eval_X,eval_C,binary_coeff] at h
  rw [h]
  exact sum_congr rfl fun _ _ => by ring

theorem I₃_form {z T : ℕ} (hz : z ≤ T) (x y : ℝ) :
    (x-2*y)^z*(x+y)^(T-z) = ∑ p ∈ range (T+1), x^p*y^(T-p)*I₃ z T p := by
  have he := binary_form (-2) x y z (T-z)
  rw [Nat.add_sub_of_le hz,neg_mul,← sub_eq_add_neg] at he
  rw [he]
  simp only [I₃,isum_real,Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_neg,
    Int.cast_ofNat,binom_eq,binary]

theorem diff_form (a b : ℕ) (x y : ℝ) :
    (x-y)^a*(x+y)^b = ∑ p ∈ range (a+b+1), x^p*y^(a+b-p)*diff a b p := by
  have he := binary_form (-1) x y a b
  rw [neg_one_mul,← sub_eq_add_neg] at he
  rw [he]
  simp only [diff,isum_real,Int.cast_mul,Int.cast_natCast,apply_ite Int.cast,Int.cast_neg,
    Int.cast_one,binom_eq,binary,neg_one_pow_eq_ite,Nat.even_iff]

theorem unique {n : ℕ} {f g : ℕ → ℝ}
    (h : ∀ x : ℝ, ∑ i ∈ range (n+1), x^i*f i = ∑ i ∈ range (n+1), x^i*g i)
    {p : ℕ} (hp : p ≤ n) : f p = g p := by
  let A (u : ℕ → ℝ) := ∑ i ∈ range (n+1), monomial i (u i)
  have ha (u : ℕ → ℝ) (x : ℝ) : (A u).eval x = ∑ i ∈ range (n+1), x^i*u i := by
    simp only [A,eval_finsetSum,eval_monomial,mul_comm]
  have ht : A f = A g := Polynomial.funext fun x => by rw [ha,ha,h]
  have hb (u : ℕ → ℝ) : (A u).coeff p = u p := by
    change lcoeff ℝ p (A u) = _
    unfold A
    rw [map_sum,sum_eq_single_of_mem p (mem_range.mpr (Nat.lt_succ_of_le hp))]
    · exact coeff_monomial_same _ _
    · exact fun i _ hi => coeff_monomial_of_ne _ (Ne.symm hi)
  rw [← hb f,← hb g,ht]

end FCI.Cert
