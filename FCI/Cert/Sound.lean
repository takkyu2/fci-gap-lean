module

public import FCI.Cert.Four
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Soundness of the four-body checker

The integer certificate supplies a Gram matrix and vectors annihilated by
every contact row. Only the restriction to the row span is asserted to be
positive. A residual with strict diagonal dominance absorbs integer rounding.
-/

@[expose] public section
noncomputable section
open Finset

namespace FCI.Cert

def form (n : ℕ) (M : Table) (x : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range n, ∑ j ∈ range n, (M i j : ℝ) * x i * x j

def lin (n : ℕ) (v : List Int) (x : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range n, (entry v i : ℝ) * x i

def space (d : Nat) : Submodule ℝ (ℕ → ℝ) :=
  Submodule.span ℝ {x | ∃ a b c e : ℕ, a < b ∧ b < c ∧ c < e ∧ a+b+c+e = d+1 ∧
    x = fun i => (contact d a b c e i : ℝ)}

/-- The statement about the *actual* integer contact form. -/
def nonnegative (d : ℕ) : Prop :=
  ∀ x ∈ space d, 0 ≤ form (dim d) (four rows d) x

lemma and_bool {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  simpa only [Bool.and_eq_true] using h

lemma of_allN {n : ℕ} {p : ℕ → Bool} (h : allN n p = true)
    {i : ℕ} (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allN, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he|hl
    · exact he.symm ▸ h.2
    · exact ih h.1 hl

lemma isum_real (n : ℕ) (f : ℕ → Int) :
    (isum n f : ℝ) = ∑ i ∈ range n, (f i : ℝ) := by
  induction n with
  | zero => simp [isum]
  | succ n ih => rw [isum, Int.cast_add, ih, sum_range_succ]

lemma orthogonal {d : Nat} {v : List Int} (h : orthCheck d v = true)
    {x : ℕ → ℝ} (hx : x ∈ space d) : lin (dim d) v x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,b,c,e,hab,hbc,hce,hs,rfl⟩ := hx
    unfold orthCheck at h
    have ha := of_allN h (show a < d/4+1 by omega)
    have hb := of_allN ha (show b < d/3+1 by omega)
    have hc := of_allN hb (show c < d/2+1 by omega)
    have he : d+1-a-b-c = e := by omega
    simp only [he, hab, hbc, hce, and_self, ite_true, beq_iff_eq] at hc
    have hi := congrArg (fun z : Int => (z : ℝ)) hc
    simp only [isum_real, Int.cast_zero, Int.cast_mul] at hi
    simpa only [lin, mul_comm] using hi
  | zero => simp [lin]
  | add x y _ _ hx hy =>
    simp only [lin, Pi.add_apply, mul_add, sum_add_distrib]
    rw [show ∑ i ∈ range (dim d), (entry v i : ℝ) * x i = 0 from hx, zero_add]
    exact hy
  | smul a x _ hx =>
    simp only [lin, Pi.smul_apply, smul_eq_mul, mul_left_comm (entry v _ : ℝ) a, ← mul_sum]
    exact mul_eq_zero_of_right a hx

lemma gram_cons (n : Nat) (v : List Int) (l : List (List Int)) (x : ℕ → ℝ) :
    form n (gram (v::l)) x = (lin n v x)^2 + form n (gram l) x := by
  have he : ∀ i j, (gram (v::l) i j : ℝ) * x i * x j =
      ((entry v i : ℝ) * x i) * ((entry v j : ℝ) * x j) + (gram l i j : ℝ)*x i*x j := by
    intro i j
    simp only [gram, total, Int.cast_add, Int.cast_mul]
    ring
  simp only [form, he, sum_add_distrib, lin, sq, sum_mul, mul_sum]
  rw [sum_comm (s := range n) (t := range n)]

lemma gram_nonneg (n : Nat) (l : List (List Int)) (x : ℕ → ℝ) :
    0 ≤ form n (gram l) x := by
  induction l with
  | nil => simp [form, gram, total]
  | cons v l ih => rw [gram_cons]; exact add_nonneg (sq_nonneg _) ih

lemma penalty_zero {d : Nat} (l : List (List Int)) (h : l.all (orthCheck d) = true)
    {x : ℕ → ℝ} (hx : x ∈ space d) : form (dim d) (gram l) x = 0 := by
  induction l with
  | nil => simp [form, gram, total]
  | cons v l ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [gram_cons, orthogonal h.1 hx, ih h.2]
    norm_num

def lower (R : Table) (i j : Nat) : ℝ :=
  if i = j then R i i else -|(R i j : ℝ)|

lemma lower_pair (R : Table) (x : ℕ → ℝ) (i j : Nat) :
    lower R i j * x i ^ 2 + lower R j i * x j ^ 2 ≤
        2 * ((R i j : ℝ) * x i * x j) ∨ R i j ≠ R j i := by
  by_cases he : R i j = R j i
  · left
    by_cases hij : i = j
    · subst j; simp only [lower, ite_true]; exact le_of_eq (by ring)
    · simp only [lower, ite_eq_right hij, ite_eq_right (Ne.symm hij), ← he]
      rcases le_total 0 (R i j : ℝ) with hp|hn
      · rw [abs_of_nonneg hp]
        nlinarith [mul_nonneg hp (sq_nonneg (x i+x j))]
      · rw [abs_of_nonpos hn]
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg (x i-x j))]
  · exact Or.inr he

lemma lower_sum {n : ℕ} {R : Table} (h : diagCheck n R = true)
    (i : ℕ) (hi : i ∈ range n) : 0 < ∑ j ∈ range n, lower R i j := by
  have hd := (and_bool (of_allN h (mem_range.mp hi))).2
  have ht := (Int.cast_lt (R := ℝ)).mpr (of_decide_eq_true hd)
  rw [isum_real] at ht
  have he (j : Nat) : lower R i j =
      (if i = j then (R i i : ℝ) else 0) -
       ((if i = j then (0:Int) else ((R i j).natAbs:Int)) : ℝ) := by
    by_cases hij : i = j
    · simp [lower, hij]
    · have hna : ((R i j).natAbs:Int) = |R i j| := (R i j).abs_eq_natAbs.symm
      simp [lower, hij, hna]
  simp only [he, sum_sub_distrib]
  rw [sum_ite_eq, ite_eq_left hi]
  apply sub_pos.mpr
  simpa only [apply_ite Int.cast] using ht

lemma diag_sound {n : ℕ} {R : Table} (h : diagCheck n R = true) (x : ℕ → ℝ) :
    0 ≤ form n R x := by
  have hh : 0 ≤ ∑ i ∈ range n, ∑ j ∈ range n, lower R i j * x i ^ 2 := by
    apply sum_nonneg
    intro i hi
    rw [← sum_mul]
    exact mul_nonneg (lower_sum h i hi).le (sq_nonneg _)
  have hu : ∑ i ∈ range n, ∑ j ∈ range n,
      (lower R i j * x i ^ 2 + lower R j i * x j ^ 2) ≤
      ∑ i ∈ range n, ∑ j ∈ range n, 2 * ((R i j : ℝ) * x i * x j) := by
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    have he : R i j = R j i :=
      eq_of_beq (of_allN (and_bool (of_allN h (mem_range.mp hi))).1
        (mem_range.mp hj))
    exact (lower_pair R x i j).resolve_right (not_not.mpr he)
  simp only [sum_add_distrib, ← mul_sum] at hu
  have ht : 0 ≤ ∑ i ∈ range n, ∑ j ∈ range n, lower R j i * x j ^ 2 := by
    rw [sum_comm]; exact hh
  unfold form
  linarith

theorem sound {d : ℕ} {w : Witness} (h : checked d w = true) : nonnegative d := by
  rw [checked, Bool.and_eq_true] at h
  intro x hx
  have hr := diag_sound h.2 x
  have hz := penalty_zero _ h.1 hx
  have hg := gram_nonneg (dim d) w.gram x
  have he : form (dim d) (rest (four rows d) w) x =
      form (dim d) (four rows d) x + (w.mult : ℝ) * form (dim d) (gram w.nulls) x -
      form (dim d) (gram w.gram) x := by
    simp only [form, rest, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, mul_sum, mul_assoc]
  rw [he, hz, mul_zero, add_zero] at hr
  exact hg.trans (sub_nonneg.mp hr)

end FCI.Cert
