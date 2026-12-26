module

public import FCI.BinaryForm
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Nat.Choose.Cast

/-!
# Factorial adjoint of the signed binomial transform
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Cert

def delta (n a p : ℕ) := (diff a (n-a) p : ℝ)

def splitFact (n a : ℕ) : ℝ := (a.factorial:ℝ) * (n-a).factorial

theorem delta_form {n a : ℕ} (ha : a ≤ n) (x y : ℝ) :
    (x-y)^a * (x+y)^(n-a) = ∑ p ∈ range (n+1), x^p*y^(n-p)*delta n a p := by
  have h := diff_form a (n-a) x y
  rw [Nat.add_sub_of_le ha] at h
  exact h

theorem delta_one {n a : ℕ} (ha : a ≤ n) (x : ℝ) :
    (x-1)^a * (x+1)^(n-a) = ∑ p ∈ range (n+1), x^p*delta n a p := by
  simpa only [one_pow,mul_one] using delta_form ha x 1

theorem delta_dual_poly (n : ℕ) (x u : ℝ) :
    (∑ a ∈ range (n+1), u^a * ((-1:ℝ)^a * n.choose a * ((x-1)^a*(x+1)^(n-a)))) =
      ∑ p ∈ range (n+1), x^p * ((-1:ℝ)^p * n.choose p * ((u-1)^p*(u+1)^(n-p))) := by
  have h : (u*(-1)*(x-1)+(x+1))^n = (x*(-1)*(u-1)+(u+1))^n := by ring
  rw [add_pow,add_pow] at h
  refine Eq.trans (sum_congr rfl (fun a _ => ?_)) (h.trans (sum_congr rfl fun p _ => ?_)) <;>
    simp only [mul_pow] <;> ring

theorem delta_dual_choose {n a p : ℕ} (ha : a ≤ n) (hp : p ≤ n) :
    (-1:ℝ)^a * n.choose a * delta n a p = (-1:ℝ)^p * n.choose p * delta n p a := by
  have h (u : ℝ) : (∑ i ∈ range (n+1), u^i * ((-1:ℝ)^i * n.choose i * delta n i p)) =
      (-1:ℝ)^p * n.choose p * ((u-1)^p*(u+1)^(n-p)) := by
    apply unique (f := fun j => ∑ i ∈ range (n+1), u^i *
      ((-1:ℝ)^i * n.choose i * delta n i j))
      (g := fun j => (-1:ℝ)^j * n.choose j * ((u-1)^j*(u+1)^(n-j))) _ hp
    intro x
    rw [← delta_dual_poly]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [delta_one (Nat.le_of_lt_succ (mem_range.mp hi))]
    simp only [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  apply unique (f := fun i => (-1:ℝ)^i * n.choose i * delta n i p)
    (g := fun i => (-1:ℝ)^p * n.choose p * delta n p i) _ ha
  intro u
  rw [h,delta_one hp,mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem delta_dual {n a p : ℕ} (ha : a ≤ n) (hp : p ≤ n) :
    (-1:ℝ)^a * delta n a p * splitFact n p =
      (-1:ℝ)^p * delta n p a * splitFact n a := by
  have h := delta_dual_choose ha hp
  rw [Nat.cast_choose ℝ ha,Nat.cast_choose ℝ hp] at h
  have fac (j : ℕ) : (j.factorial:ℝ) ≠ 0 := by positivity
  field_simp [fac] at h
  unfold splitFact
  linear_combination h

theorem delta_inverse {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    ∑ p ∈ range (n+1), (-1:ℝ)^p * delta n a p * delta n p b =
      if a=b then (-1:ℝ)^a * 2^n else 0 := by
  apply unique (f := fun i => ∑ p ∈ range (n+1), (-1:ℝ)^p * delta n a p * delta n p i)
    (g := fun i => if a=i then (-1:ℝ)^a * 2^n else 0) _ hb
  intro x
  simp only [mul_sum,mul_ite,mul_zero,sum_ite_eq,mem_range,ite_eq_left (Nat.lt_succ_of_le ha)]
  rw [sum_comm]
  have h : (1-x-(1+x))^a * (1-x+(1+x))^(n-a) =
      x^a * ((-1)^a * (2:ℝ)^n) := by
    rw [show 1-x-(1+x) = -1*2*x by ring,show 1-x+(1+x) = 2 by ring,mul_pow,mul_pow,
      show (2:ℝ)^n = 2^a*2^(n-a) by rw [← pow_add,Nat.add_sub_of_le ha]]
    ring
  refine Eq.trans ?_ h
  rw [delta_form ha]
  refine sum_congr rfl fun p hp => ?_
  rw [show 1-x = (-1)*(x-1) by ring,add_comm 1 x,mul_pow]
  have h' := delta_one (Nat.le_of_lt_succ (mem_range.mp hp)) x
  rw [show (-1:ℝ)^p * (x-1)^p * (x+1)^(n-p) = (-1:ℝ)^p*((x-1)^p*(x+1)^(n-p)) by ring,
    h',mul_sum,sum_mul]
  exact sum_congr rfl fun j _ => by ring

theorem delta_orth {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    ∑ p ∈ range (n+1), splitFact n p * delta n a p * delta n b p =
      if a=b then 2^n * splitFact n a else 0 := by
  have h := delta_inverse ha hb
  apply mul_left_cancel₀ (pow_ne_zero b (by norm_num : (-1:ℝ) ≠ 0))
  rw [mul_sum]
  trans (∑ p ∈ range (n+1), (-1:ℝ)^p * delta n a p * delta n p b) * splitFact n b
  · rw [sum_mul]
    refine sum_congr rfl fun p hp => ?_
    linear_combination delta n a p * delta_dual hb (Nat.le_of_lt_succ (mem_range.mp hp))
  rw [h]
  split
  · subst b; ring
  · ring

end FCI.Cert
