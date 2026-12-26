module

public import FCI.QuarticOrth

/-!
# Reversal of spectators and the exact zero-center coefficient
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Cert

theorem delta_max {n p : ℕ} (hp : p ≤ n) :
    delta n n p = (-1:ℝ)^(n-p) * n.choose p := by
  refine unique (n := n) (f := delta n n)
    (g := fun i => (-1:ℝ)^(n-i) * n.choose i) ?_ hp
  intro x
  rw [← delta_one le_rfl,Nat.sub_self,pow_zero,mul_one,sub_eq_add_neg,add_pow]
  exact sum_congr rfl fun _ _ => by ring

theorem delta_flip {n a p : ℕ} (ha : a ≤ n) (hp : p ≤ n) :
    delta n a (n-p) = (-1:ℝ)^a * delta n a p := by
  refine unique (n := n) (f := fun i => delta n a (n-i))
    (g := fun i => (-1:ℝ)^a * delta n a i) ?_ hp
  intro x
  have h := delta_form ha 1 x
  simp only [one_pow,one_mul,show 1-x = -1*(x-1) by ring,
    add_comm 1 x,mul_pow,mul_assoc,delta_one ha] at h
  rw [← sum_range_reflect]
  simp only [Nat.add_sub_cancel]
  refine Eq.trans ?_ (h.symm.trans ?_)
  · refine sum_congr rfl fun i hi => ?_
    rw [Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem rot_flip {T d r p j k : ℕ} (h : p+j+k = T) :
    rot T d r p k = (-1:ℝ)^r * rot T d r p j := by
  rw [rot,rot]
  split
  · rw [show k = T-p-j by omega,delta_flip (show r ≤ T-p by omega) (show j ≤ T-p by omega)]
    ring
  · ring

theorem sign_join {r j k : ℕ} (hr : r ≤ j+k) :
    (-1:ℝ)^k * (-1)^j = (-1)^(j+k-r)*(-1)^r := by
  rw [← pow_add,← pow_add,Nat.sub_add_cancel hr,add_comm]

theorem center_factor {D p j r : ℕ} (hp : p+j ≤ D) (hr : p+r ≤ D) :
    (-1:ℝ)^(D-p-j) * delta (D-p) j r =
      (p.factorial:ℝ) * splitFact (D-p) j * rot D D r p j / splitFact D r := by
  have hj : j ≤ D-p := by omega
  have hs : r ≤ D-p := by omega
  have hu : p ≤ D-r := by omega
  have hf (i : ℕ) : (i.factorial:ℝ) ≠ 0 := by positivity
  have he := delta_dual hs hj
  rw [rot,ite_eq_left hr,delta_max hu,Nat.cast_choose ℝ hu]
  simp only [splitFact,show D-r-p = D-p-r by omega] at he ⊢
  field_simp [hf]
  have hh : (-1:ℝ)^(D-p-j) * (-1)^r = (-1)^(D-p-r) * (-1)^j := by
    rw [← pow_add,← pow_add]
    have hu' : (-1:ℝ)^(D-p-j+r+2*j) = (-1)^(D-p-r+j+2*r) := by
      rw [show D-p-j+r+2*j = D-p-r+j+2*r by omega]
    simpa only [pow_add _ _ (2*j),pow_add _ _ (2*r),pow_mul,neg_one_sq,one_pow,mul_one] using hu'
  apply mul_left_cancel₀ (pow_ne_zero r (by norm_num : (-1:ℝ) ≠ 0))
  linear_combination -(-1:ℝ)^(D-p-r) * he +
    delta (D-p) j r * (r.factorial:ℝ) * (D-p-r).factorial * hh

theorem center_expansion {D : ℕ} {i : Index₂} (hi : i ∈ orders D) (a b : ℝ) :
    (a/2)^i.1*((-a+2*b)/4)^i.2*((-a-2*b)/4)^(D-i.1-i.2) =
      ∑ r ∈ range (D+1), b^r * a^(D-r) *
        (u D r / 4^D * jointFact D i * rot D D r i.1 i.2) := by
  obtain ⟨p,j⟩ := i
  have hp : p+j ≤ D := orders_mem.mp hi
  dsimp only
  rw [← sum_subset (range_mono (show D-p+1 ≤ D+1 by omega)) (by
    intro r _ hn
    have h : ¬ p+r ≤ D := by simp only [mem_range] at hn; omega
    simp [rot,h])]
  have hc := delta_form (show j ≤ D-p by omega) (2*b) a
  have hv : (a/2)^p*((-a+2*b)/4)^j*((-a-2*b)/4)^(D-p-j) =
      (2^p*a^p/4^D * (-1)^(D-p-j)) *
        ((2*b-a)^j * (2*b+a)^(D-p-j)) := by
    have h₁ : (4:ℝ)^D = 4^p*4^j*4^(D-p-j) := by
      rw [← pow_add,← pow_add,show p+j+(D-p-j)=D by omega]
    have h₂ : (4:ℝ)^p = 2^p * 2^p := by rw [← mul_pow]; norm_num
    rw [h₁,h₂,show -a+2*b = 2*b-a by ring,show -a-2*b = -1*(2*b+a) by ring]
    simp only [div_pow,mul_pow]
    field_simp
  rw [hv,hc,mul_sum]
  refine sum_congr rfl fun r hr => ?_
  have h : p+r ≤ D := by simp only [mem_range] at hr; omega
  have he := center_factor hp h
  rw [mul_pow,show D-r = p+(D-p-r) by omega,pow_add,u,jointFact]
  dsimp only
  linear_combination (2:ℝ)^p*a^p/4^D * (2^r*b^r*a^(D-p-r)) * he

end FCI.Cert
