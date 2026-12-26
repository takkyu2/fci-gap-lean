module

public import FCI.RootVolume

/-!
# Summing the commutator bound over origins and jump centers
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Box
open Screen

def commWeight (ν l : ℝ) (p : ℕ) (s : ℝ) :=
  (l+2*s)^p * attenuation ν (clearance l s)
def commTotal (ν : ℝ) (p : ℕ) :=
  49*4^4*9^p + 3^p*rootVolume (ν/4) p

theorem commTotal_nn (ν : ℝ) (p : ℕ) : 0 ≤ commTotal ν p :=
  add_nonneg (by positivity) (mul_nonneg (by positivity) (rootVolume_nn ..))

variable {ν l s : ℝ} {L H : ℕ} [NeZero L] [NeZero H]

theorem commWeight_nn (ν : ℝ) (hl : 1 ≤ l) (p : ℕ) (hs : 0 ≤ s) :
    0 ≤ commWeight ν l p s :=
  mul_nonneg (pow_nonneg (by linarith) _) (attenuation_pos ..).le

theorem commWeight_le (hν : 0 < ν) (hl : 1 ≤ l) (p : ℕ) (hs : 0 ≤ s) :
    commWeight ν l p s ≤ (if s ≤ 4*l then (9*l)^p else 0) +
      3^p * (s^p * attenuation (ν/4) s) := by
  have h₀ := zero_le_one.trans hl
  unfold commWeight
  split
  next he =>
    refine le_add_of_le_of_nonneg ?_
      (mul_nonneg (by positivity) (mul_nonneg (by positivity) (attenuation_pos ..).le))
    exact (mul_le_of_le_one_right (by positivity)
      (attenuation_le hν.le (clearance_nn ..))).trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  next he =>
    rw [zero_add,← mul_assoc,← mul_pow]
    refine mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _)
      ?_ (attenuation_pos ..).le (by positivity)
    rw [attenuation,attenuation,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left
      (show s/4 ≤ clearance l s from le_trans (by linarith : s/4 ≤ s/2-l) (le_max_right _ _)) hν.le]

theorem root_disk_size (x : Cell L H) (hl : 1 ≤ l) :
    ((univ.filter (fun y => rootDist x y ≤ 4*l)).card:ℝ) ≤ 49*(4*l)^4 := by
  have hs : univ.filter (fun y => rootDist x y ≤ 4*l) ⊆ inside x ((4*l)^2) :=
    fun y hy => mem_filter.mpr ⟨mem_univ _,by
      rw [← rootDist_sq]; exact pow_le_pow_left₀ (rootDist_nn ..) (mem_filter.mp hy).2 _⟩
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ((inside_card x
    (one_le_pow₀ (by linarith : 1 ≤ 4*l))).trans_eq ?_)
  rw [← pow_mul]

theorem commWeight_sum (hν : 0 < ν) (hl : 1 ≤ l) (p : ℕ) (x : Cell L H) :
    ∑ y, commWeight ν l p (rootDist x y) ≤ commTotal ν p * l^(p+4) := by
  have hl' := zero_le_one.trans hl
  refine (sum_le_sum (s := univ) fun y _ => commWeight_le hν hl p (rootDist_nn x y)).trans ?_
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_right (root_disk_size x hl) (by positivity))
    (mul_le_mul_of_nonneg_left (rootVolume_sum (div_pos hν (by norm_num)) p x)
      (by positivity))).trans ?_
  rw [commTotal,add_mul,mul_pow,mul_pow,pow_add]
  exact add_le_add (le_of_eq (by ring)) (le_mul_of_one_le_right
    (mul_nonneg (by positivity) (rootVolume_nn ..))
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hl) (one_le_pow₀ hl)))

end FCI.Box
