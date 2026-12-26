module

public import FCI.GridDisk
public import FCI.WeightedDeficit

/-!
# A quantitative Jensen surplus, after charging the removed particles
-/

@[expose] public section
noncomputable section
open Finset Real Metric
namespace FCI.Grid
open _root_.FCI.Frame

def mass (c : ℂ) (n : ℕ) := ∑ z ∈ disk c (radius n), mix c n z

theorem one_shell (c : ℂ) {j n : ℕ} (hj : j ∈ shells n) :
    ((j:ℝ)-3)*D^2 ≤ ∑ z ∈ disk c (radius n), increment (dist c (Z z)) D j := by
  classical
  let U := disk c (radius n)
  have h : ∀ s, dist c (0+Z (turn 1 1 s)) ≤ span 1 1 * (100*n:ℕ) →
      0+Z (turn 1 1 s) ∈ U.image Z := by
    intro s hs
    rw [zero_add] at *
    exact mem_image.mpr ⟨_,mem_disk.mpr hs,rfl⟩
  have ht := grid_count (mem_range.mpr (mem_shells.mp hj).2) h
  rw [sum_image Z_injective.injOn] at ht
  simpa only [Nat.cast_one,mul_one,D,U] using ht

theorem mass_lower (c : ℂ) {n : ℕ} (hn : 1000 ≤ n) :
    999/1000 * (radius n)^2 / 2 ≤ mass c n := by
  have h := sum_le_sum fun j hj => one_shell c (n := n) (j := j) hj
  rw [← sum_mul,shells,sum_Ico_eq_sub _ (by omega),grid_sum,grid_sum] at h
  unfold mass mix
  rw [sum_comm]
  apply le_trans _ h
  rw [radius,mul_pow]
  push_cast
  have hn' : (1000:ℝ) ≤ n := by exact_mod_cast hn
  rw [show 999/1000 * (D^2 * (100*(n:ℝ))^2)/2 =
      (999/1000 * (100*(n:ℝ))^2/2)*D^2 by ring]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  nlinarith

def ceiling (b : Scan) (n : ℕ) := (b.p + 1/200:ℝ) * (radius n)^2 / 2

theorem large {n : ℕ} (hn : 1000 ≤ n) : 100000 ≤ radius n := by
  have hn' : (1000:ℝ) ≤ n := by exact_mod_cast hn
  rw [radius]
  push_cast
  nlinarith [D_gt]

theorem unit_le (b : Scan) {n : ℕ} (hn : 1000 ≤ n) : 1 ≤ ceiling b n := by
  have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100000) (large hn) 2
  cases b <;> norm_num [ceiling,Scan.p] <;> linarith

theorem room (b : Scan) (c : ℂ) {n : ℕ} (hn : 1000 ≤ n) :
    ceiling b n ≤ (b.p+1/100:ℝ) * mass c n := by
  have ht := mass_lower c hn
  cases b <;> norm_num [ceiling,Scan.p] <;> linarith [sq_nonneg (radius n)]

theorem net (b : Scan) (c : ℂ) {n : ℕ} (hn : 1000 ≤ n) :
    (radius n)^2/300 + (∑ j ∈ shells n, factor j) * b.p ≤ mass c n / 120 := by
  have ht := mass_lower c hn
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100000) (large hn) 2
  have he := factors (n := n) (by omega)
  cases b <;> norm_num [Scan.p] <;> linarith

theorem boundary_budget (b : Scan) {c : ℂ} {n : ℕ} (hc : 2000*‖c‖ ≤ radius n)
    {z : ℂ} (hz : z ∈ sphere c |radius n|) :
    b.p * ‖z‖^2 ≤ 2 * ceiling b n := by
  have hr := (by positivity : 0 ≤ 2000*‖c‖).trans hc
  have hs := mem_sphere.mp hz
  rw [abs_of_nonneg hr,dist_eq_norm] at hs
  have hh : ‖z‖ ≤ 2001/2000 * radius n := by linarith [norm_le_norm_sub_add z c]
  have ht := pow_le_pow_left₀ (norm_nonneg _) hh 2
  cases b <;> norm_num [Scan.p,ceiling] <;> linarith [sq_nonneg (radius n)]

end FCI.Grid
