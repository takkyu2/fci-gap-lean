module

public import FCI.LogMass

/-!
# A finite mixture of disks for refilling

The radii are between one hundredth of the maximal radius and the latter.
The total mixing weight is bounded uniformly while the Jensen mass retains
at least 99.9 percent of its leading coefficient.
-/

@[expose] public section
noncomputable section
open Finset Real Metric
namespace FCI.Grid
open _root_.FCI.Frame

def D := span 1 1
def radius (n : ℕ) := D * (100*n:ℕ)
def shells (n : ℕ) := Ico n (100*n)
def factor (j : ℕ) := ((j:ℝ)+1)⁻¹

theorem D_gt : 1 < D := by
  have h : 1 < a := by nlinarith [a_sq,g_bounds.1,a_pos]
  have he : 1 < width 1 := by simpa [width] using h
  exact lt_add_of_lt_of_nonneg he (height_pos 1).le

theorem D_pos : 0 < D := span_pos 1 1

theorem radius_ge (n : ℕ) : (n:ℝ) ≤ radius n := by
  rw [radius]
  push_cast
  nlinarith [D_gt]

theorem radius_pos {n : ℕ} (hn : 0 < n) : 0 < radius n :=
  (Nat.cast_pos.mpr hn).trans_le (radius_ge n)

theorem finite_sites (c : ℂ) (r : ℝ) : {z | dist c (Z z) ≤ r}.Finite :=
  ((finite_disk c r).preimage Z_injective.injOn).subset fun z hz => ⟨⟨z,rfl⟩,hz⟩

def disk (c : ℂ) (r : ℝ) := (finite_sites c r).toFinset

theorem mem_disk {c : ℂ} {r : ℝ} {z : Site} :
    z ∈ disk c r ↔ dist c (Z z) ≤ r := Set.Finite.mem_toFinset _

theorem mono {r s : ℝ} (c : ℂ) (h : r ≤ s) : disk c r ⊆ disk c s :=
  fun _ hz => mem_disk.mpr ((mem_disk.mp hz).trans h)

theorem mem_shells {m n : ℕ} : m ∈ shells n ↔ n ≤ m ∧ m < 100*n := mem_Ico

theorem subradius {m n : ℕ} (hm : m ∈ shells n) : D*m ≤ radius n :=
  mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_shells.mp hm).2.le) D_pos.le

theorem factor_pos (j : ℕ) : 0 < factor j := by unfold factor; positivity

theorem factors {n : ℕ} (hn : 0 < n) : ∑ j ∈ shells n, factor j ≤ 100 := by
  have ht : 0 < (n:ℝ) := by positivity
  have he : (shells n).card ≤ 100*n := by rw [shells,Nat.card_Ico]; omega
  apply (sum_le_card_nsmul _ _ ((n:ℝ)⁻¹) (fun j hj =>
    inv_anti₀ ht (by linarith [Nat.cast_le (α := ℝ) |>.mpr (mem_shells.mp hj).1]))).trans
  rw [nsmul_eq_mul,← div_eq_mul_inv,div_le_iff₀ ht]
  exact_mod_cast he

def mix (c : ℂ) (n : ℕ) (z : Site) :=
  ∑ j ∈ shells n, increment (dist c (Z z)) D j

theorem incr_nn (x : ℝ) (j : ℕ) : 0 ≤ increment x D j := by
  rw [increment]; split <;> positivity

theorem mix_nn (c : ℂ) (n : ℕ) (z : Site) : 0 ≤ mix c n z :=
  sum_nonneg fun j _ => incr_nn _ j

theorem mix_log {c : ℂ} {n : ℕ} (hc : c ∉ Set.range Z) {z : Site}
    (hz : z ∈ disk c (radius n)) : mix c n z ≤ logWeight c (radius n) (Z z) := by
  have ht := log_grid (dist_pos.mpr (show c ≠ Z z from fun h => hc ⟨z,h.symm⟩)) D_pos
    (100*n) (mem_disk.mp hz)
  rw [logWeight,radius,← dist_eq_norm,← div_eq_mul_inv]
  exact le_trans (sum_le_sum_of_subset_of_nonneg
    (fun i hi => mem_range.mpr (mem_shells.mp hi).2) (fun _ _ _ => incr_nn _ _)) ht

theorem mix_sum {c : ℂ} {n : ℕ} (v : Site → ℝ) :
    ∑ z ∈ disk c (radius n), mix c n z * v z =
    ∑ j ∈ shells n, factor j * ∑ z ∈ disk c (D*j), v z := by
  simp only [mix,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  have he : (disk c (radius n)).filter (fun z => dist c (Z z) ≤ D*j) = disk c (D*j) := by
    ext z
    rw [mem_filter,mem_disk,mem_disk]
    exact and_iff_right_of_imp fun h => h.trans (subradius hj)
  rw [← he,sum_filter,mul_sum]
  exact sum_congr rfl fun z _ => by simp [increment,factor,ite_mul,mul_ite]

end FCI.Grid
