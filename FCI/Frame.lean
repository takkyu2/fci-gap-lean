module

public import FCI.FrameTail
import Mathlib.Tactic.IntervalCases

/-!
# Direct analytic proof of (O3)

The series and its absolute sum are both over all of ℤ². No sampling of
momenta or interval table is involved.
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Frame

def off (z : Site) := if z = (0,0) then 0 else |coefficient z|

def d := ∑' z, off z

def near : Finset Site :=
  {(0,0), (1,1), (-1,-1), (2,-1), (-2,1), (1,-2), (-1,2),
   (2,0), (-2,0), (0,2), (0,-2), (2,-2), (-2,2)}

theorem small {z : Site} (hz : z ∉ near) (hm : m z < 7) : m z = 1 := by
  have aux (n : ℤ) (h : 3*(n.natAbs:ℤ)^2 ≤ 4*(m z:ℤ)) : -2 ≤ n ∧ n ≤ 2 := by
    have ha : (m z:ℤ) ≤ 6 := by omega
    rw [Int.natAbs_sq] at h
    constructor <;> nlinarith
  obtain ⟨ha,hb⟩ := aux z.1 (coordinate z).1
  obtain ⟨hc,hd⟩ := aux z.2 (coordinate z).2
  obtain ⟨i,j⟩ := z
  dsimp only at ha hb hc hd
  interval_cases i <;> interval_cases j <;>
    first | decide | exact False.elim (hz (by decide)) | norm_num [m] at hm

theorem abs_coefficient (z : Site) : |coefficient z| = |1-(m z:ℝ)| * q^(m z) := by
  have h : |parity z| = 1 := by unfold parity; split <;> norm_num
  rw [coefficient, abs_mul, abs_mul, h, one_mul, abs_of_pos (pow_pos q_pos _)]

theorem outside (z : Site) (h : z ∉ near) : |coefficient z| ≤ major z := by
  rw [abs_coefficient]
  rcases le_or_gt 7 (m z) with hm | hm
  · exact tail_bound hm
  · simpa [small h hm] using major_nonneg z

set_option maxHeartbeats 1400000 in
theorem off_near : ∑ z ∈ near, off z = 12*q^3 + 18*q^4 := by
  norm_num [near, sum_insert, off, abs_coefficient, m]
  ring

set_option maxHeartbeats 1800000 in
theorem term_near (x y : ℝ) : ∑ z ∈ near, term x y z = 1 + core x y := by
  norm_num [near, sum_insert, term, coefficient, parity, m, core, shell3, shell4]
  have neg (a b : ℝ) : cos (-a - b) = cos (a+b) := by
    rw [show -a-b= -(a+b) by ring, cos_neg]
  have rev (a b : ℝ) : cos (-a + b) = cos (a-b) := by
    rw [show -a+b= -(a-b) by ring, cos_neg]
  simp only [neg, rev, ← sub_eq_add_neg, mul_sub]
  ring

theorem control (f : Site → ℝ) (hf : ∀ z, |f z| ≤ |coefficient z|) :
    Summable f ∧ |(∑' z, f z) - ∑ z ∈ near, f z| ≤ 6*q^7 * (15/2 * (15/2)) := by
  let u := fun z => if z ∈ near then f z else 0
  have he : HasSum u (∑ z ∈ near, f z) := by
    have hp : ∑ z ∈ near, u z = ∑ z ∈ near, f z := by
      exact sum_congr rfl fun z h => ite_eq_left h
    rw [← hp]
    exact hasSum_sum_of_ne_finset_zero fun z h => ite_eq_right h
  have h : ∀ z, ‖f z - u z‖ ≤ major z := by
    intro z
    by_cases h : z ∈ near
    · simpa [u,h] using major_nonneg z
    · simpa [u,h] using (hf z).trans (outside z h)
  have hg := (Summable.of_norm_bounded major_sum.summable h).hasSum
  have ha : HasSum f ((∑' z, (f z - u z)) + ∑ z ∈ near, f z) := by
    simpa only [sub_add_cancel] using hg.add he
  constructor
  · exact ha.summable
  · rw [ha.tsum_eq, add_sub_cancel_right, ← Real.norm_eq_abs]
    exact hg.norm_le_of_bounded major_sum h

theorem term_le (x y : ℝ) (z : Site) : |term x y z| ≤ |coefficient z| := by
  rw [term, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

theorem off_le (z : Site) : |off z| ≤ |coefficient z| := by
  unfold off
  split <;> simp

theorem abs_sum : Summable fun z => |coefficient z| := by
  exact (control _ (fun z => le_of_eq (abs_abs (coefficient z)))).1

theorem term_sum (x y : ℝ) : Summable (term x y) := (control _ (term_le x y)).1

theorem price : d < 66/1000 := by
  obtain ⟨_,hu⟩ := abs_le.mp (control _ off_le).2
  rw [off_near] at hu
  unfold d
  linarith [pow_le_pow_left₀ q_pos.le q_bounds.2.le 3,
    pow_le_pow_left₀ q_pos.le q_bounds.2.le 4, pow_le_pow_left₀ q_pos.le q_bounds.2.le 7]

theorem uniform (x y : ℝ) : 967/1000 < F x y ∧ F x y < 106/100 := by
  have h := (control _ (term_le x y)).2
  rw [term_near] at h
  obtain ⟨hl,hu⟩ := abs_le.mp h
  obtain ⟨hl',hu'⟩ := limits x y
  unfold F
  constructor <;> linarith [pow_le_pow_left₀ q_pos.le q_bounds.2.le 3,
    pow_le_pow_left₀ q_pos.le q_bounds.2.le 4, pow_le_pow_left₀ q_pos.le q_bounds.2.le 7]

theorem positive (x y : ℝ) : 0 < F x y :=
  lt_trans (by norm_num) (uniform x y).1

end FCI.Frame
