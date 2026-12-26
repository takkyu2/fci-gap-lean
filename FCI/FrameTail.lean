module

public import FCI.FrameCore
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# An absolutely summable majorant for the triangular lattice tail

No cutoff enters the definition of the symbol. The majorant factors into two
one-dimensional geometric series and also bounds the coefficient norm.
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Frame

theorem m_cast (z : Site) : (m z : ℤ) = z.1^2 + z.1*z.2 + z.2^2 := by
  apply Int.toNat_of_nonneg
  nlinarith [sq_nonneg (z.1+z.2), sq_nonneg z.1, sq_nonneg z.2]

theorem coordinate (z : Site) :
    3*(z.1.natAbs:ℤ)^2 ≤ 4*(m z:ℤ) ∧ 3*(z.2.natAbs:ℤ)^2 ≤ 4*(m z:ℤ) := by
  rw [m_cast, Int.natAbs_sq, Int.natAbs_sq]
  constructor <;> nlinarith [sq_nonneg (z.1+2*z.2), sq_nonneg (2*z.1+z.2)]

theorem beyond {z : Site} (hz : 7 ≤ m z) :
    (z.1.natAbs-3) + (z.2.natAbs-3) ≤ m z - 7 := by
  have axis (u : ℕ) (h : 3*(u:ℤ)^2 ≤ 4*(m z:ℤ)) :
      2*(u-3) ≤ m z-7 := by
    by_cases hu : u ≤ 3
    · omega
    have : (4:ℤ) ≤ (u:ℤ) := by omega
    have hh : 8*(u:ℤ)+4 ≤ 4*(m z:ℤ) := by nlinarith
    omega
  have h := axis _ (coordinate z).1
  have k := axis _ (coordinate z).2
  omega

def taper (i : ℤ) : ℝ := (1/5:ℝ)^(i.natAbs-3)

theorem taper_sum : HasSum taper (15/2) := by
  have h : HasSum (fun n : ℕ => taper n) (17/4) := by
    have a : HasSum (fun n : ℕ => taper (↑(n+3 : ℕ))) (1-1/5:ℝ)⁻¹ := by
      simpa only [taper, Int.natAbs_natCast, Nat.add_sub_cancel] using
        (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/5) (by norm_num))
    have b := (hasSum_nat_add_iff (f := fun n : ℕ => taper n) 3).mp a
    norm_num [sum_range_succ, taper] at b ⊢
    exact b
  have k : HasSum (fun n : ℕ => taper (-↑n)) (17/4) := by simpa [taper] using h
  have t := HasSum.of_nat_of_neg (f := taper) h k
  norm_num [show taper 0 = 1 by norm_num [taper]] at t
  exact t

def major (z : Site) := 6*q^7 * (taper z.1 * taper z.2)

theorem major_sum : HasSum major (6*q^7 * (15/2 * (15/2))) := by
  have h : 0 ≤ taper := by intro i; change 0 ≤ (1/5:ℝ)^(i.natAbs-3); positivity
  exact (taper_sum.mul taper_sum
    (taper_sum.summable.mul_of_nonneg taper_sum.summable h h)).mul_left _

theorem q_pos : 0 < q := Real.exp_pos _

theorem major_nonneg (z : Site) : 0 ≤ major z := by
  have := q_pos
  unfold major taper
  positivity

theorem controlled {n : ℕ} (hn : 7 ≤ n) :
    ((n:ℝ)-1)*q^n ≤ 6*q^7 * (1/5)^(n-7) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hq := q_pos
    have ht : (7:ℝ) ≤ n := by exact_mod_cast hn
    have hi : (n:ℝ)*q ≤ ((n:ℝ)-1)*(1/5) := by nlinarith [q_bounds.2]
    rw [show n+1-7=n-7+1 by omega, pow_succ q, pow_succ (1/5:ℝ), ← mul_assoc]
    push_cast
    linarith [mul_le_mul_of_nonneg_right hi (show 0 ≤ q^n by positivity)]

theorem tail_bound {z : Site} (h : 7 ≤ m z) :
    |1-(m z : ℝ)| * q^(m z) ≤ major z := by
  have h' : (7:ℝ) ≤ m z := by exact_mod_cast h
  rw [abs_of_nonpos (by linarith : 1-(m z:ℝ) ≤ 0), neg_sub]
  apply (controlled h).trans
  unfold major taper
  rw [← pow_add]
  have := q_pos
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (beyond h)) (by positivity)

end FCI.Frame
