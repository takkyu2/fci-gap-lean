module

public import FCI.Bose.Canonical.Reserve

/-!
# Summable Gaussian bounds on arbitrarily dilated lattices
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical
open Box Radial
open _root_.FCI.Frame
def gaussianSite (b : ℝ) (j : Site) := exp (-b*‖Z j‖^2)

theorem gaussian_sum {b : ℝ} (hb : 0 < b) : Summable (gaussianSite b) := by
  let d := exp (-b)
  let t := fun i : ℤ => d^i.natAbs
  have hd : 0 < d := exp_pos _
  have h : HasSum (fun i : ℕ => t i) (1-d)⁻¹ := by
    simpa [t] using hasSum_geometric_of_lt_one hd.le
      (show d < 1 from exp_lt_one_iff.mpr (neg_neg_of_pos hb))
  have h' : HasSum (fun i : ℕ => t (-↑i)) (1-d)⁻¹ := by simpa [t] using h
  have s := (HasSum.of_nat_of_neg (f := t) h h').summable
  have ht : 0 ≤ t := fun _ => pow_nonneg hd.le _
  apply (s.mul_of_nonneg s ht ht).of_nonneg_of_le (fun z => (exp_pos _).le)
  intro z
  have hu : (z.1.natAbs:ℤ)+z.2.natAbs ≤ 3*(m z:ℤ) := by
    obtain ⟨hx,hy⟩ := coordinate z
    have hs (n : ℤ) : n ≤ n^2 := by
      rcases le_or_gt n 0 with h|h
      · exact h.trans (sq_nonneg _)
      · have : 1 ≤ n := by omega
        nlinarith
    nlinarith [hs z.1.natAbs, hs z.2.natAbs, Int.natCast_nonneg (m z)]
  have hr : (z.1.natAbs:ℝ)+z.2.natAbs ≤ 3*(m z:ℝ) := by exact_mod_cast hu
  change Real.exp (-b*‖Z z‖^2) ≤ d^z.1.natAbs * d^z.2.natAbs
  rw [Z_norm, ← pow_add, show d = Real.exp (-b) from rfl, ← Real.exp_nat_mul, Real.exp_le_exp]
  push_cast
  rw [mul_comm _ (-b), neg_mul,neg_mul,neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (hr.trans (mul_le_mul_of_nonneg_right g_bounds.1.le
    (Nat.cast_nonneg _))) hb.le

variable {b : ℝ} {L H m : ℕ} [NeZero L] [NeZero H]

def residue (b : ℝ) (m : ℕ) :=
  exp (-(b/16)*(m:ℝ)^2) * ∑' j, gaussianSite (b/16) j

theorem residue_vanish (hb : 0 < b) :
    Tendsto (residue b) atTop (𝓝 0) := by
  have he := tendsto_exp_atBot.comp (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    tendsto_natCast_atTop_atTop).const_mul_atTop_of_neg (neg_neg_of_pos (show 0 < b/16 by positivity)))
  simpa only [zero_mul] using! he.mul_const (∑' j, gaussianSite (b/16) j)

theorem residue_nonneg (b : ℝ) (m : ℕ) : 0 ≤ residue b m :=
  mul_nonneg (exp_pos _).le (tsum_nonneg fun _ => (exp_pos _).le)

theorem image_small (hb : 0 < b) (hl : m ≤ L) (hh : m ≤ H) (x : ℂ) (j k : Site)
    (hj : j ≠ k) (h : ‖x+wind L H k‖ ≤ ‖x+wind L H j‖) :
    bell b (x+wind L H j) ≤
      exp (-(b/16)*(m:ℝ)^2) * gaussianSite (b/16) (turn (2*L) H (j-k)) := by
  have hw := winding_size (by omega : m ≤ 2*L) hh (sub_ne_zero.mpr hj)
  have h₁ := norm_sub_le (x+wind L H j) (x+wind L H k)
  rw [add_sub_add_left_eq_sub,← map_sub] at h₁
  have h₂ : ‖wind L H (j-k)‖^2 ≤ (2*‖x+wind L H j‖)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
  rw [wind_sq] at h₂
  rw [bell,gaussianSite,← periods_pos,← exp_add,exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left h₂ hb.le,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hw 2) hb.le]

end FCI.Bose.Canonical
