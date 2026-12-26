module

public import FCI.Bose.Cap.Wrapped

/-!
# Distance tests and summable tails uniform on finite tori
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Cap
open Box MeasureTheory Canonical Hol
variable {L H K n m : ℕ} {t s : Twist} {v w : Full L H K}
variable {P : Envelope} {i j : SiteId L H} {r R : ℝ} {c : ℕ} [NeZero L] [NeZero H]

def farAt (R : ℝ) (x y : Cell L H) : Bool := decide (R < sep x y)

theorem far_iff (R : ℝ) (x y : Cell L H) : farAt R x y = true ↔ R < sep x y := by
  simp [farAt]

theorem far_self (hR : 0 ≤ R) (x : Cell L H) : farAt R x x = false := by
  simp [farAt,not_lt.mpr hR]

theorem decay_cut (hr : 0 ≤ r) {x y : Cell L H} (h : R < sep x y) :
    decay (2*r) x y ≤ exp (-r*R) * decay r x y := by
  rw [decay,decay,←exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left h.le hr]

theorem lossCut (hr : 0 ≤ r) (hc : (c:ℝ)^2*exp (-r*R) ≤ 1) (x y : Cell L H) :
    decay (2*r) x y * radiusLoss c (farAt R x y) ≤ decay r x y := by
  unfold radiusLoss
  split
  next h =>
    refine (mul_le_mul_of_nonneg_right (decay_cut hr ((far_iff ..).mp h)) (sq_nonneg (c:ℝ))).trans ?_
    rw [mul_comm _ ((c:ℝ)^2),←mul_assoc]
    exact mul_le_of_le_one_left (decay_pos ..).le hc
  rw [mul_one]
  exact decay_mono (by linarith) _ _

theorem sum_back (hr : 0 < r) (x : Cell L H) :
    ∑ j : SiteId L H, decay r j.1 x ≤ 2*volumeSum r := by
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,← mul_sum]
  exact mul_le_mul_of_nonneg_left (decay_back hr x) (by norm_num)

theorem sum_forward (hr : 0 < r) (x : Cell L H) :
    ∑ j : SiteId L H, decay r x j.1 ≤ 2*volumeSum r := by
  simp_rw [decay,sep_symm x]
  exact sum_back hr x

end FCI.Bose.Cap
