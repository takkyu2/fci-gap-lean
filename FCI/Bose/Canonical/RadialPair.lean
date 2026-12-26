module

public import FCI.Bose.Canonical.Mixed

/-!
# Finite lower bounds on the two-dimensional Gaussian moment
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Twist} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Twist) (v : Full L H K)

def bicoeff (b : ℝ) (r : ℕ) := π/b * (r.factorial:ℝ) / b^r

def whole (a b : ℝ) (x : ℂ) := bell a x * ∫ y, gauss b (shape t v x) y

variable {a b : ℝ}

theorem bic_pos (hb : 0 < b) (r : ℕ) : 0 < bicoeff b r := by
  unfold bicoeff
  positivity

theorem inner_sum (a : ℝ) (hb : 0 < b)
    (hi : ∀ x, Integrable (gauss b (shape t v x))) (N : ℕ) (x : ℂ) :
    ∑ r ∈ range N, bicoeff b r * gauss a (slice t v r) x ≤ whole t v a b x := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (gauss_lower (along_second t v x) hb (hi x) N) (bell_pos a x).le)
  rw [mul_sum]
  refine le_of_eq (sum_congr rfl fun r _ => ?_)
  unfold gauss Hol.mass bicoeff slice
  ring

theorem slice_int (hb : 0 < b) (hi : ∀ x, Integrable (gauss b (shape t v x)))
    (ho : Integrable (whole t v a b)) (r : ℕ) : Integrable (gauss a (slice t v r)) := by
  have h := bic_pos hb r
  refine (ho.div_const (bicoeff b r)).mono'
    (gauss_cont (slice_diff t v r).continuous _).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have he (j : ℕ) : 0 ≤ gauss a (slice t v j) x := mul_nonneg (bell_pos ..).le (sq_nonneg _)
  rw [Real.norm_eq_abs,abs_of_nonneg (he r),le_div_iff₀ h,mul_comm]
  exact le_trans (single_le_sum (f := fun j => bicoeff b j * gauss a (slice t v j) x)
    (fun j _ => mul_nonneg (bic_pos hb j).le (he j)) (mem_range.mpr (Nat.lt_succ_self r)))
      (inner_sum t v a hb hi (r+1) x)

def pricedMode (a b : ℝ) (r j : ℕ) :=
  bicoeff b r * (π/a * Hol.mass a (slice t v r) j)

theorem two_gauss (ha : 0 < a) (hb : 0 < b) (hi : ∀ x, Integrable (gauss b (shape t v x)))
    (ho : Integrable (whole t v a b)) (N : ℕ) :
    ∑ r ∈ range N, ∑ j ∈ range N, pricedMode t v a b r j ≤ ∫ x, whole t v a b x := by
  let f := fun r x => bicoeff b r * gauss a (slice t v r) x
  have hh (r : ℕ) (_ : r ∈ range N) : Integrable (f r) :=
    (slice_int t v hb hi ho r).const_mul _
  refine le_trans ?_ (integral_mono (integrable_finsetSum _ hh) ho (inner_sum t v a hb hi N))
  rw [integral_finsetSum _ hh]
  refine sum_le_sum fun r _ => ?_
  simp only [pricedMode,f,integral_const_mul]
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left
    (gauss_lower (slice_diff t v r) ha (slice_int t v hb hi ho r) N) (bic_pos hb r).le

end FCI.Bose.Canonical
