module

public import FCI.Bose.Canonical.SpinGap

/-!
# A continuous window removes at most three quarters of the pair energy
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
variable {w : Full L H K} {p : ℂ → ℝ} {s a b : ℝ} {N : ℕ}

theorem bell_near (hb : 0 < b) (x y d : ℂ) (h : dist y x < 1) :
    ‖bell b (y+d)‖ ≤ exp b * bell (b/2) (x+d) := by
  have he : ‖x+d‖ ≤ ‖y+d‖ + 1 := by
    have hh := norm_sub_norm_le (x+d) (y+d)
    rw [← dist_eq_norm,dist_add_right,dist_comm] at hh
    linarith
  have hh : ‖x+d‖^2 ≤ 2 * ‖y+d‖^2 + 2 := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) he 2,sq_nonneg (‖y+d‖-1)]
  rw [Real.norm_eq_abs,abs_of_pos (bell_pos ..),bell,bell,← exp_add,exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_left hh hb.le]

variable [NeZero L] [NeZero H]

theorem wrapped_cont (L H : ℕ) [NeZero L] [NeZero H] (hb : 0 < b) :
    Continuous (wrapped L H b) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply ContinuousOn.continuousAt _ (Metric.ball_mem_nhds x zero_lt_one)
  refine continuousOn_tsum (f:=fun j y => bell b (y+wind L H j))
    (fun _ => ((bell_cont _).comp (continuous_id.add continuous_const)).continuousOn)
    ((wrapped_sum (half_pos hb) L H x).summable.mul_left (exp b)) ?_
  intro j y hy
  exact bell_near hb x y _ hy

structure Mild (p : ℂ → ℝ) : Prop where
  cont : Continuous p
  low : ∀ y, 1/4 ≤ p y
  high : ∀ y, p y ≤ 1

omit [NeZero L] [NeZero H] in
theorem Mild.nn (hp : Mild p) (y : ℂ) : 0 ≤ p y := le_trans (by norm_num) (hp.low y)

def weaken (L H : ℕ) (x y : ℂ) := 1 - 3/4 * windowAt L H x y

theorem mild_weaken (hw : ∀ z, 99/100 * wrapped L H (1/8192) z ≤ 1) (x : ℂ) :
    Mild (weaken L H x) := by
  refine ⟨?_,fun y => ?_,fun y => ?_⟩
  · have h := wrapped_cont L H (show (0:ℝ) < 1/8192 by norm_num)
    exact continuous_const.sub (continuous_const.mul (continuous_const.mul
      (h.comp (small_cont.comp (continuous_id.sub continuous_const)))))
  · have he : windowAt L H x y ≤ 1 := hw _
    unfold weaken; linarith
  · unfold weaken; linarith only [windowAt_nn L H x y]

end FCI.Bose.Canonical
