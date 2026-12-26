module

public import FCI.Bose.Canonical.Counted
public import FCI.Bose.Canonical.Tail

/-!
# Uniform bounds for the two spectator remainders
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

variable [NeZero L] [NeZero H] {t : Twist}

theorem third_upper (hs : Sampled L H t) (hn : n < K) (hv : Below n v) :
    third t v ≤ 21 * contact t v + 6/5 * near t v := by
  have h := take_count t v (f := triMean t v)
    (fun _ => mul_nonneg weight_pos.le (integral_nonneg (fun _ => sq_nonneg _)))
    (triMean_upper hs hn hv)
  unfold third
  linarith only [h,counted_upper t v,near_nn t v]

theorem quad_count (hs : Sampled L H t) (hn : n < K) (hv : Below n v) (u : ℂ) :
    (∫ s, countWeight s * quadMean t v u s) ≤
      (44 * contact t v + 31/10 * counted t v) + 62 * dblMean t v u := by
  have h (s : ℂ) : quadMean t v u s ≤ (11/5 * contact t v + 31/10 * dblMean t v u) +
      31/10 * dblMean t v s :=
    (quadMean_upper hs hn hv u s).trans_eq (by ring)
  exact (take_count t v (quadMean_nn t v u) h).trans_eq (by ring)

theorem fourth_upper (hs : Sampled L H t) (hn : n < K) (hv : Below n v) :
    fourth t v ≤ 880 * contact t v + 70 * near t v := by
  have h := take_count t v (fun u => integral_nonneg
    (fun s => mul_nonneg (count_pos s).le (quadMean_nn t v u s))) (quad_count hs hn hv)
  unfold fourth
  linarith only [h,counted_upper t v,near_nn t v]

end FCI.Bose.Canonical
