module

public import FCI.Bose.Cap.Mixed
public import FCI.OneBody

/-!
# Controlling the on-site double occupancy without an extensive error
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Cap
open Canonical Hol
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K n : ℕ}
    {i j : ι} {v w : Ket ι K} {f : ι → ℂ}

theorem pair_split (P : Matrix ι ι ℂ) (i : ι) (v : Ket ι K) :
    ‖down K i (down K i v)‖ ≤ ‖mode K (P i) (mode K (P i) v)‖ +
      2*‖down K i (mode K ((1-P) i) v)‖ +
        ‖mode K ((1-P) i) (mode K ((1-P) i) v)‖ := by
  let a := down K i
  let p := mode K (P i)
  let q := mode K ((1-P) i)
  have hh (w : Ket ι K) : p w = a w - q w := by
    simp [p,q,a,mode_apply,Matrix.sub_apply,sub_smul,sum_sub_distrib,Matrix.one_apply,ite_smul]
  have he : a (a v) = p (p v) + (a (q v)+a (q v)) - q (q v) := by
    have hc : q (a v) = a (q v) := by
      simp only [q,a,mode_apply,map_sum,map_smul]
      exact sum_congr rfl fun j _ => by rw [down_down]
    rw [hh,hh,map_sub,map_sub,hc]
    abel
  change ‖a (a v)‖ ≤ ‖p (p v)‖ + 2*‖a (q v)‖ + ‖q (q v)‖
  rw [he,two_mul]
  exact (norm_sub_le ..).trans (add_le_add (norm_add_le _ _ |>.trans
    (add_le_add le_rfl (norm_add_le ..))) le_rfl)

theorem spend {a b c d e : ℝ} (ha : a ≤ b + 2*c + d) (hp : 0 ≤ a)
    (hc : c^2 ≤ a^2 / 32 + 33*e^2 + 16*d^2) :
    a^2 ≤ 1000*(b^2+d^2+e^2) := by
  linarith only [pow_le_pow_left₀ hp ha 2,hc,
    sq_nonneg (b-2*c),sq_nonneg (b-d),sq_nonneg (2*c-d),sq_nonneg b,sq_nonneg d,sq_nonneg e]

def crowd (v : Ket ι K) := ∑ i, ‖down K i (down K i v)‖^2

theorem crowd_nn (v : Ket ι K) : 0 ≤ crowd v := sum_nonneg fun _ _ => sq_nonneg _

open Box
variable {L H : ℕ}

theorem crowding [NeZero L] [NeZero H] (t : Twist) {v : Full L H K}
    (hv : Below n v) (hn : n < K) :
    crowd v ≤ 1000*(sampleCost*contact t v + pairCount (upper L H t) v +
      countQ (upper L H t) v) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (sample_le t v) le_rfl) le_rfl) (by norm_num : (0:ℝ) ≤ 1000))
  rw [pairCount,pairCount,countQ,← sum_add_distrib,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  exact spend (pair_split (plane L H t) i v) (norm_nonneg _)
    (mixed ((upper_proj t).row i) ((hv.mode _).free hn) i)

end FCI.Bose.Cap
