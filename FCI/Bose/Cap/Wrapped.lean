module

public import FCI.Bose.Cap.Geometry

/-!
# An exponential majorant for the periodized Gaussian between tiles
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Cap
open Box MeasureTheory Canonical Hol
variable {L H K n m : ℕ} {t s : Twist} {v w : Full L H K}
open _root_.FCI.Frame JetSeries Radial
variable {i j : SiteId L H} {x y : ℂ} {r R : ℝ}

def prefactor := exp (32768 + 4*sampleExtent)
def windowC := prefactor * (1 + Canonical.residue (1/16384) 0)

theorem windowC_nn : 0 ≤ windowC :=
  mul_nonneg (exp_pos _).le (add_nonneg zero_le_one (residue_nonneg ..))

variable [NeZero L] [NeZero H]

theorem bell_decay (i j : SiteId L H) (hx : x ∈ Canonical.patch)
    (hy : y ∈ Canonical.patch) (u : Site) :
    let z := small (atTile j y - atTile i x) + Canonical.wind L H u
    bell (1/8192) z ≤ prefactor * decay 1 i.1 j.1 * bell (1/16384) z := by
  dsimp only
  rw [show Canonical.wind L H u = small (periods (2*L) H u) from rfl,←small_add,
    bell,bell,prefactor,Box.decay,Canonical.norm_small,← exp_add,← exp_add,exp_le_exp]
  linarith only [winding_sep i j hx hy u,sq_nonneg (‖atTile j y-atTile i x+periods (2*L) H u‖-32768)]

theorem window_bound (i j : SiteId L H) (hx : x ∈ Canonical.patch)
    (hy : y ∈ Canonical.patch) :
    windowAt L H (atTile i x) (atTile j y) ≤ windowC * decay 1 i.1 j.1 := by
  let z := small (atTile j y - atTile i x)
  have he := hasSum_le (bell_decay i j hx hy)
    (wrapped_sum (show (0:ℝ)<1/8192 by norm_num) L H z)
    ((wrapped_sum (show (0:ℝ)<1/16384 by norm_num) L H z).mul_left (prefactor * decay 1 i.1 j.1))
  have hm := wrapped_bound (show (0:ℝ)<1/16384 by norm_num) (Nat.zero_le L) (Nat.zero_le H) z
  have hn : 0 ≤ wrapped L H (1/8192) z := tsum_nonneg fun _ => (bell_pos ..).le
  change 99/100 * wrapped L H (1/8192) z ≤ _
  refine (mul_le_of_le_one_left hn (by norm_num : (99:ℝ)/100 ≤ 1)).trans (he.trans ?_)
  have hp : 0 ≤ prefactor := (exp_pos _).le
  refine (mul_le_mul_of_nonneg_left hm (mul_nonneg hp (decay_pos ..).le)).trans_eq ?_
  unfold windowC
  ring

end FCI.Bose.Cap
