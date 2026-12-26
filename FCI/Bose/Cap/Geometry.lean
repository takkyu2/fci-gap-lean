module

public import FCI.Bose.Cap.Split
public import FCI.Bose.Canonical.Localization

/-!
# Every lift of a difference controls the separation of its two cells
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

theorem unwide (u : Site) : ‖Z u‖ ≤ 2*‖pos u‖ := by
  have he (z : Site) : (Frame.m z:ℝ) = (z.1:ℝ)^2 + (z.1:ℝ)*z.2 + (z.2:ℝ)^2 := by
    exact_mod_cast m_cast z
  apply le_of_sq_le_sq _ (by positivity)
  rw [pos,mul_pow,Z_norm,Z_norm,mul_left_comm ((2:ℝ)^2)]
  apply mul_le_mul_of_nonneg_left _ g_pos.le
  simp [he,wide]
  nlinarith only [sq_nonneg (7*(u.1:ℝ)+6*u.2),sq_nonneg (u.1:ℝ)]

theorem tile_offset (i : SiteId L H) (hx : x ∈ Canonical.patch) :
    ‖atTile i x - pos (loc i.1)‖ ≤ sampleExtent := by
  have hb := single_le_sum (f:=fun α => ‖subsite α‖) (fun _ _ => norm_nonneg _) (mem_univ i.2)
  rw [show atTile i x - pos (loc i.1) = subsite i.2+x by unfold atTile Bose.tile; abel]
  unfold sampleExtent
  linarith only [norm_add_le (subsite i.2) x, hb, patch_size hx, span_pos 1 1]

variable [NeZero L] [NeZero H]

theorem winding_sep (i j : SiteId L H) (hx : x ∈ Canonical.patch)
    (hy : y ∈ Canonical.patch) (u : Site) :
    sep i.1 j.1 ≤ 2*‖atTile j y - atTile i x + periods (2*L) H u‖ + 4*sampleExtent := by
  let z := loc j.1 - loc i.1 + turn L H u
  have hh : cellOf L H z = j.1-i.1 := by simp [z]
  refine (sep_le hh).trans ((unwide z).trans ?_)
  let w := atTile j y - atTile i x + periods (2*L) H u
  have he : pos z = w - (atTile j y - pos (loc j.1)) + (atTile i x - pos (loc i.1)) := by
    simp only [z,w,sub_eq_add_neg,pos_add,pos_neg,pos_turn,periods_pos]
    abel
  rw [he]
  linarith only [norm_add_le (w - (atTile j y - pos (loc j.1))) (atTile i x - pos (loc i.1)),
    norm_sub_le w (atTile j y - pos (loc j.1)),tile_offset i hx,tile_offset j hy]

end FCI.Bose.Cap
