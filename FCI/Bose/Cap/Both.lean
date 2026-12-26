module

public import FCI.Bose.Cap.Tiles

/-!
# Tiling the twice-removed energy and the real-space Gaussian weight
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Cap
open Box MeasureTheory Canonical Hol
variable {L H K n m : ℕ} {t s : Twist} {v w : Full L H K}
variable (G : Grid L H K t)

theorem moved_contact (t : Twist) (v : Full L H K) (x : ℂ) (j : Frame.Site) :
    contact t (removed t v (x+periods (2*L) H j)) = contact t (removed t v x) := by
  rw [removed_move]
  simp only [Canonical.contact,removed,map_smul,norm_smul,norm_pow,Canonical.wind_norm,one_pow,one_mul]

theorem twice_mosaic [NeZero L] [NeZero H] (t : Twist) (v : Full L H K) :
    twiceHit t v = ∑ i : SiteId L H, weight * ∫ z in Canonical.patch,
      contact t (removed t v (atTile i z)) := by
  have h := mosaic_shift _ (next_contact_cont t v) (moved_contact t v) 0
  simp only [add_zero] at h
  rw [twiceHit,h,mul_sum]
  rfl

theorem Grid.twice [NeZero L] [NeZero H] (v : Full L H K) :
    (∑ z, contact t (detect K (G.pairs z) v)) = twiceHit t v := by
  rw [twice_mosaic,Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  simpa only [Grid.pairs,interaction_apply,full_diag] using (G.rule i).quadratic (interaction L H K t) v

theorem Grid.selected [NeZero L] [NeZero H] (f : SiteId L H → Bool) (v : Full L H K) :
    (∑ z : G.Node, remote (f z.1) (detect K (G.pairs z) v)) + Cap.selected f t v =
      contact t v := by
  rw [Cap.selected,Fintype.sum_sigma,← portion_total,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : f i = true
  · simp only [remote,h,ite_true,add_zero,Grid.pairs]
    exact (G.rule i).row v
  simp [remote,h]

end FCI.Bose.Cap
