module

public import FCI.Bose.Cap.Both
public import FCI.Bose.Cap.Family

/-!
# Partition of the continuum twice-hit energy by the centers of the two tiles
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Cap
open Box MeasureTheory Canonical Hol
variable {L H K n m : ℕ} {t s : Twist} {v w : Full L H K}
variable (G : Grid L H K t)

def shortPairs (f : Cell L H → Cell L H → Bool) (t : Twist) (v : Full L H K) :=
  ∑ i : SiteId L H, weight * ∫ z in Canonical.patch,
    selected (fun j => f j.1 i.1) t (removed t v (atTile i z))

theorem Grid.short (f : Cell L H → Cell L H → Bool) (v : Full L H K) :
    shortPairs f t v = ∑ z : G.Node,
      Cap.selected (fun j => f j.1 z.1.1) t (detect K (G.pairs z) v) := by
  rw [shortPairs,Fintype.sum_sigma]
  exact sum_congr rfl fun i _ => ((G.rule i).keep_eq G (fun j => f j.1 i.1) v).symm

theorem Grid.split [NeZero L] [NeZero H] (f : Cell L H → Cell L H → Bool) (v : Full L H K) :
    G.farPairs f v + shortPairs f t v = twiceHit t v := by
  rw [farPairs,cascade,sum_comm,G.short,← G.twice,←sum_add_distrib]
  exact sum_congr rfl fun z _ => G.selected (fun j => f j.1 z.1.1) (detect K (G.pairs z) v)

theorem short_nn (f : Cell L H → Cell L H → Bool) (t : Twist) (v : Full L H K) :
    0 ≤ shortPairs f t v := by
  rw [(grid L H K t).short]
  refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
  split
  · exact le_rfl
  exact mul_nonneg weight_pos.le (integral_nonneg fun _ => sq_nonneg _)

theorem Grid.reserve_of_near [NeZero L] [NeZero H] {f : Cell L H → Cell L H → Bool}
    (hf : ∀ i, f i i = false) (hv : Below n v) (hk : n < K)
    (hs : 1/25*contact t v + twiceHit t v - 3/4*Canonical.near t v ≤ ‖fullOp t v‖^2)
    (hw : Canonical.near t v ≤ shortPairs f t v + 1/100*contact t v) :
    Reserve G.all (G.flag f) t v := by
  apply G.reserve hf hv hk
  linarith only [hs,hw,short_nn f t v,G.split f v,Canonical.contact_nn t v]

end FCI.Bose.Cap
