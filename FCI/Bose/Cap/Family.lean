module

public import FCI.Bose.Cap.Interactions

/-!
# Reduction of distant pair reserve to the contact-contact term
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Cap
open Box MeasureTheory Canonical Hol
variable {L H K n m : ℕ} {t s : Twist} {v w : Full L H K}
variable (G : Grid L H K t)

def Grid.flag (f : Cell L H → Cell L H → Bool) (x y : G.Idx) := f (G.anchor x) (G.anchor y)

def Grid.farPairs (f : Cell L H → Cell L H → Bool) (v : Full L H K) :=
  cascade (fun z => detect K (G.pairs z)) (fun z y => f z.1.1 y.1.1) v

theorem Grid.mixed_le [NeZero L] [NeZero H] (f : Cell L H → Cell L H → Bool) (hv : Below n v)
    (hk : n < K) :
    (∑ z : G.Node, ∑ i : SiteId L H, remote (f z.1.1 i.1)
      (detect K (G.pairs z) (mode K (upper L H t i) v))) +
    (∑ i : SiteId L H, ∑ z : G.Node, remote (f i.1 z.1.1)
      (mode K (upper L H t i) (detect K (G.pairs z) v))) ≤
    2 * ip (fullOp t v) (number K (upper L H t) v) := by
  rw [← G.cross_term hv hk,two_mul,sum_comm (s:= (univ : Finset (SiteId L H))) (t:=(univ : Finset G.Node))]
  apply add_le_add
  · simp only [G.comm_mode,countQ]
    exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => remote_le ..
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => remote_le ..

theorem Grid.reserve [NeZero L] [NeZero H] {f : Cell L H → Cell L H → Bool}
    (hf : ∀ i, f i i = false) (hv : Below n v) (hk : n < K)
    (hs : 1/40*contact t v + G.farPairs f v ≤ ‖fullOp t v‖^2) :
    Reserve G.all (G.flag f) t v := by
  have hq := number_reserve t hv hk (g:=fun i j => f i.1 j.1) fun i => hf _
  have hm := G.mixed_le f hv hk
  rw [Reserve,cost,base,combined_apply,norm_add_sq (𝕜:=ℂ)]
  change _ ≤ ‖fullOp t v‖^2 + 2 * ip (fullOp t v) (number K (upper L H t) v) + _
  simp only [cascade,Grid.flag,Grid.anchor,Grid.all,Fintype.sum_sum_type,
    Sum.elim_inl,Sum.elim_inr,detect_one,sum_add_distrib]
  unfold cascade at hq
  unfold Grid.farPairs cascade at hs
  linarith only [hq,hm,hs,countQ_nn (upper L H t) v]

end FCI.Bose.Cap
