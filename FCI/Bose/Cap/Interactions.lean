module

public import FCI.Bose.Cap.Representation

/-!
# The upper-band square and both mixed cascades
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Cap
open Box MeasureTheory Canonical Hol
variable {L H K n m : ℕ} {t s : Twist} {v w : Full L H K}
variable (G : Grid L H K t)

theorem Grid.comm_number [NeZero L] [NeZero H] (z : G.Node) (hv : Below n v) (hk : n < K) :
    detect K (G.pairs z) (number K (upper L H t) v) =
      number K (upper L H t) (detect K (G.pairs z) v) := by
  simp only [Grid.pairs,Rule.detect,remove_number t _ hv hk,map_smul]

theorem Grid.comm_mode (z : G.Node) (f : SiteId L H → ℂ) (v : Full L H K) :
    detect K (G.pairs z) (mode K f v) = mode K f (detect K (G.pairs z) v) := by
  simp only [Grid.pairs,Rule.detect,removed,hitAt,map_smul,mode_pair]

theorem Grid.cross_term [NeZero L] [NeZero H] (hv : Below n v) (hk : n < K) :
    (∑ z, countQ (upper L H t) (detect K (G.pairs z) v)) =
      ip (fullOp t v) (number K (upper L H t) v) := by
  rw [ip_swap,G.contacts v]
  refine sum_congr rfl fun z _ => ?_
  rw [G.comm_number z hv hk,ip_swap,number_ip]

theorem number_reserve [NeZero L] [NeZero H] (t : Twist) (hv : Below n v) (hk : n < K)
    {g : SiteId L H → SiteId L H → Bool} (hg : ∀ i, g i i = false) :
    countQ (upper L H t) v + pairCount (upper L H t) v +
      cascade (fun i => mode K (upper L H t i)) g v ≤ ‖number K (upper L H t) v‖^2 := by
  rw [number_sq (upper_proj t) hv hk,add_assoc]
  refine add_le_add_right ?_ _
  rw [pairCount,cascade,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  let Q := upper L H t
  have he : ‖mode K (Q i) (mode K (Q i) v)‖^2 =
      ∑ j, if j = i then ‖mode K (Q j) (mode K (Q i) v)‖^2 else 0 := by simp
  rw [he,countQ,←sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases hj : j = i
  · subst j; simp [Q,remote,hg]
  rw [ite_eq_right hj,zero_add,mode_mode]
  exact remote_le ..

end FCI.Bose.Cap
