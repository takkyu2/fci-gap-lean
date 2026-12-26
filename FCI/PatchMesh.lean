module

public import FCI.EdgeCost

/-!
# A finite estimate valid before choosing the mesh spacing
-/

@[expose] public section
noncomputable section
namespace FCI.Box.Mesh
open Fock

def gridEntry (J : ℝ) (L H k : ℕ) :=
  boostBound*J*(8*((L:ℝ)+H)+3)*(2/k)

def gridCost (P : LocalRates) (m : ℝ) (L H N k : ℕ) (J ε : ℝ) :=
  20000*k*edgeCost P m L H ε (stepSize L H N (gridEntry J L H k))

variable {L H N k : ℕ} [NeZero L] [NeZero H] [NeZero k] {t : Twist}
    {P : LocalRates} {r C c m ε J : ℝ} {x : Cell L H} {A : EndC L H}

theorem patch (hm : L*H = 3*N) (hj : JetControl J) (hj' : 0 ≤ J)
    (bs : ∀ s : Twist, Nonempty (Shield P r C c L H s))
    (ht : Test x m A) (hx : Clear x (P.reach*m+m+m))
    (hl : 30*(P.reach*m) ≤ L) (hh : 30*(P.reach*m) ≤ H) (he : Precision P r C m ε)
    (hk : 2 ≤ k) (hb : stepSize L H N (gridEntry J L H k) ≤ 1/4)
    {v : Space L H} (hv : v ∈ ground L H t N) :
    |deviation (ground L H t N) v A| ≤ gridCost P m L H N k J ε * ‖v‖^2 := by
  have h₀ := he.pos.trans_le (travel_le (P := P) (L := L) (H := H) ht.size he.pos.le)
  have hd : 0 < edgeCost P m L H ε (stepSize L H N (gridEntry J L H k)) :=
    add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  have h {s w : Twist} {a : ℂ} (ha : Sends L H s w a) (hu : ‖a‖ ≤ 2/k) :
      Carries ha N A (edgeCost P m L H ε (stepSize L H N (gridEntry J L H k))) := by
    exact carry hm ha (hj.short hj' hk hu) (bs s).some (bs w).some ht hx hl hh he hb
  exact indistinguishable hm ht.symm hd
    (fun p => h (east t p) (dx_size L H k)) (fun p => h (north t p) (dy_size L H k)) hv

end FCI.Box.Mesh
