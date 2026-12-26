module

public import FCI.CloseLink

/-!
# Physical edge estimate on the two-orbital triplet
-/

@[expose] public section
noncomputable section
namespace FCI.Box.Mesh
open Fock

def firstCost (L H : ℕ) (a : ℝ) := orbitals L H*(orbitals L H*a)
def stepSize (L H N : ℕ) (a : ℝ) := N*firstCost L H a
def edgeCost (P : LocalRates) (m : ℝ) (L H : ℕ) (ε b : ℝ) :=
  10*travel P m L H ε + 24*b^2

variable {L H N : ℕ} [NeZero L] [NeZero H] {t s : Twist} {u : ℂ} {a b : ℝ}
    {P : LocalRates} {r C c m ε : ℝ} {x : Cell L H} {A : EndC L H}

theorem short_map (hm : L*H = 3*N) (h : Sends L H t s u) (ha : EntryStep L H t u a)
    (hb : stepSize L H N a ≤ 1/4) : CloseMap (advance h N) (stepSize L H N a) := by
  have ht := mul_nonneg (orbitals_nn L H) ha.rows.nn
  refine ⟨mul_nonneg (Nat.cast_nonneg _) ht,hb,(ground_three hm _).trans
    (ground_three hm _).symm,fun v => ?_⟩
  rw [← slideOp_at]
  exact ha.rows.linear h (show ZeroMode t N v.val from v.property)
    (hb.trans (by norm_num))

omit [NeZero L] [NeZero H] in
theorem travel_le (hm : 1 ≤ m) (he : 0 ≤ ε) : ε ≤ travel P m L H ε := by
  have hw := P.weight
  exact le_mul_of_one_le_left he (le_add_of_nonneg_right (by positivity))

theorem carry (hm : L*H = 3*N) (h : Sends L H t s u) (ha : EntryStep L H t u a)
    (b₁ : Shield P r C c L H t) (b₂ : Shield P r C c L H s)
    (ht : Test x m A) (hx : Clear x (P.reach*m+m+m))
    (hl : 30*(P.reach*m) ≤ L) (hh : 30*(P.reach*m) ≤ H) (he : Precision P r C m ε)
    (hb : stepSize L H N a ≤ 1/4) :
    Carries h N A (edgeCost P m L H ε (stepSize L H N a)) := by
  have hn : 1 ≤ (N:ℝ) := by
    have hp := Nat.mul_pos (NeZero.pos L) (NeZero.pos H)
    exact_mod_cast (show 1 ≤ N by omega)
  have hf : 0 ≤ firstCost L H a := mul_nonneg (orbitals_nn L H) ha.rows.nn
  have hj : firstCost L H a ≤ stepSize L H N a := le_mul_of_one_le_left hf hn
  have he' := he.pos.le
  have hh' := (short_map hm h ha hb).link ht.norm ht.symm
    (b₁.cross ht hx he s N) (b₂.cross ht hx he t N)
    (b₁.central ht he hm hl hh ha)
    (mul_nonneg (by positivity) hf)
    (fun v => (hop_norm ha v).trans (mul_le_mul_of_nonneg_right hj (norm_nonneg v)))
    (fun v => by
      rw [← slideOp_at]
      exact ha.rows.quadratic h (show ZeroMode t N v.val from v.property) (hb.trans (by norm_num)))
  refine ⟨hh'.upper,hh'.lower,fun v w hv hw => (hh'.matrix v w hv hw).trans ?_⟩
  have hy : 4*ε*(orbitals L H*(orbitals L H*a)) ≤ 4*ε :=
    mul_le_of_le_one_right (by positivity) (hj.trans (hb.trans (by norm_num)))
  unfold edgeCost
  linarith only [hy,travel_le (P := P) (L := L) (H := H) ht.size he']

end FCI.Box.Mesh
