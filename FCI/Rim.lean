module

public import FCI.ClearBox
public import FCI.CutBudget

/-!
# Counting the physical cells near the cuts of an embedded patch
-/

@[expose] public section
noncomputable section
open Real Finset
open scoped Fin.CommRing
namespace FCI.Box.Patch
open _root_.FCI.Frame Cooling Fock Screen Harmonic


variable {L H D : ℕ}

def ends (n m : ℕ) := {i ∈ (univ : Finset (Fin n)) | i.val < m ∨ n ≤ i.val + m}

theorem ends_bound (n m : ℕ) : (ends n m).card ≤ 2*m := by
  let f (i : Fin n) := if i.val < m then i.val else m+(n-1-i.val)
  rw [← card_range (2*m)]
  apply card_le_card_of_injOn f
  · intro i hi
    have he : i.val < m ∨ n ≤ i.val + m := (mem_filter.mp hi).2
    simp only [mem_coe,mem_range,f]
    split <;> omega
  · intro i _ j _ h
    apply Fin.ext
    simp only [f] at h
    split at h <;> split at h <;> omega

def rim (L H m : ℕ) : Finset (Cell L H) :=
  (ends L m ×ˢ univ) ∪ (univ ×ˢ ends H m)

theorem rim_bound (L H m : ℕ) : (rim L H m).card ≤ 2*m*(L+H) := by
  refine (card_union_le _ _).trans ?_
  simp only [card_product,card_univ,Fintype.card_fin]
  exact (add_le_add (Nat.mul_le_mul_right H (ends_bound L m))
    (Nat.mul_le_mul_left L (ends_bound H m))).trans_eq (by ring)

theorem off_rim [NeZero L] [NeZero H] {m : ℕ} {x : Cell L H} (h : x ∉ rim L H m) :
    Mesh.Clear x m := by
  simp only [rim,ends,mem_union,mem_product,mem_filter,mem_univ,true_and,and_true] at h
  intro z ha hb
  norm_cast at ha hb
  simp only [Mesh.Fits,loc,Prod.fst_add,Prod.snd_add]
  omega

def embed (hL : L ≤ D) (hH : H ≤ D) : Cell L H ↪ Cell D D :=
  ⟨fun x => (Fin.castLE hL x.1,Fin.castLE hH x.2),fun _ _ h => by
    simp at h
    exact Prod.ext h.1 h.2⟩

theorem embed_loc (hL : L ≤ D) (hH : H ≤ D) (x : Cell L H) :
    loc (embed hL hH x) = loc x := rfl

variable [NeZero D]

theorem embed_eq (hL : L ≤ D) (hH : H ≤ D) (x : Cell L H) :
    cellOf D D (loc x) = embed hL hH x := cellOf_loc (embed hL hH x)

theorem embed_add {x y : Cell L H} {z : Site} (hL : L ≤ D) (hH : H ≤ D)
    (he : loc y = loc x + z) :
    embed hL hH y = embed hL hH x + cellOf D D z := by
  rw [← embed_eq,he,map_add,embed_eq]

end FCI.Box.Patch
