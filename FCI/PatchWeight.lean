module

public import FCI.PatchTotal

/-!
# Row multiplicities for a self-adjoint hopping across the edge of a patch
-/

@[expose] public section
noncomputable section
open Real Finset
open scoped Fin.CommRing
namespace FCI.Box.Patch
open _root_.FCI.Frame Cooling Fock Screen Harmonic


variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]

def times (f : ι ↪ κ) (y : κ) : ℝ := if y ∈ univ.map f then 1 else 2

omit [Fintype κ] in
theorem times_eq (f : ι ↪ κ) (x : ι) : times f (f x) = 1 := by
  simp [times]

omit [DecidableEq κ] in
theorem sum_embed (f : ι ↪ κ) (F : κ → ℝ) (hz : ∀ x ∉ univ.map f, F x = 0) :
    ∑ x, F x = ∑ x, F (f x) := by
  rw [← sum_subset (subset_univ (univ.map f)) (fun x _ hx => hz x hx),sum_map]

theorem sum_pairs (f : ι ↪ κ) (F : κ → κ → ℝ) (hs : ∀ x y, F x y = F y x)
    (hz : ∀ x ∉ univ.map f, ∀ y ∉ univ.map f, F x y = 0) :
    ∑ x, ∑ y, F x y = ∑ x, ∑ y, times f y * F (f x) y := by
  let g (x y : κ) := if x ∈ univ.map f ∧ y ∉ univ.map f then F x y else 0
  have he (x y : κ) : F x y + g x y - g y x =
      if x ∈ univ.map f then times f y * F x y else 0 := by
    by_cases hx : x ∈ univ.map f <;> by_cases hy : y ∈ univ.map f
    · simp [-mem_map,times,g,hx,hy]
    · simp [-mem_map,times,g,hx,hy,two_mul]
    · simp [-mem_map,g,hx,hy,hs y x]
    · simp [-mem_map,g,hx,hy,hz x hx y hy]
  have hi (x) : (∑ y, (F x y + g x y - g y x)) =
      if x ∈ univ.map f then ∑ y, times f y * F x y else 0 := by
    simp only [he]
    split <;> simp_all only [sum_const_zero]
  have ho := sum_congr (s₁ := univ) rfl (fun x _ => hi x)
  simp only [sum_sub_distrib,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_map] at ho
  rw [sum_comm (f := fun x y => g y x),add_sub_cancel_right] at ho
  exact ho

variable {L H D : ℕ}

def orb (f : Cell L H ↪ Cell D D) : Orb (Cell L H) ↪ Orb (Cell D D) :=
  f.prodMap (Function.Embedding.refl _)

theorem reorder {X Y : Type} [Fintype X] [Fintype Y] (F : Orb X → Orb Y → ℝ) :
    ∑ x, ∑ y, F x y =
      ∑ i, ∑ j, ∑ x, ∑ y, F (x,i) (y,j) := by
  simp only [Orb,Fintype.sum_prod_type]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := (univ : Finset (Fin 2)))]
  exact sum_congr rfl fun x _ => sum_comm

end FCI.Box.Patch
