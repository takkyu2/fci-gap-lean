module

public import FCI.Degree
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Marked points of a torus and the four half-periods

In the relative coordinate z of (a+z,a-z), a pin t is met at t-a or
a-t. The two coordinates coincide at each half-period. Choosing 2a away
from pairwise sums of pins makes all the marks distinct.
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Box
open _root_.FCI.Frame

variable {L H : ℕ} {α : Type} {t : α → ℂ}

def offset (L H : ℕ) (i : Site) := Z (turn L H i)

@[simp] theorem offset_zero (L H : ℕ) : offset L H 0 = 0 := by simp [offset,turn,Z]; rfl
theorem offset_add (L H : ℕ) (i j : Site) :
    offset L H (i+j) = offset L H i + offset L H j := by
  rw [offset, offset, offset, ← Z_add]
  simp [turn,mul_add]
theorem offset_neg (L H : ℕ) (i : Site) : offset L H (-i) = -offset L H i := by
  rw [offset, offset, ← Z_neg]
  simp [turn]

theorem offset_sub (L H : ℕ) (i j : Site) :
    offset L H (i-j) = offset L H i - offset L H j := by
  rw [sub_eq_add_neg, offset_add, offset_neg, sub_eq_add_neg]

theorem offset_injective (L H : ℕ) [NeZero L] [NeZero H] :
    Function.Injective (offset L H) := by
  intro i j h
  have he := Z_injective h
  simp only [turn,Prod.mk.injEq] at he
  exact Prod.ext (mul_left_cancel₀ (by exact_mod_cast NeZero.ne L : (L:ℤ) ≠ 0) he.1)
    (mul_left_cancel₀ (by exact_mod_cast NeZero.ne H : (H:ℤ) ≠ 0) he.2)

def Fresh (L H : ℕ) (t : α → ℂ) (z : ℂ) :=
  ∀ x j, z ≠ t x + offset L H j

def Away (L H : ℕ) (t : α → ℂ) (a : ℂ) :=
  ∀ x y j, a+a ≠ t x + t y + offset L H j

theorem fresh_dense [Countable α] (L H : ℕ) (t : α → ℂ) :
    Dense {z | Fresh L H t z} := by
  have hd := Set.Countable.dense_compl ℂ (Set.countable_range (fun p : α × Site => t p.1 + offset L H p.2))
  refine hd.mono fun z h x j e => ?_
  exact h ⟨(x,j),e.symm⟩

theorem away_dense [Countable α] (L H : ℕ) (t : α → ℂ) (w : ℂ) :
    Dense {z | Away L H t ((w+z)/2)} := by
  have hd := Set.Countable.dense_compl ℂ (Set.countable_range (fun p : α × α × Site =>
    t p.1 + t p.2.1 + offset L H p.2.2 - w))
  refine hd.mono fun z h x y j e => ?_
  apply h
  refine ⟨(x,y,j),?_⟩
  dsimp
  linear_combination -e

def extend {β : Type} (t : α → β) (x : β) : Option α → β
  | none => x
  | some i => t i

theorem Distinct.extend {z : ℂ} (ht : Distinct L H t) (hz : Fresh L H t z) :
    Distinct L H (Box.extend t z) := by
  intro x y i j h
  cases x <;> cases y
  · rfl
  · next y =>
    exfalso
    apply hz y (j-i)
    rw [offset_sub]
    change z + offset L H i = t y + offset L H j at h
    linear_combination h
  · next x =>
    exfalso
    apply hz x (i-j)
    rw [offset_sub]
    change t x + offset L H i = z + offset L H j at h
    linear_combination -h
  · exact congrArg some (ht h)

def half (L H : ℕ) (p : Cell 2 2) := offset L H (loc p) / 2

theorem half_twice (L H : ℕ) (p : Cell 2 2) (j : Site) :
    (half L H p + offset L H j) + (half L H p + offset L H j) =
    offset L H (loc p + (j+j)) := by
  rw [half,offset_add,offset_add]
  ring

theorem half_distinct (L H : ℕ) [NeZero L] [NeZero H] :
    Distinct L H (half L H) := by
  intro x y i j h
  have he := congrArg (fun z : ℂ => z+z) h
  change half L H x + offset L H i + (half L H x + offset L H i) =
    half L H y + offset L H j + (half L H y + offset L H j) at he
  rw [half_twice,half_twice] at he
  have hx := offset_injective _ _ he
  simp [loc,Prod.ext_iff,Fin.ext_iff] at hx ⊢
  omega

def relative (L H : ℕ) (t : α → ℂ) (a : ℂ) : (α ⊕ α) ⊕ Cell 2 2 → ℂ
  | .inl (.inl i) => t i - a
  | .inl (.inr i) => a - t i
  | .inr p => half L H p

def multiplicity (b : α → ℕ) : (α ⊕ α) ⊕ Cell 2 2 → ℕ
  | .inl (.inl i) => b i
  | .inl (.inr i) => b i
  | .inr _ => 3

theorem multiplicity_sum [Fintype α] (b : α → ℕ) :
    ∑ x, multiplicity b x = 2*(∑ x, b x) + 12 := by
  simp [Fintype.sum_sum_type, multiplicity, Cell, two_mul]

theorem relative_distinct [NeZero L] [NeZero H] {a : ℂ}
    (ht : Distinct L H t) (ha : Away L H t a) :
    Distinct L H (relative L H t a) := by
  have hh (x : α) (p : Cell 2 2) (i j : Site) :
      t x - a + offset L H i ≠ half L H p + offset L H j ∧
      a - t x + offset L H i ≠ half L H p + offset L H j := by
    have he := half_twice L H p j
    constructor
    · intro h
      apply ha x x (i+i-(loc p+(j+j)))
      rw [offset_sub, offset_add L H i]
      linear_combination -2*h - he
    · intro h
      apply ha x x (loc p+(j+j)-(i+i))
      rw [offset_sub, offset_add L H i]
      linear_combination 2*h + he
  have hc (x y : α) (i j : Site) : t x - a + offset L H i ≠ a - t y + offset L H j := by
    intro h
    apply ha x y (i-j)
    rw [offset_sub]
    linear_combination -h
  rintro ((x|x)|x) ((y|y)|y) i j h
  · simp only [relative] at h
    exact congrArg _ (congrArg _ (ht (i := i) (j := j) (by linear_combination h)))
  · exact False.elim (hc x y i j h)
  · exact False.elim ((hh x y i j).1 h)
  · exact False.elim (hc y x j i h.symm)
  · change a-t x + offset L H i = a-t y + offset L H j at h
    have hx : x = y := ht (i := j) (j := i) (by unfold offset at h; linear_combination -h)
    rw [hx]
  · exact False.elim ((hh x y i j).2 h)
  · exact False.elim ((hh y x j i).1 h.symm)
  · exact False.elim ((hh y x j i).2 h.symm)
  · exact congrArg _ (half_distinct _ _ h)

end FCI.Box
