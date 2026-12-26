module

public import FCI.RawOrder

/-!
# Sorting two pairs of antisymmetric annihilators
-/

@[expose] public section
noncomputable section
open Finset Real
namespace FCI.Cert

theorem sum4_congr {s : Finset ℕ} {F G : Quad} (h : ∀ a b c e, F a b c e = G a b c e) :
    sum4 s F = sum4 s G := by rw [show F=G by funext a b c e; exact h ..]

theorem sum4_add (s : Finset ℕ) (F G : Quad) :
    sum4 s (fun a b c e => F a b c e + G a b c e) = sum4 s F + sum4 s G := by
  simp only [sum4,sum_add_distrib]

theorem sum4_left (s : Finset ℕ) (F : Quad) :
    sum4 s (fun a b c e => F b a c e) = sum4 s F := by unfold sum4; rw [sum_comm]

theorem sum4_middle (s : Finset ℕ) (F : Quad) :
    sum4 s (fun a b c e => F a c b e) = sum4 s F := by
  exact sum_congr rfl fun _ _ => sum_comm

theorem sum4_right (s : Finset ℕ) (F : Quad) :
    sum4 s (fun a b c e => F a b e c) = sum4 s F := by
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm

theorem sorted2 (x y : ℕ) (f : ℕ → ℕ → ℝ) (h : f x x = 0) :
    f x y = (if x<y then f x y else 0) + (if y<x then f x y else 0) := by
  rcases lt_trichotomy x y with hl | rfl | hl
  · simp [hl,hl.not_gt]
  · simp [h]
  · simp [hl,hl.not_gt]

def pairSort (F : Quad) : Quad := fun a b c e =>
  if a<b then F a b c e + F b a c e else 0

def rightSort (F : Quad) : Quad := fun a b c e =>
  if c<e then F a b c e + F a b e c else 0

theorem sorted4_left (s : Finset ℕ) (F : Quad) (hz : ∀ a c e, F a a c e = 0) :
    sum4 s F = sum4 s (pairSort F) := by
  let f : Quad := fun a b c e => if a<b then F a b c e else 0
  let g : Quad := fun a b c e => if a<b then F b a c e else 0
  trans sum4 s (fun a b c e => f a b c e + g b a c e)
  · exact sum4_congr fun a b c e => sorted2 a b (fun x y => F x y c e) (hz a c e)
  rw [sum4_add,sum4_left s g,← sum4_add]
  exact sum4_congr fun a b c e => by unfold f g pairSort; split <;> simp

theorem sorted4_right (s : Finset ℕ) (F : Quad) (hz : ∀ a b c, F a b c c = 0) :
    sum4 s F = sum4 s (rightSort F) := by
  let f : Quad := fun a b c e => if c<e then F a b c e else 0
  let g : Quad := fun a b c e => if c<e then F a b e c else 0
  trans sum4 s (fun a b c e => f a b c e + g a b e c)
  · exact sum4_congr fun a b c e => sorted2 c e (F a b) (hz a b c)
  rw [sum4_add,sum4_right s g,← sum4_add]
  exact sum4_congr fun a b c e => by unfold f g rightSort; split <;> simp

variable {f : Quad}

theorem Alternating.ab (h : Alternating f) (a c e : ℕ) : f a a c e = 0 := by
  linarith only [h.left a a c e]

theorem Alternating.bc (h : Alternating f) (a b e : ℕ) : f a b b e = 0 := by
  linarith only [h.middle a b b e]

theorem Alternating.ce (h : Alternating f) (a b c : ℕ) : f a b c c = 0 := by
  linarith only [h.right a b c c]

theorem Alternating.ac (h : Alternating f) (a b e : ℕ) : f a b a e = 0 := by
  rw [h.middle a a b e,h.ab,neg_zero]

theorem Alternating.ae (h : Alternating f) (a b c : ℕ) : f a b c a = 0 := by
  rw [h.right a b a c,h.ac,neg_zero]

theorem Alternating.be (h : Alternating f) (a b c : ℕ) : f a b c b = 0 := by
  rw [h.right a b b c,h.bc,neg_zero]

end FCI.Cert
