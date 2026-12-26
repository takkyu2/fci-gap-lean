module

public import FCI.Bose.Cert.Form
public import FCI.MergePairs

/-!
# Reindexing exchangeable factorial jets, with repeated labels allowed
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.EvenCert
open FCI.Cert

structure Symmetric (f : Quad) : Prop where
  left : ∀ a b c e, f b a c e = f a b c e
  middle : ∀ a b c e, f a c b e = f a b c e
  right : ∀ a b c e, f a b e c = f a b c e

theorem sym_sum (s : Finset ℕ) (F : Quad) :
    sum4 s (fun a b c e =>
      F a b c e + F a c b e + F a e b c + F b c a e + F b e a c + F c e a b) =
      6 * sum4 s F := by
  simp only [sum4_add]
  have h₃ : sum4 s (fun a b c e => F a e b c) = sum4 s F :=
    (sum4_right s (fun a b c e => F a c b e)).trans (sum4_middle s F)
  have h₄ : sum4 s (fun a b c e => F b c a e) = sum4 s F :=
    (sum4_left s (fun a b c e => F a c b e)).trans (sum4_middle s F)
  have h₅ : sum4 s (fun a b c e => F b e a c) = sum4 s F :=
    (sum4_left s (fun a b c e => F a e b c)).trans h₃
  rw [sum4_middle s F,h₃,h₄,h₅,sum4_ceab s F]
  ring

def picked (d : ℕ) (f : Quad) (A : ℕ → ℕ → ℕ → ℝ) : Quad := fun a b c e =>
  if a+b+c+e=d then f a b c e * A a b c else 0

theorem pick_six {f : Quad} (h : Symmetric f) (s : Finset ℕ) (d : ℕ)
    (A : ℕ → ℕ → ℕ → ℝ) :
    sum4 s (fun a b c e => if a+b+c+e=d then f a b c e *
       (A a b c + A a c b + A a e b + A b c a + A b e a + A c e a) else 0) =
      6 * sum4 s (picked d f A) := by
  rw [← sym_sum]
  apply sum4_congr
  intro a b c e
  have h₃ : f a e b c = f a b c e := (h.middle _ _ _ _).trans (h.right ..)
  have h₄ : f b c a e = f a b c e := (h.middle _ _ _ _).trans (h.left ..)
  have h₅ : f b e a c = f a b c e :=
    (h.middle _ _ _ _).trans ((h.left _ _ _ _).trans (h.right ..))
  have h₆ : f c e a b = f a b c e :=
    (h.middle _ _ _ _).trans ((h.left _ _ _ _).trans
      ((h.right _ _ _ _).trans (h.middle ..)))
  simp only [picked,show a+c+b+e=a+b+c+e by omega,show a+e+b+c=a+b+c+e by omega,
    show b+c+a+e=a+b+c+e by omega,show b+e+a+c=a+b+c+e by omega,
    show c+e+a+b=a+b+c+e by omega,h₃,h₄,h₅,h₆,h.middle a b c e]
  split <;> ring

end FCI.EvenCert
