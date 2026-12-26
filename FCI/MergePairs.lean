module

public import FCI.PairSign

/-!
# Six shuffles of two ordered pairs
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Cert

def sorted (F : Quad) : Quad := fun a b c e =>
  if a<b ∧ b<c ∧ c<e then F a b c e else 0

def merge₁ (F : Quad) : Quad := sorted F
def merge₂ (F : Quad) : Quad := sorted fun a b c e => F a c b e
def merge₃ (F : Quad) : Quad := sorted fun a b c e => F a e b c
def merge₄ (F : Quad) : Quad := sorted fun a b c e => F b c a e
def merge₅ (F : Quad) : Quad := sorted fun a b c e => F b e a c
def merge₆ (F : Quad) : Quad := sorted fun a b c e => F c e a b

theorem six_cases (F : Quad)
    (hz : ∀ a b c e, a=c ∨ a=e ∨ b=c ∨ b=e → F a b c e = 0) (a b c e : ℕ) :
    paired F a b c e =
      merge₁ F a b c e + merge₂ F a c b e + merge₃ F a c e b +
      merge₄ F c a b e + merge₅ F c a e b + merge₆ F c e a b := by
  unfold paired merge₁ merge₂ merge₃ merge₄ merge₅ merge₆ sorted
  split_ifs <;> first | omega | simp only [add_zero,zero_add]
  apply hz; omega

theorem sum4_aceb (s : Finset ℕ) (F : Quad) :
    sum4 s (fun a b c e => F a c e b) = sum4 s F :=
  (sum4_middle s (fun a b c e => F a b e c)).trans (sum4_right s F)

theorem sum4_cabe (s : Finset ℕ) (F : Quad) :
    sum4 s (fun a b c e => F c a b e) = sum4 s F :=
  (sum4_middle s (fun a b c e => F b a c e)).trans (sum4_left s F)

theorem sum4_caeb (s : Finset ℕ) (F : Quad) :
    sum4 s (fun a b c e => F c a e b) = sum4 s F :=
  (sum4_aceb s (fun a b c e => F b a c e)).trans (sum4_left s F)

theorem sum4_ceab (s : Finset ℕ) (F : Quad) :
    sum4 s (fun a b c e => F c e a b) = sum4 s F :=
  (sum4_caeb s (fun a b c e => F a c b e)).trans (sum4_middle s F)

def merged (F : Quad) : Quad := fun a b c e =>
  merge₁ F a b c e + merge₂ F a b c e + merge₃ F a b c e +
    merge₄ F a b c e + merge₅ F a b c e + merge₆ F a b c e

theorem merge_sum (s : Finset ℕ) (F : Quad)
    (hz : ∀ a b c e, a=c ∨ a=e ∨ b=c ∨ b=e → F a b c e = 0) :
    sum4 s (paired F) = sum4 s (merged F) := by
  rw [sum4_congr (six_cases F hz)]
  unfold merged
  simp only [sum4_add]
  rw [sum4_middle s (merge₂ F),sum4_aceb s (merge₃ F),sum4_cabe s (merge₄ F),
    sum4_caeb s (merge₅ F),sum4_ceab s (merge₆ F)]

def determinant (d i : ℕ) (f : Quad) : Quad := fun a b c e =>
  if a<b ∧ b<c ∧ c<e ∧ a+b+c+e=d+1 then 2*f a b c e*(contact d a b c e i:ℝ) else 0

theorem contact_sign {f : Quad} (h : Alternating f) (d i : ℕ) :
    merged (wedge d i f) = determinant d i f := by
  funext a b c e
  have h₂ := h.middle a b c e
  have h₃ : f a e b c = f a b c e := by rw [h.middle a b e c,h.right,neg_neg]
  have h₄ : f b c a e = f a b c e := by rw [h.middle b a c e,h.left,neg_neg]
  have h₅ : f b e a c = -f a b c e := by rw [h.middle b a e c,h.left,h.right,neg_neg]
  have h₆ : f c e a b = f a b c e := by
    rw [h.middle c a e b,h.left a c e b,h.right a c b e,h₂,neg_neg,neg_neg]
  simp only [merged,merge₁,merge₂,merge₃,merge₄,merge₅,merge₆,sorted,wedge,determinant,
    show a+c+b+e=a+b+c+e by omega,show a+e+b+c=a+b+c+e by omega,
    show b+c+a+e=a+b+c+e by omega,show b+e+a+c=a+b+c+e by omega,
    show c+e+a+b=a+b+c+e by omega]
  split_ifs <;> first | omega | simp only [add_zero] |
    simp only [h₂,h₃,h₄,h₅,h₆,contact,Int.cast_add,Int.cast_sub]; ring

theorem contact_sum {f : Quad} (h : Alternating f) (s : Finset ℕ) {d i : ℕ}
    (hd : d ≤ 26) (hi : 2*i+1 ≤ d) :
    sum4 s (elementary d (2*i+1) f) = sum4 s (determinant d i f) := by
  rw [wedge_sum h s hd hi,merge_sum,contact_sign h]
  intro a b c e hz
  rcases hz with rfl|rfl|rfl|rfl <;> simp [wedge,h.ac,h.ae,h.bc,h.be]

end FCI.Cert
