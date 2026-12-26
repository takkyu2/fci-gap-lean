module

public import FCI.Magnetic

/-!
# Translation acts on the entire space of zero-mode wave functions
-/

@[expose] public section
noncomputable section
open Finset
open scoped ComplexConjugate
namespace FCI.Box
open _root_.FCI.Frame

variable {L H n : ℕ} {θ η : Twist} {u : ℂ} {f : Points n → ℂ}

def Sends (L H : ℕ) (θ η : Twist) (u : ℂ) : Prop :=
  ∀ z j, Complex.exp (conj (offset L H j)*u-conj u*offset L H j) *
    twistFactor θ L H j z = twistFactor η L H j z

theorem Sends.section_slide (hu : Sends L H θ η u) {g : ℂ → ℂ} (hg : Section L H θ g) :
    Section L H η (slide u g) := by
  refine ⟨slide_diff hg.entire _,fun z j => ?_⟩
  rw [slide_rule hg,hu z j]

theorem Compatible.const_mul (hf : Compatible L H θ n f) (a : ℂ) :
    Compatible L H θ n (fun z => a*f z) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [Compatible] at hf ⊢
    refine ⟨fun z => (hf.1 z).const_mul _,?_,fun x => ih (hf.2.2 x)⟩
    cases n with
    | zero => trivial
    | succ n =>
      rw [Skew]
      intro x y w
      rw [hf.2.1 x y w,mul_neg]

theorem move_first (f : Points (n+1) → ℂ) (u : ℂ) (z : Points n) :
    (fun x => move (n+1) u f (cons x z)) =
    fun x => (∏ i, shiftAmp u (z i)) *
      slide u (fun y => f (cons y (fun i => z i+u))) x := by
  funext x
  rw [move_cons,move_apply,slide,mul_left_comm]

theorem Compatible.move (hf : Compatible L H θ n f) (hu : Sends L H θ η u) :
    Compatible L H η n (move n u f) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [Compatible] at hf ⊢
    refine ⟨?_,?_,?_⟩
    · intro z
      rw [move_first]
      exact (hu.section_slide (hf.1 _)).const_mul _
    · cases n with
      | zero => trivial
      | succ n =>
        rw [Skew]
        intro x y w
        rw [move_cons,move_cons,move_cons,move_cons,move_apply,move_apply]
        rw [hf.2.1]
        ring
    · intro x
      simp only [move_cons]
      exact (ih (hf.2.2 (x+u))).const_mul _

theorem Diagonal.move {f : Points n → ℂ} (hf : Compatible L H θ n f)
    (hd : Diagonal n f) (u : ℂ) : Diagonal n (move n u f) := by
  match n with
  | 0 => trivial
  | 1 => trivial
  | n+2 =>
    rw [Diagonal] at hd ⊢
    rw [Compatible] at hf
    intro z w
    let v := fun i => w i+u
    let g := fun x => f (cons x (cons (z+u) v))
    have hg : Differentiable ℂ g := (hf.1 _).entire
    have h0 : g (z+u) = 0 := by
      have h : g (z+u) = -g (z+u) := hf.2.1 (z+u) (z+u) v
      exact (mul_eq_zero.mp (show (2:ℂ)*g (z+u) = 0 by
        rw [two_mul,← neg_eq_iff_add_eq_zero];exact h.symm)).resolve_left (by norm_num)
    have h1 : HasDerivAt (fun x => g (x+u)) 0 z := by
      have h' : HasDerivAt g 0 (z+u) := (hd (z+u) v) ▸ (hg (z+u)).hasDerivAt
      simpa only [Function.comp_def,zero_mul] using! h'.comp z ((hasDerivAt_id' z).add_const u)
    have hs : HasDerivAt (slide u g) 0 z := by
      simpa only [h0,mul_zero,zero_add] using! ((amp_diff u z).hasDerivAt.mul h1)
    have he : (fun i => cons z w i + u) = cons (z+u) v := by
      funext i
      cases i using Fin.cases <;> simp [v]
    rw [move_first,he]
    exact (by simpa using! (hs.const_mul (∏ i, shiftAmp u (cons z w i))).deriv)

theorem Sends.images [NeZero L] [NeZero H] (hu : Sends L H θ η u)
    (hf : f ∈ images L H θ n) : move n u f ∈ images L H η n := by
  obtain ⟨hc,hd⟩ := images_iff.mp hf
  exact in_images (hc.move hu) (hd.move hc u)

end FCI.Box
