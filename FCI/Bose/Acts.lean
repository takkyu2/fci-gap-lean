module

public import FCI.Bose.Magnetic

/-!
# Displacements preserve symmetry and the hard-core constraint
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock
open _root_.FCI.Frame Box

variable {L H n : ℕ} {θ η : Twist} {u : ℂ} {f : Points n → ℂ}

def Sends (L H : ℕ) (θ η : Twist) (u : ℂ) : Prop :=
  ∀ z j, Complex.exp (skew (offset (2*L) H j) u/2) *
    seam θ L H j z = seam η L H j z

theorem Sends.section_slideHalf (hu : Sends L H θ η u) {g : ℂ → ℂ} (hg : Sheet L H θ g) :
    Sheet L H η (slideHalf u g) := by
  refine ⟨slideHalf_diff hg.entire _,fun z j => ?_⟩
  rw [slideHalf_rule hg,hu z j]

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
      rw [Exclusion] at hf ⊢
      constructor
      · intro x y w
        rw [hf.2.1.1 x y w]
      intro x w
      rw [hf.2.1.2 x w,mul_zero]

theorem transport_first (f : Points (n+1) → ℂ) (u : ℂ) (z : Points n) :
    (fun x => transport (n+1) u f (Box.cons x z)) =
    fun x => (∏ i, displacer u (z i)) *
      slideHalf u (fun y => f (Box.cons y (fun i => z i+u))) x := by
  funext x
  rw [transport_cons,transport_apply,slideHalf,mul_left_comm]

theorem Compatible.transport (hf : Compatible L H θ n f) (hu : Sends L H θ η u) :
    Compatible L H η n (transport n u f) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [Compatible] at hf ⊢
    refine ⟨?_,?_,?_⟩
    · intro z
      rw [transport_first]
      exact (hu.section_slideHalf (hf.1 _)).const_mul _
    · cases n with
      | zero => trivial
      | succ n =>
        rw [Exclusion] at hf ⊢
        constructor
        · intro x y w
          rw [transport_cons,transport_cons,transport_cons,transport_cons,transport_apply,transport_apply]
          rw [hf.2.1.1]
          ring
        intro x w
        rw [transport_cons,transport_cons,transport_apply,hf.2.1.2,mul_zero,mul_zero,mul_zero]
    · intro x
      simp only [transport_cons]
      exact (ih (hf.2.2 (x+u))).const_mul _

theorem Sends.images [NeZero L] [NeZero H] (hu : Sends L H θ η u)
    (hf : f ∈ images L H θ n) : transport n u f ∈ images L H η n := by
  exact in_images ((images_iff.mp hf).transport hu)

end FCI.Bose
