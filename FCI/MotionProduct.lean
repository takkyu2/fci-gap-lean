module

public import FCI.MotionRowsCost

/-!
# Exact telescoping of changes in products of graded interaction rows
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

namespace Motion

open Matrix
variable [NeZero L] [NeZero H] (θ : Twist) (u v z : ℂ)

structure Change (x : Cell L H) (r : ℝ) (d : ℤ) (M k : ℝ) (A B : EndC L H) : Prop where
  before : Nonempty (RadialTerms x r d M A)
  after : Nonempty (RadialTerms x r d M B)
  diff : Nonempty (RadialTerms x r d (k*M) (B-A))

namespace Change

variable {x : Cell L H} {r M N k l : ℝ} {d e : ℤ} {A B F G : EndC L H}

theorem adj (h : Change x r d M k A B) : Change x r (-d) M k (star A) (star B) := by
  obtain ⟨⟨a⟩,⟨b⟩,⟨c⟩⟩ := h
  exact ⟨⟨a.adj⟩,⟨b.adj⟩,⟨by rw [← star_sub B A]; exact c.adj⟩⟩

theorem mul (h : Change x r d M k A B) (g : Change x r e N l F G) :
    Change x r (d+e) (M*N) (k+l) (A*F) (B*G) := by
  obtain ⟨⟨a⟩,⟨b⟩,⟨c⟩⟩ := h
  obtain ⟨⟨u⟩,⟨v⟩,⟨w⟩⟩ := g
  refine ⟨⟨a.product u⟩,⟨b.product v⟩,?_⟩
  rw [show B*G-A*F = (B-A)*G+A*(G-F) by rw [sub_mul,mul_sub]; abel]
  exact ⟨(together (c.product v) (a.product w)).mono (by ring_nf; exact le_rfl)⟩

end Change

end Motion
end FCI.Box
