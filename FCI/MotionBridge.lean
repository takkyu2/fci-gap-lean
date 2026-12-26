module

public import FCI.MotionRead

/-!
# Composition and support of magnetic transport on the lower line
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
variable (k : Twist) (u v z w : ℂ)

def relay (k : Twist) (u : ℂ) : Two :=
  Matrix.of fun i j => read (k+kick u) i (slide u (beam k j))

theorem relay_apply :
    rowAt (k+kick u) z ᵥ* relay k u = shiftAmp u z • rowAt k (z+u) := by
  funext j
  exact read_expand _ z ((mono_sends k u).section_slide (beam_section k j))

theorem read_row (A : Two) (i j : Fin 2) :
    read k i (fun z => (rowAt k z ᵥ* A) j) = (proj k * A) i j := by
  simpa only [read_beam] using! read_sum k (fun l => (beam_section k l).entire)
    (fun p => A p j) i

theorem relay_left : proj (k+kick u) * relay k u = relay k u := by
  apply Matrix.ext
  intro i j
  rw [← read_row]
  simp only [relay_apply]
  rfl

theorem by_rows {A B : Two} (h₁ : proj k*A=A) (h₂ : proj k*B=B)
    (he : ∀ z, rowAt k z ᵥ* A = rowAt k z ᵥ* B) : A = B := by
  apply Matrix.ext
  intro i j
  conv_lhs => rw [← h₁,← read_row]
  conv_rhs => rw [← h₂,← read_row]
  simp only [he]

theorem relay_right : relay k u * proj k = relay k u := by
  refine by_rows (k+kick u) (by rw [← Matrix.mul_assoc,relay_left]) (relay_left k u) (fun z => ?_)
  rw [← vecMul_vecMul,relay_apply,smul_vecMul,project]

theorem relay_id : relay k 0 = proj k := by
  apply Matrix.ext
  intro i j
  have h (f : ℂ → ℂ) : slide 0 f = f := by ext; simp [slide,shiftAmp]
  rw [relay,of_apply,kick_zero,add_zero,h,read_beam]

theorem relay_comp (ha : areaPhase v u = 1) :
    relay (k+kick u) v * relay k u = relay k (u+v) := by
  refine by_rows (k+kick (u+v)) ?_ (relay_left k _) (fun z => ?_)
  · rw [kick_add,← add_assoc,← Matrix.mul_assoc,relay_left]
  have hv : rowAt (k+kick (u+v)) z ᵥ* relay (k+kick u) v =
      shiftAmp v z • rowAt (k+kick u) (z+v) := by
    rw [kick_add,← add_assoc,relay_apply]
  rw [relay_apply k (u+v),← vecMul_vecMul,hv,smul_vecMul,relay_apply,smul_smul,
    amp_product,ha,one_mul,add_assoc,add_comm v u]

end Motion
end FCI.Box
