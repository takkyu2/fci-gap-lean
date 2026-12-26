module

public import FCI.MotionCAR

/-!
# A one-particle evolution implemented by the same quadratic generator on Fock space
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

namespace Motion

open Matrix Flow Cooling
variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : ι → ℂ} {G A B : Matrix ι ι ℂ}
   {U : BOp ι} {s : ℝ}

structure Acts (U : BOp ι) (A : Matrix ι ι ℂ) : Prop where
  unit : U ∈ _root_.unitary (BOp ι)
  rotate : ∀ f, Flow.pull U (annihilate f) = annihilate (f ᵥ* A)

theorem Acts.mode (h : Acts U A) (f : ι → ℂ) (w : State ι) :
    Fock.mode f (U w) = U (Fock.mode (f ᵥ* A) w) := by
  have he := h.rotate f
  rw [Flow.pull_apply] at he
  have hx : U * (star U * annihilate f * U) = annihilate f * U := by
    rw [← mul_assoc,← mul_assoc,show U * star U = 1 from h.unit.2,one_mul]
  rw [he] at hx
  exact DFunLike.congr_fun hx.symm w

theorem evolution_acts {X R : ℝ → Matrix ι ι ℂ} {C : ℝ}
    (h : Driven (fun t => dOp (X t)) C)
    (hs : ∀ t, (X t)ᴴ = -X t) (hu : ∀ t, R t * (R t)ᴴ = 1) (hi : R 0 = 1)
    (he : ∀ t, Slope R (X t * R t) t) (s : ℝ) :
    Acts (ordered (fun t => dOp (X t)) s) (R s) := by
  refine ⟨h.unit s,fun f => ?_⟩
  let T := ordered (fun t => dOp (X t))
  let g := f ᵥ* R s
  let A := fun t => annihilate (g ᵥ* (R t)ᴴ)
  have hd (t) : HasDerivAt (fun t => Flow.pull (T t) (A t)) 0 t := by
    simpa only [neg_add_cancel,map_zero] using!
      h.pull_deriv (tangent_lift (he t) (hs t) g)
  have hh := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) s 0
  simpa only [T,A,g,hi,conjTranspose_one,vecMul_one,vecMul_vecMul,hu,
    Matrix.mul_one,h.init,pull_one] using! hh

theorem Acts.inner (h : Acts U A) (v w : State ι) : ⟪U v,U w⟫_ℂ = ⟪v,w⟫_ℂ :=
  (⟨U.toLinearMap,unit_vec h.unit⟩ : State ι →ₗᵢ[ℂ] State ι).inner_map_map _ _

end Motion
end FCI.Box
