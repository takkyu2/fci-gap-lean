module

public import FCI.MotionActs

/-!
# Equivariance of projected particle numbers under one-body transport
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

theorem Acts.projection (h : Acts U A) (hu : Aᴴ*A = 1)
    (hb : Projector B) (hg : Projector G) (he : B*A=A*G) :
    Flow.pull U (dOp B) = dOp G := by
  have hx : (B*A)ᴴ * (B*A) = G := by
    rw [he,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Gᴴ,hu,Matrix.mul_one,
      hg.symm,hg.idem]
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro w
  rw [Flow.pull_apply,mul_apply_eq_comp,mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
  change ⟪U w,dΓ B (U v)⟫_ℂ = ⟪w,dΓ G v⟫_ℂ
  rw [hb.inner]
  conv_rhs => rw [← hx,gram_inner]
  simp only [h.mode,h.inner]
  rfl

theorem Acts.charge (h : Acts U A) (hu : Aᴴ*A = 1) :
    Flow.pull U (boundedOp (Fock.charge ι)) = boundedOp (Fock.charge ι) := by
  have hh : Projector (1 : Matrix ι ι ℂ) := ⟨conjTranspose_one,Matrix.one_mul _⟩
  exact h.projection hu hh hh (by rw [Matrix.one_mul,Matrix.mul_one])

theorem Acts.conserves (h : Acts U A) (hu : Aᴴ*A = 1) : Conserves U.toLinearMap := by
  have he := h.charge hu
  rw [Flow.pull_apply] at he
  have hx : boundedOp (Fock.charge ι)*U = U*boundedOp (Fock.charge ι) := by
    conv_rhs => rw [← he,← mul_assoc,← mul_assoc,show U*star U=1 from h.unit.2,one_mul]
  exact fun w => DFunLike.congr_fun hx w

end Motion
end FCI.Box
