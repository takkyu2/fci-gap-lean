module

public import FCI.MetricLink
public import FCI.CenterBox

/-!
# Every twisted cell translation preserves each physical hole space
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

namespace MetricPath

open Flow Screen
variable [NeZero L] [NeZero H] {θ : Twist} {u x : Cell L H} {T : Op (Index L H)}
  {n N : ℕ} {l ν M : ℝ} {A : EndC L H}
variable (ht : Implements T (shiftCell u) (border θ u))
include ht

theorem shift_unit : boundedOp T ∈ _root_.unitary (EndC L H) := by
  let U := boundedOp T
  have hu : Function.Surjective U :=
    LinearMap.injective_iff_surjective.mp (⟨T,ht.norm⟩ : Space L H →ₗᵢ[ℂ] Space L H).injective
  have hh (v) : star U (U v) = v := by
    apply ext_inner_left ℂ
    intro w
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
    exact ht.inner_eq ..
  refine ⟨ContinuousLinearMap.ext hh,ContinuousLinearMap.ext fun v => ?_⟩
  obtain ⟨v,rfl⟩ := hu v
  change U (star U (U v)) = U v
  rw [hh]

theorem shift_zero {v : Space L H} (hv : v ∈ ground L H θ n) :
    T v ∈ ground L H θ n := by
  have h : ZeroMode θ n v := hv
  refine show ZeroMode θ n (T v) from
    ⟨mem_sector.mp (ht.conserves.sector n v (mem_sector.mpr h.sector)),?_,?_⟩
  · intro i
    rw [ht.rows (twisted_complement θ u i),h.low,map_zero,smul_zero]
  · have he : mOperator L H (original θ) (T v) = T (mOperator L H (original θ) v) :=
      DFunLike.congr_fun (covariant (t := original θ) ht).eq.symm v
    apply contact_zero.mp
    change mContact (original θ) (T v) = 0
    rw [← m_energy,energy,he,ht.inner_eq]
    exact (m_energy (original θ) v).trans (contact_zero.mpr h.pair)

theorem shift_back {v : Space L H} (hv : v ∈ ground L H θ n) :
    star (boundedOp T) v ∈ ground L H θ n := by
  let V := ground L H θ n
  let F : V →ₗ[ℂ] V := T.restrict (fun _ h => shift_zero ht h)
  have hi : Function.Injective F := fun _ _ e =>
    Subtype.ext ((⟨T,ht.norm⟩ : Space L H →ₗᵢ[ℂ] Space L H).injective (congrArg Subtype.val e))
  obtain ⟨w,hw⟩ := LinearMap.injective_iff_surjective.mp hi ⟨v,hv⟩
  have he : boundedOp T w.val = v := congrArg Subtype.val hw
  rw [← he,← mul_apply_eq_comp,
    show star (boundedOp T) * boundedOp T = 1 from (shift_unit ht).1,one_apply_eq_self]
  exact w.property

end MetricPath
end FCI.Box
