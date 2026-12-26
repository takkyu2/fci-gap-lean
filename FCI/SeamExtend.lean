module

public import FCI.SeamAlgebra

/-!
# Every allowed perturbation at zero twist has a local threading of the same strength
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
namespace FCI.Box
open Cooling Fock Screen Flow Flow.Resolution
namespace Flux

variable {L H : ℕ} [NeZero L] [NeZero H] {r R ρ δ η m b M ε : ℝ}
    {A B C D K J U : EndC L H} {x y : Cell L H} {V : Submodule ℂ (Space L H)}
    {n : ℕ} {t : Twist}
variable {X Y P G : EndC L H} {d : Twist} {c s : ℝ}
variable {F Q : Field L H} {W : Cell L H → Field L H}

open _root_.FCI.Frame
open scoped Fin.CommRing ComplexConjugate
variable {z : Cell L H} {u v : Site}

variable {D₀ : ℝ} {Y₁ Y₂ : Terms L H}

open Berry
variable {E : Operators L H}

open scoped InnerProductSpace
open Radius

theorem herm_disk (ha : Disk x r A) : Disk x r (herm A) := by
  have h : Supported (sites (inside x r)) 0 A := ha
  exact (h.add (by simpa only [neg_zero] using h.adj)).smul _

omit [NeZero L] [NeZero H] in
theorem herm_contract (A : EndC L H) : ‖herm A‖ ≤ ‖A‖ := by
  rw [herm,norm_smul,norm_inv,Complex.norm_ofNat]
  have h := norm_add_le A (star A)
  rw [norm_adj] at h
  linarith

theorem thread_extension {T : Module.End ℂ (Space L H)} (h : LocalChange r ε T) :
    ∃ E : Operators L H, TwistedChange r ε E ∧ E 0 = T := by
  obtain ⟨hs,hc,Y,he,hY⟩ := h
  choose D hd hg using fun x => neutral_part (algebra_car (show Y x ∈ algebraAt x r from (hY x).2))
  have hD : ∑ x, D x = boundedOp T := by
    have hu : (∑ x, Y x) = boundedOp T := ContinuousLinearMap.coe_injective he
    apply recover_neutral hc (Supported.sum (fun x _ => (hd x).mono (subset_univ _)))
    rw [← hu]
    intro n w v hw hv
    rw [sum_apply,sum_apply,inner_sum,inner_sum]
    exact sum_congr rfl fun x _ => hg x n w v hw hv
  have hi : star (boundedOp T) = boundedOp T := by rw [Motion.bAdj,hs.adjoint_eq]
  let Y₀ := fun x => herm (D x)
  refine ⟨fun t => (total seamUnit Y₀ t).toLinearMap,
    ⟨Y₀,fun x => ⟨(herm_contract _).trans (((hg x).norm_le (hd x)).trans (hY x).1),
      herm_self _,disk_iff.mp (herm_disk (hd x))⟩,fun t => ?_⟩,?_⟩
  · simp only [total,phased,Flow.pull_apply]
  simp only [total,phased,seam_zero,Flow.pull_one,Y₀,sum_herm D hD hi]
  rfl

end Flux
end FCI.Box
