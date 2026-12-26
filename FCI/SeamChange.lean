module

public import FCI.SeamAlgebra
public import FCI.SeamSmooth

/-!
# Transferring local strength and conservation through both twists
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

theorem threaded (h : TwistedChange r ε E) :
    ∃ Y₁, Localized r ε Y₁ ∧ (∀ x, star (Y₁ x) = Y₁ x) ∧ hamiltonian E = total seamUnit Y₁ := by
  obtain ⟨Y₁,hY,he⟩ := h
  refine ⟨Y₁,⟨fun x => disk_iff.mpr (hY x).2.2,fun x => (hY x).1⟩,
    fun x => (hY x).2.1,?_⟩
  funext t
  apply ContinuousLinearMap.coe_injective
  simp only [hamiltonian,he,total,phased,Flow.pull_apply]
  rfl

theorem threaded_zero (h : 0 ≤ ε) :
    TwistedChange r ε (fun _ => (0 : Module.End ℂ (Space L H))) := by
  refine ⟨fun _ => 0,fun x => ⟨by rwa [norm_zero],by rw [ContinuousLinearMap.star_eq_adjoint,map_zero],
    Supported.conserves (Supported.zero univ 0),Subalgebra.zero_mem _⟩,?_⟩
  intro t
  simp

theorem threaded_data (h : TwistedChange r ε E) :
    Smooth (fun t => matrixOf (E t)) ∧
    ∀ t, E (turnX t) = E t ∧ E (turnY t) = E t ∧ LocalChange r ε (E t) := by
  obtain ⟨Y₁,hy,hs,he⟩ := threaded h
  have hi (t) : E t = (total seamUnit Y₁ t).toLinearMap :=
    congrArg ContinuousLinearMap.toLinearMap (congrFun he t)
  simp only [hi,(total_turn _ _).1,(total_turn _ _).2,true_and]
  refine ⟨total_smooth Y₁,fun t => ?_⟩
  have hd (x) := seam_keep x t (hy.disk x)
  refine ⟨to_symm ?_,Supported.conserves (Supported.sum (S := univ)
    (fun x _ => Supported.mono (hd x) (subset_univ _))),
    fun x => phased seamUnit x (Y₁ x) t,rfl,fun x => ⟨(seam_norm ..).trans (hy.norm x),
    (disk_iff.mp (hd x)).2⟩⟩
  simp only [total,phased,star_sum,pull_star,hs]

end Flux
end FCI.Box
