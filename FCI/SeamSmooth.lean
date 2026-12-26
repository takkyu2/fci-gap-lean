module

public import FCI.SeamSlope

/-!
# Physical turn periodicity and smoothness before taking spectral projectors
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

open Matrix Berry
variable {f g : Config L H → ℂ}

omit [NeZero L] [NeZero H]

open scoped ContDiff

def wireMatrix (x : Cell L H) (t : Twist) : Square L H :=
  Matrix.diagonal fun s => cis (phaseSum x s t)

theorem wire_smooth (x : Cell L H) : Smooth (wireMatrix x) := by
  intro i j
  by_cases h : i = j
  · subst j
    simp only [wireMatrix,diagonal_apply_eq]
    have hh : ContDiff ℝ ∞ (phaseSum x i) := by unfold phaseSum angle; fun_prop
    exact ((Complex.ofRealCLM.contDiff.comp hh).mul contDiff_const).cexp
  simp only [wireMatrix,diagonal_apply_ne _ h]
  exact contDiff_const

theorem seam_axis (x : Cell L H) (t : Twist) (hd : Axis d) :
    seamUnit x (t+(2*π) • d) = seamUnit x t := by
  rw [seam_eq,seam_eq]
  apply congrArg diagOp
  funext s
  have hi : ∃ j : ℤ, phaseSum x s d = j := by
    rcases hd with rfl|rfl
    · exact ⟨∑ i ∈ s, axisJump x.1 i.1.1,by simp [phaseSum,angle,dx]⟩
    · exact ⟨∑ i ∈ s, axisJump x.2 i.1.2,by simp [phaseSum,angle,dy]⟩
  obtain ⟨j,hj⟩ := hi
  rw [phase_line,hj,cis_add,cis_one,mul_one]

theorem seam_turn (x : Cell L H) (t : Twist) :
    seamUnit x (turnX t) = seamUnit x t ∧ seamUnit x (turnY t) = seamUnit x t := by
  have hx : turnX t = t+(2*π) • dx := by ext <;> simp [turnX,dx]
  have hy : turnY t = t+(2*π) • dy := by ext <;> simp [turnY,dy]
  rw [hx,hy]
  exact ⟨seam_axis x t (.inl rfl),seam_axis x t (.inr rfl)⟩

theorem matrix_act (A : Square L H) : matrixOf (act A).toLinearMap = A :=
  LinearEquiv.symm_apply_apply Matrix.toEuclideanLin A

theorem seam_matrix (Y₁ : Terms L H) (t : Twist) :
    matrixOf (total seamUnit Y₁ t).toLinearMap =
      ∑ y, (wireMatrix y t)ᴴ * matrixOf (Y₁ y).toLinearMap * wireMatrix y t := by
  rw [← matrix_act (∑ y, _),map_sum]
  simp only [act_mul,← act_star,act_matrix]
  rfl

theorem total_smooth (Y₁ : Terms L H) :
    Smooth (fun t => matrixOf (total seamUnit Y₁ t).toLinearMap) := by
  intro i j
  simp only [seam_matrix,Matrix.sum_apply]
  apply ContDiff.sum
  intro x _
  have h : Smooth (fun _ => matrixOf (Y₁ x).toLinearMap) := fun _ _ => contDiff_const
  exact (((wire_smooth x).adj.mul h).mul (wire_smooth x)) i j

theorem total_turn (Y₁ : Terms L H) (t : Twist) :
    total seamUnit Y₁ (turnX t) = total seamUnit Y₁ t ∧
    total seamUnit Y₁ (turnY t) = total seamUnit Y₁ t := by
  simp only [total,phased,(seam_turn _ _).1,(seam_turn _ _).2,and_self]

end Flux
end FCI.Box
