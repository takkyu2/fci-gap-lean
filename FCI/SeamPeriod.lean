module

public import FCI.SeamBudget

/-!
# Extending the pointwise bounds to the entire universal cover of twists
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
variable {κ a ℓ ν : ℝ} {S : Family L H} {E : Operators L H} {N R₀ : ℕ} {hr : 0 < r}

omit [NeZero L] [NeZero H]

def Deviation (S : Family L H) (b : ℝ) (t : Twist) : Prop :=
  ‖equalHall S t-1/3‖ ≤ b ∧
  ‖unitHall • (field S t*rotation S t*field S t)-(1/3:ℂ) • field S t‖ ≤ b

theorem along_period (h : Function.Periodic F d) (e : Twist) (ht : Along F e t A) :
    Along F e (t+d) A := by
  simp only [Along,add_right_comm t d,h _]
  exact ht

theorem rotation_periodic (hs : Smooth S) (hp : Function.Periodic S d) :
    Function.Periodic (rotation S) d := by
  have hh : Function.Periodic (field S) d := hp.comp act
  intro t
  have he (e) : act (Berry.D e S (t+d)) = act (Berry.D e S t) :=
    (field_along hs _ _).unique (along_period hh e (field_along hs _ _))
  simp only [rotation,he]

theorem deviation_period (hs : Smooth S) (hp : Function.Periodic S d) (b : ℝ) :
    Function.Periodic (Deviation S b) d := by
  have hh : Function.Periodic (field S) d := hp.comp act
  intro t
  simp only [Deviation,rotation_eq,hh t,rotation_periodic hs hp t]

theorem period_cell {P : Twist → Prop} (hx : Function.Periodic P (2*π,0))
    (hy : Function.Periodic P (0,2*π)) (h : ∀ t ∈ Berry.cell, P t) (t : Twist) : P t := by
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico (by positivity : 0 < 2*π) t.1 0
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico (by positivity : 0 < 2*π) t.2 0
  rw [← hx.sub_zsmul_eq m,← hy.sub_zsmul_eq n]
  apply h
  simp only [zero_add] at hm hn
  constructor
  · simpa using Set.Ico_subset_Icc_self hm
  · simpa using Set.Ico_subset_Icc_self hn

theorem all_twists (h : OccupiedTriple N E S) (he : ∀ t ∈ Berry.cell, Deviation S b t) :
    ∀ t, Deviation S b t := by
  have hx : Function.Periodic S (2*π,0) := by
    intro t
    rw [show t+(2*π,0) = turnX t by ext <;> simp [turnX]]
    exact (h.2.2 t).1
  have hy : Function.Periodic S (0,2*π) := by
    intro t
    rw [show t+(0,2*π) = turnY t by ext <;> simp [turnY]]
    exact (h.2.2 t).2.1
  exact period_cell (deviation_period h.1 hx b) (deviation_period h.1 hy b) he

end Flux
end FCI.Box
