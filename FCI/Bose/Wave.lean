module

public import FCI.Bose.Upper
public import FCI.Wave

/-!
# Ordered evaluation of a hard-core state
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock

open _root_.FCI.Frame
variable {L H : ℕ} {x y : ℝ} {z w u : ℂ} {i j : Site} {α β : Fin 2}

open Matrix

open Box
variable {N n : ℕ} {θ : Twist} {ψ : Space L H} {p : Orb (Cell L H)}

def measureRow (L H : ℕ) (θ : Twist) :
    (n : ℕ) → Points n → State (Orb (Cell L H)) →ₗ[ℂ] ℂ
  | 0, _ => (observe ∅).toLinearMap
  | n+1, z => (measureRow L H θ n (Fin.tail z)).comp (probe L H θ (z 0))

def wave (L H : ℕ) (θ : Twist) (n : ℕ) : State (Orb (Cell L H)) →ₗ[ℂ] (Points n → ℂ) :=
  LinearMap.pi (measureRow L H θ n)

@[simp] theorem wave_zero (θ : Twist) (ψ : State (Orb (Cell L H))) (z : Points 0) :
    wave L H θ 0 ψ z = ψ ∅ := rfl

theorem wave_cons (θ : Twist) (ψ : State (Orb (Cell L H))) (x : ℂ) (z : Points n) :
    wave L H θ (n+1) ψ (Box.cons x z) = wave L H θ n (probe L H θ x ψ) z := by
  simp only [wave,LinearMap.pi_apply,measureRow,LinearMap.comp_apply,Box.tail_cons,cons_zero]

theorem wave_sheet (θ : Twist) (ψ : Space L H) (z : Points n) :
    Sheet L H θ (fun x => wave L H θ (n+1) ψ (Box.cons x z)) := by
  simp only [wave_cons]
  let a := (measureRow L H θ n z).toContinuousLinearMap
  have hd : Differentiable ℂ (fun t => probe L H θ t ψ) :=
    fun w => (probe_velocity θ ψ w).differentiableAt
  refine ⟨a.differentiable.comp hd,fun w j => ?_⟩
  simp only [wave,LinearMap.pi_apply,offset,probe_turn,map_smul,smul_eq_mul]

theorem wave_injective (hl : Low (plane L H θ) ψ) (hn : Sector n ψ) (h : wave L H θ n ψ = 0) :
    ψ = 0 := by
  induction n generalizing ψ with
  | zero => exact hn.vacuum (congrFun h (fun _ => 0))
  | succ n ih =>
    by_contra hne
    obtain ⟨z,_,hz⟩ := exists_probe hl hn hne dense_univ
    apply hz
    apply ih (ψ := probe L H θ z ψ) (hl.row _) (take_sector hn _)
    funext w
    rw [← wave_cons,h,Pi.zero_apply,Pi.zero_apply]

end FCI.Bose
