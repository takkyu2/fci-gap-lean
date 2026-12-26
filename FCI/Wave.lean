module

public import FCI.Build

/-!
# The physical many-particle wave function

Read the arguments in order, successively applying the entire value rows.
The last functional takes the vacuum component. Any ordering of the
physical one-particle orbitals gives the same construction up to CAR signs.
-/

@[expose] public section
noncomputable section
namespace FCI.Box
open Fock Jets

abbrev Points (n : ℕ) := Fin n → ℂ

def cons {n : ℕ} (x : ℂ) (z : Points n) : Points (n+1) := Fin.cons x z

@[simp] theorem cons_zero {n : ℕ} (x : ℂ) (z : Points n) : cons x z 0 = x := Fin.cons_zero _ _
@[simp] theorem cons_succ {n : ℕ} (x : ℂ) (z : Points n) (i : Fin n) :
    cons x z i.succ = z i := Fin.cons_succ _ _ _
@[simp] theorem tail_cons {n : ℕ} (x : ℂ) (z : Points n) : Fin.tail (cons x z) = z :=
  Fin.tail_cons _ _

theorem decompose {n : ℕ} (z : Points (n+1)) : cons (z 0) (Fin.tail z) = z :=
  Fin.cons_self_tail z

variable {L H n : ℕ} {θ : Twist} {ψ : State (Orb (Cell L H))}

def measureRow (L H : ℕ) (θ : Twist) :
    (n : ℕ) → Points n → State (Orb (Cell L H)) →ₗ[ℂ] ℂ
  | 0, _ => (observe ∅).toLinearMap
  | n+1, z => (measureRow L H θ n (Fin.tail z)).comp (modes L H θ (z 0) 0)

def wave (L H : ℕ) (θ : Twist) (n : ℕ) : State (Orb (Cell L H)) →ₗ[ℂ] (Points n → ℂ) :=
  LinearMap.pi (measureRow L H θ n)

@[simp] theorem wave_zero (θ : Twist) (ψ : State (Orb (Cell L H))) (z : Points 0) :
    wave L H θ 0 ψ z = ψ ∅ := rfl

theorem wave_cons (θ : Twist) (ψ : State (Orb (Cell L H))) (x : ℂ) (z : Points n) :
    wave L H θ (n+1) ψ (cons x z) = wave L H θ n (oneRow θ ψ x) z := by
  simp only [wave,LinearMap.pi_apply,measureRow,LinearMap.comp_apply,tail_cons,cons_zero,oneRow]

theorem wave_section (θ : Twist) (ψ : State (Orb (Cell L H))) (z : Points n) :
    Section L H θ (fun x => wave L H θ (n+1) ψ (cons x z)) := by
  simp only [wave_cons]
  let a := (measureRow L H θ n z).toContinuousLinearMap
  refine ⟨a.differentiable.comp (one_diff θ ψ),fun w j => ?_⟩
  simp only [wave,LinearMap.pi_apply,oneRow,offset,shift_zero,LinearMap.smul_apply,
    map_smul,smul_eq_mul]

theorem wave_injective (hl : Low θ ψ) (hn : Sector n ψ) (h : wave L H θ n ψ = 0) :
    ψ = 0 := by
  induction n generalizing ψ with
  | zero => exact hn.vacuum (congrFun h (fun _ => 0))
  | succ n ih =>
    apply one_separates hl hn
    intro z
    apply ih (ψ := oneRow θ ψ z) (hl.mode _) (hn.mode _)
    funext w
    rw [← wave_cons,h,Pi.zero_apply,Pi.zero_apply]

end FCI.Box
