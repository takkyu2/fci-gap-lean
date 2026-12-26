module

public import FCI.Detectors

/-!
# Reading the last particle as a scalar section
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Fock
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ψ : State ι}

theorem Sector.vacuum (h : Sector 0 ψ) (he : ψ ∅ = 0) : ψ = 0 := by
  apply PiLp.ext
  intro s
  by_contra hn
  have hz := card_eq_zero.mp (h s hn)
  exact hn (hz.symm ▸ he)

end FCI.Fock

namespace FCI.Box
open _root_.FCI.Frame Fock Jets

variable {L H : ℕ} {θ : Twist} {ψ : State (Orb (Cell L H))}

def readLast (θ : Twist) (ψ : State (Orb (Cell L H))) (z : ℂ) :=
  observe ∅ (oneRow θ ψ z)

theorem read_section (θ : Twist) (ψ : State (Orb (Cell L H))) :
    Section L H θ (readLast θ ψ) := by
  refine ⟨(observe ∅).differentiable.comp (one_diff θ ψ),fun z j => ?_⟩
  rw [readLast, oneRow,offset,shift_zero,LinearMap.smul_apply,map_smul,
    smul_eq_mul,readLast,oneRow]

theorem read_jet (θ : Twist) (ψ : State (Orb (Cell L H))) (z : ℂ) (k : ℕ) :
    iteratedDeriv k (readLast θ ψ) z = observe ∅ (modes L H θ z k ψ) := by
  induction k generalizing z with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ k ih =>
    rw [iteratedDeriv_succ,funext ih]
    exact ((observe ∅).hasFDerivAt.comp_hasDerivAt z (single (row_diff θ) k ψ z)).deriv

theorem read_injective (hl : Low θ ψ) (hn : Sector 1 ψ)
    (hr : readLast θ ψ = 0) : ψ = 0 := by
  apply one_separates hl hn
  intro z
  have h : Sector 0 (oneRow θ ψ z) := hn.mode _
  exact h.vacuum (congrFun hr z)

theorem read_vanishes {α : Type} {t : α → ℂ} {b : α → ℕ}
    (hp : Pinned θ t b ψ) (hb : ∀ x, b x ≤ 3) :
    Vanishes L H t b (readLast θ ψ) := by
  intro x j k hk
  rw [read_jet, hp.translate hb hk, map_zero]

end FCI.Box
