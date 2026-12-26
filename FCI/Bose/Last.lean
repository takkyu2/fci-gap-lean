module

public import FCI.Bose.Detectors
public import FCI.Last

/-!
# Reading the final hard-core particle as a section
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

variable {I : Type} {t : I → ℂ} {b : I → ℕ} {a : ℂ}

def readLast (θ : Twist) (ψ : Space L H) (z : ℂ) :=
  observe ∅ (probe L H θ z ψ)

theorem read_sheet (θ : Twist) (ψ : Space L H) : Sheet L H θ (readLast θ ψ) := by
  have hd : Differentiable ℂ (fun z => probe L H θ z ψ) :=
    fun z => (probe_velocity θ ψ z).differentiableAt
  refine ⟨(observe ∅).differentiable.comp hd,fun z j => ?_⟩
  rw [readLast,offset,probe_turn,map_smul,smul_eq_mul,readLast]

theorem read_jet (θ : Twist) (ψ : Space L H) (z : ℂ) (k : ℕ) (hk : k < 2) :
    iteratedDeriv k (readLast θ ψ) z = observe ∅ (jet L H θ z k ψ) := by
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
  · rw [iteratedDeriv_zero]; rfl
  rw [iteratedDeriv_one]
  exact ((observe ∅).hasFDerivAt.comp_hasDerivAt z (probe_velocity θ ψ z)).deriv

theorem read_injective (hl : Low (plane L H θ) ψ) (hn : Sector 1 ψ)
    (hr : readLast θ ψ = 0) : ψ = 0 := by
  by_contra hne
  obtain ⟨z,_,hz⟩ := exists_probe hl hn hne dense_univ
  have h : Sector 0 (probe L H θ z ψ) := take_sector hn _
  exact hz (h.vacuum (congrFun hr z))

theorem read_vanishes (hp : Pin θ t b ψ) (hb : ∀ x, b x ≤ 2) :
    Vanishes (2*L) H t b (readLast θ ψ) := by
  intro x j k hk
  rw [read_jet _ _ _ _ (hk.trans_le (hb x)),hp.move hb hk,map_zero]

end FCI.Bose
