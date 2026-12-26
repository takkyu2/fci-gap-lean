module

public import FCI.Bose.Coincidence
public import FCI.Fibres

/-!
# Zero modes and removal of one particle without losing a pinned double zero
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

structure Dark (θ : Twist) (n : ℕ) (ψ : Space L H) : Prop where
  low : Low (plane L H θ) ψ
  sector : Sector n ψ
  pair : ∀ z, diagonalPair θ ψ z = 0

theorem hard_iff [NeZero L] [NeZero H] (hn : Sector N ψ) (hN : 3 ≤ N) (μ : ℝ) :
    hard L H θ μ N ψ = 0 ↔ Dark θ N ψ := by
  exact ⟨fun h => ⟨(kernel_fixed hn μ).mp h,hn,hard_pair hn hN μ h⟩,
    fun h => (kernel_fixed hn μ).mpr h.low⟩

theorem Dark.remove (h : Dark θ (n+1) ψ) (z : ℂ) : Dark θ n (probe L H θ z ψ) := by
  refine ⟨h.low.row _,take_sector h.sector _,fun w => ?_⟩
  rw [diagonalPair,show probe L H θ w (probe L H θ z ψ) =
    probe L H θ z (probe L H θ w ψ) from row_comm ..,
    show probe L H θ w (probe L H θ z _) = probe L H θ z (diagonalPair θ ψ w) from
      row_comm ..,h.pair,map_zero]

theorem Dark.first (h : Dark θ n ψ) (z : ℂ) :
    probeFirst L H θ z (probe L H θ z ψ) = 0 := by
  have hi := (diagonal_deriv θ ψ z).deriv
  rw [show diagonalPair θ ψ = (fun _ => 0) from funext h.pair,(hasDerivAt_const (𝕜 := ℂ) z (0:Space L H)).deriv] at hi
  exact (smul_eq_zero.mp hi.symm).resolve_left two_ne_zero

theorem probe_cont (θ : Twist) (ψ : Space L H) : Continuous (fun z => probe L H θ z ψ) :=
  (show Differentiable ℂ (fun z => probe L H θ z ψ) from
    fun z => (probe_velocity θ ψ z).differentiableAt).continuous

theorem exists_probe (h : Low (plane L H θ) ψ) (hn : Sector (n+1) ψ) (hne : ψ ≠ 0)
    {U : Set ℂ} (hu : Dense U) : ∃ z ∈ U, probe L H θ z ψ ≠ 0 := by
  obtain ⟨s,hs⟩ := some_component hne
  obtain ⟨p,hp⟩ := card_pos.mp (by rw [hn s hs]; omega)
  have he : probe L H θ (tile p) ψ ≠ 0 := by
    rw [probe_sample h]
    exact smul_ne_zero (scalar_ne _ _) (lower_ne hp hs)
  exact hu.exists_mem_open (isOpen_ne_fun (probe_cont θ ψ) continuous_const) ⟨_,he⟩

end FCI.Bose
