module

public import FCI.Bose.Number

/-!
# Occupation after a spin is removed
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {ψ : State ι} {s : Finset ι} {i : ι} {n : ℕ}

theorem killed (h : lower i ψ = 0) (hi : i ∈ s) : ψ s = 0 := by
  have he := congrArg (fun x : State ι => x (s.erase i)) h
  simp [lower_at,insert_erase hi] at he
  exact he

theorem lower_ne (hi : i ∈ s) (hs : ψ s ≠ 0) : lower i ψ ≠ 0 :=
  fun h => hs (killed h hi)

theorem take_one (h : AtLeast (n+1) ψ) (v : ι → ℂ) : AtLeast n (row v ψ) := by
  intro s hs
  by_contra! hl
  apply hs
  have ha (i : ι) : lower i ψ s = 0 := by
    rw [lower_at]
    split
    · rfl
    next hi =>
      by_contra he
      have hh := h _ he
      rw [card_insert_of_notMem hi] at hh
      omega
  rw [row_apply]
  change observe s (∑ i, v i • lower i ψ) = 0
  simp only [map_sum,map_smul,observe_at,ha,smul_zero,sum_const_zero]

theorem take_sector (h : Sector (n+1) ψ) (v : ι → ℂ) : Sector n (row v ψ) := by
  intro s hs
  by_contra! hl
  apply hs
  have ha (i : ι) : lower i ψ s = 0 := by
    rw [lower_at]
    split
    · rfl
    next hi =>
      by_contra he
      have hh := h _ he
      rw [card_insert_of_notMem hi] at hh
      omega
  rw [row_apply]
  change observe s (∑ i, v i • lower i ψ) = 0
  simp only [map_sum,map_smul,observe_at,ha,smul_zero,sum_const_zero]

end FCI.Bose
