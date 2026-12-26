module

public import FCI.Bose.Canonical.BinaryRange
public import FCI.Bose.Hop
public import FCI.Bose.Canonical.Pair

/-!
# Annihilators intertwine through the binary inclusion with no multiplicity factor
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K n : ℕ}
variable {v w : Ket ι K} {i j : ι} {s : Config ι K}
open Fock (State)
variable {b : Finset ι} {ψ φ : State ι}

theorem down_digits (K : ℕ) (ψ : State ι) (i : ι) (b : Finset ι) :
    down (K+2) i (includeSpin K ψ) (digits K b) = Bose.lower i ψ b := by
  rw [down_at,lower_at]
  have hh := step_legal (digits_binary K b) i
  by_cases hi : i ∈ b
  · have hn : ¬binary (digits K b + tick (K+2) i) := by
      intro h
      have hm := h i
      rw [hh] at hm
      simp [digits,hi] at hm
    rw [spin_zero ψ hn,mul_zero,ite_eq_left hi]
  · have he : digits K b + tick (K+2) i = digits K (insert i b) := by
      funext j
      by_cases hj : j = i
      · simp [hj,digits,tick,hi]
      · simp [digits,tick,hj]
    rw [he,spin_digits,ite_eq_right hi]
    simp [rootN,digits]

theorem down_spin (K : ℕ) (ψ : State ι) (i : ι) :
    down (K+2) i (includeSpin K ψ) = includeSpin K (Bose.lower i ψ) := by
  apply PiLp.ext
  intro s
  by_cases hs : binary s
  · obtain ⟨b,hb⟩ : ∃ b, digits K b = s := ⟨_,write_digits hs⟩
    rw [← hb,down_digits,spin_digits]
  · rw [down_at,spin_zero (Bose.lower i ψ) hs]
    by_cases hr : rootN (s+tick (K+2) i) i = 0
    · rw [hr,zero_mul]
    · rw [spin_zero ψ (step_illegal hs i hr),mul_zero]

theorem mode_spin (K : ℕ) (ψ : State ι) (f : ι → ℂ) :
    mode (K+2) f (includeSpin K ψ) = includeSpin K (Bose.row f ψ) := by
  simp only [mode_apply,Bose.row_apply,map_sum,map_smul,down_spin]

theorem pair_spin (K : ℕ) (ψ : State ι) (f : ι → ℂ) :
    pair (K+2) f (includeSpin K ψ) = includeSpin K ((coeff:ℂ) • Bose.row f (Bose.row f ψ)) := by
  rw [pair_apply,mode_spin,mode_spin,map_smul]

end FCI.Bose.Canonical
