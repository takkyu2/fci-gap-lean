module

public import FCI.Bose.Spin.Ready

/-!
# The hard-core relative estimate from local hole counts
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Screen Cooling Bridge
variable {L H N n : ℕ} [NeZero L] [NeZero H] {t : Twist} {x : Cell L H}
    {l m ν M b : ℝ} {d : ℤ} {A : EndC L H} {X : Relax.Action L H}
    {V : Submodule ℂ (Space L H)} {q : ℕ}
open Canonical (spinCost spinCost_zero)
variable {ψ : Space L H}
open Cap (design)
open Relax (flow Filt Chamber rates)
variable {Y : Cell L H → EndC L H} {F : Cell L H → Relax.Action L H}

variable {C Z μ : ℝ}

def expense (q : ℕ) (Z C : ℝ) :=
  2 * (holeFactor rates.ν (q+8)*Z*lossCost C) + rates.overhead q * C

theorem expense_nn (q : ℕ) (hz : 0 ≤ Z) (hc : 1 ≤ C) : 0 ≤ expense q Z C := by
  have := rates.overhead_nn q
  have := holeFactor_nn rates.decay (q+8)
  have := lossCost_pos hc
  have := zero_le_one.trans hc
  unfold expense
  positivity

theorem Ready.relative (h : Ready L H N t C) (hq : 10 ≤ q)
    (hz : 0 ≤ Z) (ht : HoleTest L H N t (q+8) Z) (ψ : Space L H) :
    FormBound (Bose.ground L H t N) rates.ν q ψ
      (expense q Z C * Bose.penalty L H N t ψ) := by
  have hf := holeFactor_nn rates.decay (q+8)
  have hc := lossCost_pos h.pos
  have he := Bose.penalty_nonneg N t ψ
  have hb := h.terminal hz ht rates.decay ψ
  apply read_form
  refine ((Relax.cooling h.hl h.hh t).absorb (quiet t N) hq (by positivity) hb).mono ?_
  rw [rate_spin,expense,add_mul,mul_assoc 2,mul_assoc (rates.overhead q),mul_assoc _ (lossCost C)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.spin ψ) (rates.overhead_nn q))

theorem Ready.relative_hard (h : Ready L H N t C) (hq : 10 ≤ q)
    (hz : 0 ≤ Z) (ht : HoleTest L H N t (q+8) Z)
    (hμ : 0 < μ) (hc : ∀ v, μ*Bose.penalty L H N t v ≤ energy (hard L H t μ N) v)
    (ψ : Space L H) : FormBound (Bose.ground L H t N) rates.ν q ψ
      (expense q Z C / μ * energy (hard L H t μ N) ψ) := by
  apply (h.relative hq hz ht ψ).mono
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hc ψ) (div_nonneg (expense_nn q hz h.pos) hμ.le))
  rw [← mul_assoc,div_mul_cancel₀ _ hμ.ne']

end FCI.Bose.Spin
