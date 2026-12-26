module

public import FCI.Bose.Spin.Embedded

/-!
# Transferring the terminal estimate to the physical penalty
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

variable {C Z : ℝ}

structure Ready (L H N : ℕ) [NeZero L] [NeZero H] (t : Twist) (C : ℝ) : Prop where
  hl : design.minimum ≤ L
  hh : design.minimum ≤ H
  filling : L*H = 2*N
  size : 3 ≤ N
  pos : 1 ≤ C
  spin : ∀ ψ, spinCost t ψ ≤ C * Bose.penalty L H N t ψ

theorem uniform_ready :
    ∃ C ≥ (1:ℝ), ∃ m : ℕ, ∀ (L H : ℕ) [NeZero L] [NeZero H],
      m ≤ L → m ≤ H → ∀ N : ℕ, L*H = 2*N → 3 ≤ N → ∀ t, Ready L H N t C := by
  obtain ⟨C,hC,m,h⟩ := Pour.uniform_penalty
  refine ⟨C,hC,m+design.minimum,fun L H _ _ hl hh N he hn t =>
    ⟨by omega,by omega,he,hn,hC,fun v => ?_⟩⟩
  exact (le_add_of_nonneg_right (Pour.excess_nn N v)).trans
    (h L H (by omega) (by omega) N he hn t v).1

theorem cost_pos : 0 < Filt.costBound :=
  div_pos Filt.bound_pos (by norm_num)

def lossCost (C : ℝ) := 1 + Filt.costBound*C

theorem lossCost_pos (hc : 1 ≤ C) : 0 < lossCost C :=
  add_pos zero_lt_one (mul_pos cost_pos (zero_lt_one.trans_le hc))

theorem Ready.loss (h : Ready L H N t C) (ψ : Space L H) :
    Box.signed N ψ + Filt.costBound * spinCost t ψ ≤ lossCost C * Bose.penalty L H N t ψ := by
  rw [lossCost,add_mul,one_mul,mul_assoc]
  exact add_le_add ((signed_le N ψ).trans (le_add_of_nonneg_left (kinetic_nn ..)))
    (mul_le_mul_of_nonneg_left (h.spin _) cost_pos.le)

theorem Ready.terminal (h : Ready L H N t C) (hz : 0 ≤ Z)
    (ht : HoleTest L H N t (q+8) Z) (hp : 0 < ν) (ψ : Space L H) :
    Relax.TerminalBound (flow L H t) (liftSpace (Bose.ground L H t N)) ν q (Bridge.put _ ψ)
      (holeFactor ν (q+8)*Z*(lossCost C*Bose.penalty L H N t ψ)) := by
  intro l M F hy
  have hf := holeFactor_nn hp (q+8)
  have hl := zero_le_one.trans (hy 0).1.one
  have hm := (hy 0).1.nn
  have hc : 0 ≤ holeFactor ν (q+8)*Z*l^(q+8)*M := by positivity
  have hd := ht.defect (by omega) hz (read_tests hy)
  have ha := (read_tests hy).conserves
  rw [← map_sum] at hd ha
  have he := defect_limit h.hl h.hh h.filling (by have := h.size; omega) ha hd hc ψ
  have hu : (flow L H t).limit (∑ x, F x) (Bridge.put _ ψ) =
      ∑ x, (flow L H t).limit (F x) (Bridge.put _ ψ) :=
    map_sum ((Relax.gapped h.hl h.hh t).functional (Bridge.put _ ψ)) F univ
  rw [← hu]
  exact (he.trans (mul_le_mul_of_nonneg_left (h.loss ψ) hc)).trans_eq (by ring)

end FCI.Bose.Spin
