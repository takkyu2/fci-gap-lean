module

public import FCI.Bose.Loss.Charge
public import FCI.BathCost

/-!
# Uniform spin charge comparison after cooling on the capped space
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Loss
open Box Canonical Cap Hol
variable {L H K k n : ℕ} [NeZero L] [NeZero H] {P : Envelope} {t : Twist}
    {f : Cell L H → ℝ} {x y : Cell L H} {S : Finset (SiteId L H)}
    {r R ε : ℝ} {i j : SiteId L H} {v : Full L H K}
open Screen
variable {a : ℝ} {G : Grid L H k t}
variable {p : Design}

open Cooling

def screen (p : Design) : Buffer p (1/200) :=
  Classical.choice (buffer_exists p (by norm_num))

omit [NeZero L] [NeZero H] in
theorem spin_deficits (K N : ℕ) (ψ : Space L H) :
    val (deficits _ _ N) (includeSpin K ψ) = signed N ψ := by
  rw [Cooling.val,deficit_apply,charge_spin,← map_smul,← map_sub,spin_inner]
  exact debt_energy N ψ

theorem cooling_gap (hl : p.minimum ≤ L) (hh : p.minimum ≤ H) (t : Twist) :
    Pulse.Gapped ((screen p).bath L H t) (1/100) (1/200) := by
  convert (screen p).gapped hl hh (by norm_num : (1:ℝ)/200<1/100) t using 1
  norm_num

theorem charge_evolution (hl : p.minimum ≤ L) (hh : p.minimum ≤ H) (t : Twist)
    (N : ℕ) (ψ : Space L H) {s : ℝ} (hs : 0 ≤ s) :
    val (((screen p).bath L H t).run s (deficits _ _ N)) (includeSpin p.buffer ψ) - signed N ψ ∈
      Set.Icc 0 ((screen p).costBound * spinCost t ψ) := by
  have he := (screen p).charge hl hh (by norm_num) N t hs (includeSpin p.buffer ψ)
  rw [spin_deficits,fee_spin] at he
  exact he

theorem charge_limit (hl : p.minimum ≤ L) (hh : p.minimum ≤ H) (t : Twist)
    (N : ℕ) (ψ : Space L H) :
    ((screen p).bath L H t).limit (deficits _ _ N) (includeSpin p.buffer ψ) - signed N ψ ∈
      Set.Icc 0 ((screen p).costBound * spinCost t ψ) := by
  apply isClosed_Icc.mem_of_tendsto (((cooling_gap hl hh t).tends _ _).sub_const _)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
  exact charge_evolution hl hh t N ψ hs

end FCI.Bose.Loss
