module

public import FCI.Bose.Spin.Relative
public import FCI.DarkAction
public import FCI.PulseStar

/-!
# Cooling on the physical space through the fixed capped bath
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

structure Station (L H : ℕ) where
  t : Twist
  hl : design.minimum ≤ L
  hh : design.minimum ≤ H

namespace Station
variable (p : Station L H)

def actual := flow L H p.t

def rate : EndC L H := Bridge.read p.actual.rate

def terminal (A : EndC L H) : EndC L H := Bridge.read (p.actual.terminal (encode A))

def limit (A : EndC L H) (v : Space L H) := p.actual.limit (encode A) (Bridge.put _ v)

theorem gap : Pulse.Gapped p.actual (1/200) (1/400) := Relax.slower p.hl p.hh p.t

theorem rate_val (v : Space L H) : Cooling.val p.rate v = spinCost p.t v := by
  rw [rate,val_read]
  exact rate_spin ..

theorem terminal_bound (A : EndC L H) : ‖p.terminal A‖ ≤ ‖A‖ :=
  (read_le _).trans ((p.gap.terminal_bound _).trans_eq (encode_norm _))

theorem terminal_val (A : EndC L H) (v : Space L H) : Cooling.val (p.terminal A) v = p.limit A v :=
  (val_read _ _).trans (p.gap.terminal_val _ _)

theorem terminal_star (A : EndC L H) : star (p.terminal A) = p.terminal (star A) := by
  rw [terminal,← read_star,p.gap.terminal_star,← encode_star]
  rfl

theorem add (A B : EndC L H) (v : Space L H) : p.limit (A+B) v = p.limit A v + p.limit B v := by
  simp only [limit,map_add,p.gap.add]

theorem neg (A : EndC L H) (v : Space L H) : p.limit (-A) v = -p.limit A v := by
  rw [limit,map_neg,p.gap.neg]
  rfl

theorem scale (r : ℝ) (A : EndC L H) (v : Space L H) :
    p.limit ((r:ℂ) • A) v = r*p.limit A v := by
  rw [limit,map_smul,p.gap.scale]
  rfl

theorem mass (v : Space L H) : p.limit 1 v = ‖v‖^2 := by
  rw [limit,encode_one,p.gap.mass,put_norm]

theorem abs_compare {A B : EndC L H}
    (h : ∀ v, spinCost p.t v = 0 → |Cooling.val A v| ≤ Cooling.val B v)
    (v : Space L H) : |p.limit A v| ≤ p.limit B v := by
  apply p.gap.abs_compare
  intro w hw
  rw [actual,Relax.rate_eq,Filt.stationary_iff] at hw
  obtain ⟨u,rfl,hu⟩ := hw
  rw [val_encode,val_encode]
  exact h u hu

theorem dark (h : spinCost p.t ψ = 0) : p.actual.rate (Bridge.put _ ψ) = 0 := by
  rw [actual,Relax.rate_eq,Filt.stationary_iff]
  exact ⟨_,rfl,h⟩

theorem terminal_kill (hv : spinCost p.t ψ = 0) (ha : A ψ = 0) : p.terminal A ψ = 0 := by
  rw [terminal,read_apply,p.gap.terminal_kill (p.dark hv)
    (show encode A (Bridge.put _ ψ) = 0 by rw [encode_put,ha,map_zero]),map_zero]

end Station

abbrev LocalCooling (P : LocalRates) (p : Station L H) :=
  Relax.LocalCooling P p.actual

end FCI.Bose.Spin
