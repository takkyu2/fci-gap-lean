module

public import FCI.Bose.Spin.Window
public import FCI.GridFit

/-!
# The rank-two mesh obstruction with the error of a local spin probe
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Cooling Screen
open Box.Mesh (Clear readout CrossTest)
variable {L H N n : ℕ} [NeZero L] [NeZero H] {t s : Twist} {x : Cell L H}
    {A B : EndC L H} {r C μ m R ε δ : ℝ}
    {i j : Orb (Cell L H)} {u v w : Space L H}

open Flow.Resolution
open Box.Mesh (stepSize firstCost)
variable {k : ℕ}

def entryCost (C : ℝ) (L H k : ℕ) := C*(8*((L:ℝ)+H)+6)*(4/k)

namespace Bounds
variable (p : Bounds)

def loss (L H N k : ℕ) (δ m C : ℝ) :=
  20000*k*(10*(p.drift L H δ m+p.noise m) + 24*(stepSize L H N (entryCost C L H k))^2)

theorem drift_nn (L H : ℕ) (hd : 0 < δ) (m : ℝ) : 0 ≤ p.drift L H δ m := by
  have := p.prefactor_nn L H
  have := p.noise_pos m
  have := duration_pos hd
  unfold drift
  positivity

theorem patch [NeZero k] (hm : L*H = 2*N) (hg : Isolated L H N μ δ) (h : Test x m A)
    (hl : 30*(p.reach μ δ*m) ≤ L) (hh : 30*(p.reach μ δ*m) ≤ H)
    (hx : Clear x (p.reach μ δ*m+m+m)) (hc : 0 ≤ C) (he : Net.Control C) (hk : 4 ≤ k)
    (hb : stepSize L H N (entryCost C L H k) ≤ 1/4) (hv : v ∈ ground L H t N) :
    |Net.offsetMean (ground L H t N) v A| ≤ p.loss L H N k δ m C*‖v‖^2 := by
  have hp := p.noise_pos m
  have hd := p.drift_nn L H (hg t).positive m
  let q := stepSize L H N (entryCost C L H k)
  let E := 2*p.drift L H δ m + 24*q^2 + 2*(2*(p.noise m+p.noise m))
  have hq : 0 ≤ 24*q^2 := by positivity
  have hi {s w : Twist} {z : ℂ} (hs : Sends L H s w z) (hz : ‖z‖ ≤ 4/k) :
      Net.Carries hs N A E := by
    exact Net.link hm hs (he.short hc hk hz) h.norm h.self (p.compare hm hg h hx s w)
      (p.compare hm hg h hx w s) (p.central hm hg h hl hh s) (by positivity) hb
  have ht := Net.indistinguishable (k := k) hm h.self (show 0 < E by unfold E; positivity)
    (fun a => hi (Net.east _ a) (Net.dx_size ..))
    (fun a => hi (Net.north _ a) (Net.dy_size ..)) hv
  refine ht.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  change 10000*k*E ≤ 20000*k*(10*(p.drift L H δ m + p.noise m)+24*q^2)
  rw [mul_right_comm,mul_right_comm 20000]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  unfold E
  linarith only [hp,hd,hq]

end Bounds

end FCI.Bose.Spin
