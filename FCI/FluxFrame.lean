module

public import FCI.FluxCell

/-!
# Local gauges for a flat twist and finite-volume spectral data
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
namespace FCI.Box
open Cooling Fock Screen Flow Flow.Resolution
namespace Flux

variable {L H : ℕ} [NeZero L] [NeZero H] {r R ρ δ η m b M ε : ℝ}
    {A B C D K J U : EndC L H} {x y : Cell L H} {V : Submodule ℂ (Space L H)}
    {n : ℕ} {t : Twist}
variable {X Y P G : EndC L H} {d : Twist} {c s : ℝ}
variable {F Q : Field L H} {W : Cell L H → Field L H}

def phased (W : Cell L H → Field L H) (x : Cell L H) (A : EndC L H) : Field L H :=
  fun t => Flow.pull (W x t) A

/-- Two nested lengths suffice. Currents start inside R/16. The constant
background vanishes on the larger disk after conjugating with W. -/
structure Flat (F : Field L H) (W : Cell L H → Field L H) (R M : ℝ) : Prop where
  unit : ∀ x t, W x t ∈ _root_.unitary (EndC L H)
  zero : ∀ x, W x 0 = 1
  keep : ∀ x t {y r A}, Disk y r A → Disk y r (phased W x A t)
  agree : ∀ {x y}, sep x y ≤ 2*R → ∀ {A}, Disk y R A → ∀ t,
    phased W y A t = phased W x A t
  remote : ∀ x t, Distant x R (F t - phased W x (F 0) t) ∧ ‖F t - phased W x (F 0) t‖ ≤ M
  slope : ∀ x t d, Axis d → ∃ G : EndC L H, star G = -G ∧
    (∀ B, Along (phased W x B) d t (bracket G (phased W x B t))) ∧
    ∀ A, Along F d t A →
      Distant x (64*R) (A+adjointAction (F t) G) ∧ ‖A+adjointAction (F t) G‖ ≤ M

structure Phase (F Q : Field L H) (δ R ε : ℝ) (n : ℕ) : Prop where
  err : (1:ℝ)/4^n ≤ ε
  small : ε ≤ 1
  reach : ∀ t, Reach (F t) δ R ε n
  back : ∀ t, Reach (F t) δ (64*R) ε n
  band : ∀ t, ∃ (V : Submodule ℂ (Space L H)) (c η : ℝ), Q t = V.starProjection ∧
    finrank ℂ V = 3 ∧ Gap V (F t) c η δ
  slope : ∀ t d, Axis d → ∃ A X, Along F d t A ∧ Along Q d t X ∧ Variation (F t) (Q t) A X
  blind : ∀ t x A, Disk x (3*R) A →
    ‖Q t*A*Q t - tr3 (Q t*A) • Q t‖ ≤ ε*‖A‖

structure Budget (L H n : ℕ) (δ M : ℝ) : Prop where
  one : 1 ≤ M
  time : n*duration δ ≤ M
  scale : 4/δ ≤ M
  count : (Fintype.card (Cell L H):ℝ) ≤ M

theorem Flat.norm (h : Flat F W R M) (x : Cell L H) (A : EndC L H) (t : Twist) :
    ‖phased W x A t‖ ≤ ‖A‖ := pull_norm (h.unit x t) _

theorem Phase.positive (h : Phase F Q δ R ε n) : 0 < ε := lt_of_lt_of_le (by positivity) h.err

theorem Phase.radius (h : Phase F Q δ R ε n) : 0 ≤ R := (h.reach 0).radius

theorem Phase.gap (h : Phase F Q δ R ε n) : 0 < δ := (h.reach 0).gap

end Flux
end FCI.Box
