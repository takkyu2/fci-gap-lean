module

public import FCI.FluxWindow
public import FCI.FluxPointwise
public import FCI.FluxPhysical

/-!
# Box-independent exponents for the pointwise estimate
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
variable {Y₁ Y₂ : Terms L H}

open Berry Matrix
variable {S : Family L H} {Z : Operators L H}

open Radius
variable {N : ℕ} {hr : 0 < r} {ℓ C₀ : ℝ}

structure Control (δ r M ρ b a m : ℝ) (n : ℕ) : Prop where
  pos : 0 < ρ
  nn : 0 ≤ m
  precision : (1:ℝ)/4^n ≤ exp (-a*m)
  upper : exp (-a*m) ≤ 1
  width : exp (-b*m) ≤ exp (-a*m)
  time : n*duration δ ≤ (r/4)*(ρ*m)
  cost : propagation r M δ (ρ*m) n ≤ exp (-a*m)

variable {a : ℝ}

theorem controls (hr' : 0 < r) (hm : 0 ≤ M) (hd : 0 < δ) (hρ : 0 < ρ) (hb : 0 < b) :
    ∃ a > 0, ∀ᶠ m : ℝ in atTop, ∃ n : ℕ, Control δ r M ρ b a m n := by
  obtain ⟨a,ha,hw⟩ := window hr' hm hd hρ hb
  refine ⟨a,ha,?_⟩
  filter_upwards [hw,eventually_ge_atTop (0:ℝ)] with m h hs
  obtain ⟨n,h₁,h₂,h₃,h₄,h₅⟩ := h
  exact ⟨n,hρ,hs,h₁,h₂,h₃,h₄,h₅⟩

theorem Control.phase (h : Control δ r M ρ b a m n)
    (p : Bulk N Z S hr M δ (exp (-b*m)) ℓ) (hℓ : 3*(ρ*m) ≤ ℓ)
    (hm : 0 ≤ M) (hd : 0 < δ) :
    Phase (hamiltonian Z) (field S) δ (ρ*m) (exp (-a*m)) n := by
  have hR := mul_nonneg h.pos.le h.nn
  refine p.phase h.precision h.upper h.width hℓ ?_ ?_
  · exact fun t => reach_of_budget (p.budget t) hm (p.self t) hd hR (exp_pos _).le h.cost
  exact fun t => reach_of_budget (p.budget t) hm (p.self t) hd (by positivity) (exp_pos _).le
    ((propagation_anti hr (by linarith : ρ*m ≤ 64*(ρ*m))).trans h.cost)

theorem error_drop (ha : 0 < a) (C : ℝ) :
    ∀ᶠ m : ℝ in atTop, 16*(600*(C*m^4)^8*exp (-a*m)) ≤ exp (-(a/2)*m) := by
  filter_upwards [Mesh.poly_drop (16*600*C^8) 32 (half_lt_self ha)] with m hm
  exact le_trans (le_of_eq (by ring)) hm

end Flux
end FCI.Box
