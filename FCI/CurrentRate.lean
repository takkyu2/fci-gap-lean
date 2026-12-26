module

public import FCI.CurrentBudget

/-!
# Coherent response for the physical derivatives at a fixed twist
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

open _root_.FCI.Frame
open scoped Fin.CommRing ComplexConjugate
variable {z : Cell L H} {u v : Site}

variable {D₀ : ℝ} {Y₁ Y₂ : Terms L H}


open Berry
variable {κ a ℓ ν : ℝ} {S : Family L H} {E : Operators L H} {N R₀ : ℕ} {hr : 0 < r}

open Radius
variable {D N₁ C : ℝ}

variable {ζ : ℝ} (w : Filtering.Window (δ/2))

def readout (E : Operators L H) (S : Family L H) (t : Twist) (η : ℝ) :=
  Switch.response (hamiltonian E t) (actual E dx t) (actual E dy t) (field S t) η

theorem Bulk.rate (p : Bulk N E S hr M δ ε ℓ) (hu : 0 ≤ M) (hm : 1 ≤ m)
    (hK : (max L H:ℕ) ≤ κ*m) (hD : 1 ≤ D) (hc : 2*D < (min L H:ℕ)) (hd : D ≤ ℓ)
    (hy : Localized D ν Y₁) (he : hamiltonian E = total seamUnit Y₁)
    (ht : Deviation S ζ t) (hi : η ∈ Set.Ioc (0:ℝ) 1) :
    ‖readout E S t η - (1/3:ℂ) • field S t‖ ≤
      Switch.factor w (crossCost w D (196*D^2*ν) r M)*η^2 +
        (ζ + 144*ε*(extensive w κ (196*D^2*ν) * m^2)^6)/η^2 := by
  obtain ⟨V,hv,hn⟩ := p.band t
  have h := p.currents w hu hm hK hD hc hd hy he hn
  have hx := p.variation dx t
  have hz := p.variation dy t
  have hp := ht.2
  rw [hv] at hx hz hp
  rw [readout,hv,actual_eq,actual_eq,Switch.change_sign (p.self t) hi.1]
  exact h.rate hn.gap hi.1 hi.2 hx hz hp

theorem size_drop (ha : 0 < a) (hb : 0 < b) (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, exp (-(a/2)*m) + 144*exp (-b*m)*(C*m^2)^6 ≤
        2*exp (-(min (a/2) b / 2)*m) := by
  let s := min (a/2) b / 2
  have h₁ : s < min (a/2) b := half_lt_self (lt_min (half_pos ha) hb)
  have h₂ := h₁.trans_le (min_le_right ..)
  have h₃ := h₁.trans_le (min_le_left ..)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (Mesh.poly_drop (144*C^6) 12 h₂)] with m hm
  rw [two_mul]
  refine add_le_add (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg h₃.le) (Nat.cast_nonneg _))) ?_
  exact le_trans (le_of_eq (by ring)) hm

end Flux
end FCI.Box
