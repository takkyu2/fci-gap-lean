module

public import FCI.CurrentRate

/-!
# Simultaneous spatial, spectral and rate estimates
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

def coherentCost (D ν r M : ℝ) :=
  max (Switch.factor w (crossCost w D (196*D^2*ν) r M)) 2

theorem coherent_pos (D ν r M : ℝ) : 0 < coherentCost w D ν r M :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (le_max_right ..)

theorem Scope.coherent (h : Scope κ δ r M ℓ b ν D a ρ R₀ (min L H))
    (hk : (max L H:ℕ) ≤ κ*(min L H:ℕ))
    (hδ : 0 < δ) (hu : 0 ≤ M) (hD : 1 ≤ D)
    (hs : OccupiedTriple N E S)
    (p : Bulk N E S hr M δ (exp (-b*(min L H:ℕ))) (ℓ*(min L H:ℕ)))
    (hy : Localized D ν Y₁) (he : hamiltonian E = total seamUnit Y₁)
    (hd : let m := ((min L H:ℕ):ℝ)
          exp (-(a/2)*m) + 144*exp (-b*m)*(extensive w κ (196*D^2*ν)*m^2)^6 ≤
            2*exp (-(min (a/2) b / 2)*m))
    (t : Twist) (hi : η ∈ Set.Ioc (0:ℝ) 1) :
    ‖readout E S t η - (1/3:ℂ) • field S t‖ ≤ coherentCost w D ν r M *
      (η^2 + exp (-(min (a/2) b / 2)*(min L H:ℕ))/η^2) := by
  have hc : 2*D < (min L H:ℕ) := by linarith only [hD,h.radius,h.clear]
  have hl : D ≤ ℓ*(min L H:ℕ) := by linarith only [hD,h.radius,h.inside]
  have hy' : Localized (ρ*(min L H:ℕ)/16) ν Y₁ :=
    ⟨fun x => (hy.disk x).enlarge h.radius,hy.norm⟩
  obtain ⟨_,hz⟩ := h.time
  have ht := hz.deviation hk h.large hδ hu h.inside h.clear hs p hy' he h.decay t
  refine (p.rate w hu h.large hk hD hc hl hy he ht hi).trans ?_
  rw [mul_add,← mul_div_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _)) ?_
  exact div_le_div_of_nonneg_right
    (hd.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (exp_pos _).le)) (sq_nonneg _)

end Flux
end FCI.Box
