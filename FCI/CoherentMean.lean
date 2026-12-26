module

public import FCI.CoherentScope
public import FCI.CurrentRapid

/-!
# Uniform error to the pointwise DC response for every positive rate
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

def simultaneous (D ν r M : ℝ) :=
  coherentCost w D ν r M + ((Switch.small w)^2)⁻¹

theorem simultaneous_le (D ν r M : ℝ) :
    coherentCost w D ν r M ≤ simultaneous w D ν r M :=
  le_add_of_nonneg_right (by positivity)

theorem Bulk.mean_rate (p : Bulk N E S hr M δ ε ℓ) (hu : 0 ≤ M) (hD : 1 ≤ D)
    (hc : 2*D < (min L H:ℕ)) (hy : Localized D ν Y₁)
    (he : hamiltonian E = total seamUnit Y₁) (hs : OccupiedTriple N E S)
    (ht : ‖equalHall S t-1/3‖ ≤ 1) (ha : (E t).IsSymmetric) (hi : 0 < η) :
    ‖rateHall E t ha η - equalHall S t‖ ≤ simultaneous w D ν r M * η^2 := by
  obtain ⟨V,hv,hn⟩ := p.band t
  have hx := p.variation dx t
  have hz := p.variation dy t
  rw [hv] at hx hz
  rw [rotation_eq,hv] at ht
  have h := current_growth w (p.budget t) hu (p.self t) hD hc hy t
  rw [← p.derivative_eq he,← p.derivative_eq he] at h
  have hr : rateHall E t ha η = tr3 (readout E S t η) := rate_trace hs t ha hi
  rw [hr,readout,actual_eq,actual_eq,Switch.change_sign (p.self t) hi,rotation_eq,hv]
  refine (trace_all w hn.gap hi hn.rank h hx hz ht).trans ?_
  exact mul_le_mul_of_nonneg_right (add_le_add (le_max_left ..) le_rfl) (sq_nonneg _)

end Flux
end FCI.Box
