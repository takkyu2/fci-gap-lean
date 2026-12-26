module

public import FCI.FluxDisk
public import FCI.DriverQuotient

/-!
# Two locality estimates with one aperture for the spectral response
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

open Radius

namespace Reach

variable (h : Reach K δ R ε n)
include h

theorem approximate (ha : Disk x (R/16) A) :
    ∃ B, Disk x R B ∧ ‖driver K δ A n - B‖ ≤ ε*‖A‖*(n*duration δ) := by
  let S := Supported.space (sites (inside x R)) 0
  obtain ⟨B,hb,he⟩ := nearest S (driver K δ A n)
  refine ⟨B,hb,?_⟩
  rw [← he]
  exact driver_error_subspace S h.gap n (mul_nonneg h.err (norm_nonneg A))
    (fun s hs => h.localize ha _ (by rw [abs_of_nonneg hs.1]; exact hs.2))

theorem change (ha : Disk x (R/16) A) (hj : star J = J) (hd : Distant x R (K-J)) :
    ‖driver K δ A n - driver J δ A n‖ ≤ 2*‖K-J‖*(ε*‖A‖)*(n*duration δ)^2 := by
  have he := h.err
  refine driver_duhamel hj h.gap n (by positivity) ?_
  intro s hs
  exact (hd.bracket_bound _).trans (mul_le_mul_of_nonneg_left
    (h.localize ha s (by rw [abs_of_nonneg hs.1]; exact hs.2)) (by positivity))

theorem far (ha : Disk x (R/16) A) (hd : Distant x R D) :
    ‖bracket A (driver K δ D n)‖ ≤ 2*‖D‖*(ε*‖A‖)*(n*duration δ) := by
  have he := h.err
  refine driver_reverse h.self h.gap n (by positivity) ?_
  intro s hs
  exact (hd.bracket_bound _).trans (mul_le_mul_of_nonneg_left
    (h.localize ha s hs) (by positivity))

end Reach

end Flux
end FCI.Box
