module

public import FCI.SeamCAR
public import FCI.SeamSlope

/-!
# Disk support of the differentiated physical coupling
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

open Berry
variable {f g : Config L H → ℂ}

theorem seam_keep (x : Cell L H) (t : Twist) (ha : Disk y r A) :
    Disk y r (phased seamUnit x A t) :=
  seam_body x t (show Body (sites (inside y r)) 0 A.toLinearMap from ha)

theorem Along.disk (h : Along F d t A) (hF : ∀ u, Disk x r (F u)) : Disk x r A := by
  apply (Supported.closed (sites (inside x r)) 0).mem_of_tendsto
    (hasDerivAt_iff_tendsto_slope_zero.mp h)
  refine Eventually.of_forall fun u => ?_
  change _ ∈ (Supported.space (sites (inside x r)) 0).restrictScalars ℝ
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hF _) (hF _))

theorem gate_disk (x : Cell L H) (d : Twist) (ha : Disk y r A) :
    Disk y r (bracket (gate x d) A) := by
  have he := (phased_local x d 0 A).disk (fun t => seam_keep x t ha)
  rwa [phased,seam_zero,Flow.pull_one] at he

theorem gate_bound (x : Cell L H) (hd : Axis d) (ha : ‖A‖ ≤ M) :
    ‖bracket (gate x d) A‖ ≤ 4*Fintype.card (Cell L H)*M := by
  have h := gate_norm hd x
  refine (bracket_norm ..).trans (mul_le_mul ?_ ha (norm_nonneg _) (by positivity))
  linarith

end Flux
end FCI.Box
