module

public import FCI.FluxControl

/-!
# Signed crossings of one coordinate of the torus
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
namespace FCI.Box
open Cooling Fock Screen Flow Flow.Resolution


open _root_.FCI.Frame
open scoped Fin.CommRing

namespace Flux

theorem jump_self {n} (i : Fin n) : axisJump i i = 0 := by unfold axisJump; split_ifs <;> omega

theorem jump_swap {n} (i j : Fin n) : axisJump i j = -axisJump j i := by
  unfold axisJump; split_ifs <;> omega

theorem jump_unit {n : ℕ} (x y : Fin n) : |(axisJump x y : ℝ)| ≤ 1 := by
  unfold axisJump
  split_ifs <;> norm_num

end Flux

end FCI.Box
