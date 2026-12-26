module

public import FCI.MotionSchedule

/-!
# Duhamel comparison against a constant generator on the unit interval
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter Topology Metric Real
namespace FCI.Radius
open Cooling Box Screen Fock Flow

variable {L H : ℕ} [NeZero L] [NeZero H] {r V M N R D : ℝ} {x y c : Cell L H}
  {A B K : EndC L H} {S T : Finset (Cell L H)}

omit [NeZero L] [NeZero H]

theorem action_distance (X Y A : EndC L H) :
    ‖adjointAction X A - adjointAction Y A‖ = ‖adjointAction A (X-Y)‖ := by
  rw [action,action,action,mul_sub,sub_mul,← norm_neg (A*X-A*Y-(X*A-Y*A))]
  congr 1
  abel

theorem push_comparison {G : ℝ → EndC L H} (h : Driven G M) (hk : star K = -K)
    (he : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖adjointAction (push G A s) (G s-K)‖ ≤ D) :
    ‖push G A 1 - Flow.pull (star (evolve K 1)) A‖ ≤ D := by
  let Y := adjointAction K
  have hd (s) := (push_deriv h A s).sub (evolve_time' Y A s)
  have hb (s : ℝ) : HasDerivAt (fun u => u*D) D s := by
    simpa using! (hasDerivAt_id' s).mul_const D
  have hi : ‖push G A 0 - evolve Y 0 A‖ ≤ (0:ℝ)*D := by
    rw [push,h.init,one_mul,star_one,mul_one,evolve_zero,one_apply_eq_self,
      sub_self,norm_zero,zero_mul]
  have ht := (action_contracts hk).bound zero_le_one hd hb hi (by
    intro s hs
    change ‖adjointAction (G s) _ - Y _ - Y (_ - _)‖ ≤ D
    rw [map_sub,sub_sub_sub_cancel_right]
    exact (action_distance ..).le.trans (he s ⟨hs.1,hs.2.le⟩))
  simpa only [Y,Pi.sub_apply,action_eq hk,one_mul,Flow.pull_apply,star_star] using! ht

theorem push_shift {G : ℝ → EndC L H} (h : Driven G M) (hk : star K = -K)
    (he : ∀ s, adjointAction (G s) (push G A s) = adjointAction K (push G A s)) :
    push G A 1 = Flow.pull (star (evolve K 1)) A := by
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply push_comparison h hk
  intro s _
  rw [← action_distance,he,sub_self,norm_zero]

end FCI.Radius
