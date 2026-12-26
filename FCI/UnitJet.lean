module

public import FCI.ShortPhase

/-!
# A common Lipschitz bound for the local value and slope
-/

@[expose] public section
noncomputable section
open Real Metric
namespace FCI.Box
open Fock _root_.FCI.Frame

variable {C : ℝ} {f : ℂ → ℂ} {u : ℂ}

theorem unit_derivative (hf : Differentiable ℂ f) {r : ℝ}
    (hc : ∀ z : ℂ, ‖z‖ ≤ r+1 → ‖f z‖ ≤ C) (hu : ‖u‖ ≤ r) : ‖deriv f u‖ ≤ C := by
  have he (z) (hz : z ∈ sphere u 1) : ‖f z‖ ≤ C := by
    rw [mem_sphere,dist_eq_norm] at hz
    exact hc z (by linarith only [hz,hu,norm_le_norm_sub_add z u])
  simpa using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one hf.diffContOnCl he

theorem unit_drift (hf : Differentiable ℂ f) (hc : ∀ z : ℂ, ‖z‖ ≤ 2 → ‖f z‖ ≤ C)
    (hu : ‖u‖ ≤ 1) : ‖f u - f 0‖ ≤ C*‖u‖ := by
  have hd (z) (hz : z ∈ closedBall (0:ℂ) 1) : ‖deriv f z‖ ≤ C :=
    unit_derivative hf (r := 1) (by norm_num; exact hc) (by simpa using hz)
  simpa only [sub_zero] using (convex_closedBall (0:ℂ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => hf z) hd (mem_closedBall_self zero_le_one) (show u ∈ closedBall (0:ℂ) 1 by simpa using hu)

def JetControl (C : ℝ) :=
  ∀ {L H : ℕ} [NeZero L] [NeZero H] (t : Twist) (x : Cell L H) (i : Fin 2)
    (p : Orb (Cell L H)) (u : ℂ), ‖u‖ ≤ 1 →
    ‖jetRow t x u i.val p‖ ≤ C ∧
    ‖jetRow t x u i.val p - jetRow t x 0 i.val p‖ ≤ C*‖u‖

theorem unit_jets : ∃ C ≥ (0:ℝ), JetControl C := by
  obtain ⟨r,h⟩ := some_rate
  obtain ⟨C,hC,hc⟩ := h.shape_bound 3
  refine ⟨C,hC,?_⟩
  intro L H hL hH t x i p u hu
  have he (z) (hz : ‖z‖ ≤ 3) : ‖localRow t x p z‖ ≤ C := by
    rw [local_entry]
    exact (entry_decay h.pos.le (hc _ _ hz) t x p.1).trans (mul_le_of_le_one_left hC
      (decay_le (half_pos h.pos).le _ _))
  have hf := local_diff t x p
  have hh (z) (hz : ‖z‖ ≤ 2) : ‖deriv (localRow t x p) z‖ ≤ C :=
    unit_derivative hf (by norm_num; exact he) hz
  fin_cases i <;> dsimp only [jetRow]
  · rw [iteratedDeriv_zero]
    exact ⟨he u (by linarith),unit_drift hf (fun z hz => he _ (by linarith)) hu⟩
  · rw [iteratedDeriv_one]
    exact ⟨hh u (by linarith),unit_drift hf.deriv hh hu⟩

end FCI.Box
