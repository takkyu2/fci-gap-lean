module

public import FCI.Bose.Pour.Gain
public import FCI.Bose.Canonical.Localization
public import FCI.LocalRow

/-!
# Entire pair detector anchored at a physical cell
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Pour
open Fock Box MeasureTheory
open _root_.FCI.Frame
variable {L H n m : ℕ} {θ : Twist} {z w c : ℂ} {r R : ℝ} {ψ : Space L H}
variable {x y : Cell L H} {p : Orb (Cell L H)}

def beam (t : Twist) (x : Cell L H) (p : Orb (Cell L H)) (z : ℂ) :=
  Box.entry t (Bose.profile p.2 z) x p.1

def wave (t : Twist) (x : Cell L H) (z : ℂ) := Bose.row (fun p => beam t x p z)
def speed (t : Twist) (x : Cell L H) (z : ℂ) := Bose.row (fun p => deriv (beam t x p) z)

def click (t : Twist) (x : Cell L H) (z : ℂ) :=
  (wave t x z).comp (wave t x z)

def field (t : Twist) (v : Space L H) (x : Cell L H) (z : ℂ) := click t x z v

theorem beam_diff (t : Twist) (x : Cell L H) (p : Orb (Cell L H)) :
    Differentiable ℂ (beam t x p) := by
  unfold beam Box.entry Bose.profile
  apply Differentiable.const_mul
  apply Differentiable.fun_sum
  intro k _
  exact ((periodize_diff _ _ _).const_mul _).const_mul _

theorem wave_deriv (t : Twist) (x : Cell L H) (z : ℂ) :
    HasDerivAt (fun w => LinearMap.toContinuousLinearMap (wave t x w))
      (LinearMap.toContinuousLinearMap (speed t x z)) z := by
  simp only [wave,speed,Bose.row,map_sum,map_smul]
  refine HasDerivAt.fun_sum fun i _ => ?_
  exact ((beam_diff t x i) z).hasDerivAt.smul_const
    (LinearMap.toContinuousLinearMap (Bose.lower i))

theorem field_deriv (t : Twist) (v : Space L H) (x : Cell L H) (z : ℂ) :
    HasDerivAt (field t v x) ((2:ℂ) • speed t x z (wave t x z v)) z := by
  have h : HasDerivAt (fun w => wave t x w v) (speed t x z v) z := by
    simpa using! (wave_deriv t x z).clm_apply (hasDerivAt_const (𝕜 := ℂ) z v)
  rw [two_smul,show speed t x z (wave t x z v) = wave t x z (speed t x z v) from row_comm ..]
  have he := (wave_deriv t x z).clm_apply h
  change HasDerivAt (field t v x)
    (speed t x z (wave t x z v)+wave t x z (speed t x z v)) z at he
  rwa [show speed t x z (wave t x z v) = wave t x z (speed t x z v) from row_comm ..] at he

theorem field_diff (t : Twist) (v : Space L H) (x : Cell L H) :
    Differentiable ℂ (field t v x) := fun z => (field_deriv t v x z).differentiableAt

theorem beam_root (h : DecayRate r) (R : ℝ) :
    ∃ C ≥ (0:ℝ), ∀ {L H : ℕ} [NeZero L] [NeZero H] (t : Twist)
      (x : Cell L H) (z : ℂ), ‖z‖ ≤ R → Rooted (r/2) C x (fun p => beam t x p z) := by
  obtain ⟨C,hC,hf⟩ := h.profile R
  refine ⟨C,hC,fun {L H} _ _ t x z hz p => ?_⟩
  exact (entry_decay h.pos.le (hf _ _ hz) t x p.1).trans_eq (mul_comm ..)

theorem speed_root (h : DecayRate r) (z : ℂ) :
    ∃ C ≥ (0:ℝ), ∀ {L H : ℕ} [NeZero L] [NeZero H] (t : Twist)
      (x : Cell L H), Rooted (r/2) C x (fun p => deriv (beam t x p) z) := by
  obtain ⟨C,hC,hf⟩ := beam_root h (1+‖z‖)
  refine ⟨C,hC,fun {L H} _ _ t x p => ?_⟩
  have hb (w) (hw : w ∈ Metric.sphere z 1) :
      ‖beam t x p w‖ ≤ C * decay (r/2) x p.1 := by
    have he := Metric.mem_sphere.mp hw
    rw [dist_eq_norm] at he
    exact hf t x w (by linarith [norm_le_norm_sub_add w z]) p
  simpa using Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 1
    (by norm_num : (0:ℝ) < 1) (beam_diff t x p).diffContOnCl hb

end FCI.Bose.Pour
