module

public import FCI.MetricPath
public import FCI.ModeTerms

/-!
# Uniform exponential tails of both endpoints
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

namespace MetricPath

structure Control where
  r : ℝ
  pos : 0 < r
  cap : r ≤ 1/160
  mass : Budget r 3 (fun t => (damping t:ℂ))

theorem control_exists : Nonempty Control := by
  obtain ⟨r,hr,_,a,ha,hc⟩ := damping_budget
  let s := min r (1/160)
  have h := ha.lower (show s ≤ r from min_le_left ..)
  have hh : Budget s 2 (fun t => 1-(damping t:ℂ)) :=
    ⟨a,h,(h.finite.tsum_le_tsum (cost_mono (min_le_left ..) _) ha.finite).trans hc⟩
  refine ⟨s,lt_min hr (by norm_num),min_le_right ..,?_⟩
  simpa [sub_eq_add_neg,show (1:ℝ)+2 = 3 by norm_num] using! (Harmonic.const s 1).add hh.neg

namespace Control
variable (P : Control)

theorem edge_value (θ : Twist) (i : Bool) :
    Budget P.r 3 (fun k => (multiplierValue (edge θ i) k:ℂ)) := by
  cases i
  · exact P.mass
  · simpa [edge,multiplierValue,isometryData] using!
      (Harmonic.const P.r 1).mono (by norm_num : ‖(1:ℂ)‖ ≤ 3)

def rootMass := 3*‖((√frameFloor:ℂ)⁻¹)‖

theorem invRoot : Budget P.r rootMass (fun k => (frameRad k:ℂ)⁻¹) := by
  have he (k) : (damping k:ℂ) * (√frameFloor:ℂ)⁻¹ = (frameRad k:ℂ)⁻¹ := by
    have ht : (√frameFloor:ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by unfold frameFloor; positivity)
    rw [damping,Complex.ofReal_div,div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ ht,one_mul]
  simp_rw [← he]
  exact P.mass.mul P.pos.le (Harmonic.const ..)

def rowMass (R : ℝ) :=
  ∑ j : Fin 2, |3*rootMass*‖(c j:ℂ)‖*amplitude R|

theorem bound (R : ℝ) (θ : Twist) (i : Bool) (j : Fin 2) (w : ℂ) (hw : ‖w‖ ≤ R) :
    Budget P.r (rowMass R) (mShape (edge θ i) j w) := by
  have he := (((P.edge_value θ i).mul P.pos.le P.invRoot).mul P.pos.le
      (Harmonic.const P.r (c j:ℂ))).mul P.pos.le (theta_budget P.cap hw j)
  exact he.mono ((le_abs_self _).trans (single_le_sum (f := fun j =>
    |3*rootMass*‖(c j:ℂ)‖*amplitude R|) (fun _ _ => abs_nonneg _) (mem_univ j)))

end Control
end MetricPath
end FCI.Box
