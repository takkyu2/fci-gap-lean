module

public import FCI.Sample

/-!
# Joint continuity of the symbols, including the periodised derivatives
-/

@[expose] public section
noncomputable section
open Real Metric
open scoped ComplexConjugate
namespace FCI.Frame
variable {T : Type*} [TopologicalSpace T] {x y : T → ℝ} {w : T → ℂ}

theorem F_cont (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun t => F (x t) (y t)) := by
  refine continuous_tsum (f := fun z t => term (x t) (y t) z) ?_ abs_sum ?_
  · intro z
    unfold term
    fun_prop
  · intro z t
    rw [Real.norm_eq_abs]
    exact term_le _ _ _

theorem F_inv_cont (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun t => (F (x t) (y t):ℂ)⁻¹) :=
  (Complex.continuous_ofReal.comp (F_cont hx hy)).inv₀ fun t =>
    Complex.ofReal_ne_zero.mpr (positive (x t) (y t)).ne'

theorem lattice_series {f : Site → T → ℂ} (hw : Continuous w)
    (hc : ∀ z, Continuous (f z))
    (hb : ∀ z t, ‖f z t‖ ≤ (1+‖w t‖)*(rho z * envelope ‖w t‖)) :
    Continuous (fun t => ∑' z, f z t) := by
  rw [continuous_iff_continuousAt]
  intro t
  let R := ‖w t‖+1
  let S := w ⁻¹' ball (0:ℂ) R
  have ho : S ∈ nhds t := (isOpen_ball.preimage hw).mem_nhds (by simp [R])
  apply ContinuousOn.continuousAt _ ho
  refine continuousOn_tsum (fun z => (hc z).continuousOn)
    ((rho_sum.mul_right (envelope R)).mul_left (1+R)) ?_
  intro z u hu
  have h := (mem_ball_zero_iff.mp (show w u ∈ ball (0:ℂ) R from hu)).le
  apply (hb z u).trans
  have he : envelope ‖w u‖ ≤ envelope R := by unfold envelope; gcongr
  have hr : 0 ≤ rho z := (exp_pos _).le
  have hh : 0 ≤ envelope ‖w u‖ := by unfold envelope; positivity
  gcongr

theorem theta_cont (hx : Continuous x) (hy : Continuous y) (hw : Continuous w) (j : Fin 2) :
    Continuous (fun t => theta j (x t) (y t) (w t)) := by
  apply lattice_series (f := fun z t => part j (x t) (y t) z (w t)) hw
  · intro z
    unfold part wave phase expo orb
    split <;> fun_prop
  · intro z t
    exact (part_bound j (x t) (y t) z (w t)).trans
      (le_mul_of_one_le_left (by unfold rho envelope; positivity) (by simp))

theorem gradient_cont (hx : Continuous x) (hy : Continuous y) (hw : Continuous w) (j : Fin 2) :
    Continuous (fun t => ∑' z, gradient j (x t) (y t) z (w t)) := by
  refine lattice_series hw ?_ (fun z t => gradient_bound _ _ _ _ _)
  intro z
  unfold gradient wave phase expo orb
  split <;> fun_prop

theorem G_cont (hx : Continuous x) (hy : Continuous y) (i j : Fin 2) :
    Continuous (fun t => G (x t) (y t) i j) := by
  simp only [G,Matrix.of_apply]
  split
  · exact theta_cont hx hy continuous_const j
  · exact gradient_cont hx hy continuous_const j

theorem P_cont (hx : Continuous x) (hy : Continuous y) (i j : Fin 2) :
    Continuous (fun t => P (x t) (y t) i j) := by
  simp only [P,Matrix.smul_apply,smul_eq_mul,scaled,Matrix.of_apply]
  exact (F_inv_cont hx hy).mul ((continuous_const.mul (G_cont hx hy i j)).mul continuous_const)

theorem h_cont (hx : Continuous x) (hy : Continuous y) (i j : Fin 2) :
    Continuous (fun t => h (x t) (y t) i j) := by
  simp only [h,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply]
  apply Continuous.mul _ (continuous_const.sub (P_cont hx hy i j))
  unfold dispersion
  fun_prop

end FCI.Frame
