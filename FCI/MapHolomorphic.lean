module

public import FCI.JetSeries
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-!
# Passing from pointwise holomorphy on a compact set to norm holomorphy

The Cauchy integral is taken in the Banach space of continuous maps.
Evaluation gives the scalar-parameter formula at every point.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Metric Topology
namespace FCI.Hol

variable {X E F : Type*} [TopologicalSpace X] [CompactSpace X]
variable [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem pass_circle (A : E →L[ℂ] F) {g : ℂ → E} {c : ℂ}
    (hc : ContinuousOn g (sphere c 1)) :
    A (∮ z in C(c,1), g z) = ∮ z in C(c,1), A (g z) := by
  have hh := hc.comp_continuous (continuous_circleMap c 1) (circleMap_mem_sphere c zero_le_one)
  have hd : Continuous (deriv (circleMap c 1)) := by
    simp only [funext (deriv_circleMap c 1)]
    fun_prop
  unfold circleIntegral
  rw [← A.intervalIntegral_comp_comm (f := fun θ => deriv (circleMap c 1) θ • g (circleMap c 1 θ))
    ((hd.smul hh).intervalIntegrable _ _)]
  simp only [map_smul]

theorem uniform {f : ℂ → C(X,E)}
    (hc : Continuous f) (hd : ∀ a, Differentiable ℂ (fun z => f z a)) :
    Differentiable ℂ f := by
  intro x
  have h := Complex.hasDerivAt_circleIntegral_sub_inv_smul
    (hc.continuousOn.circleIntegrable (c := x) zero_le_one)
    (w := x) (by simp)
  refine (h.const_smul (2*(π:ℂ)*Complex.I)⁻¹).differentiableAt.congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds x zero_lt_one] with w hw
  have hn (z : ℂ) (hz : z ∈ sphere x 1) : z-w ≠ 0 := by
    rintro he
    rw [sub_eq_zero.mp he] at hz
    exact (mem_ball.mp hw).ne (mem_sphere.mp hz)
  have ht : ContinuousOn (fun z => (z-w)⁻¹ • f z) (sphere x 1) :=
    ((continuous_id.sub continuous_const).continuousOn.inv₀ hn).smul hc.continuousOn
  ext a
  let A : C(X,E) →L[ℂ] E := ContinuousMap.evalCLM ℂ a
  change f w a = A ((2*(π:ℂ)*Complex.I)⁻¹ • ∮ z in C(x,1), (z-w)⁻¹ • f z)
  rw [map_smul,pass_circle A ht]
  simp only [map_smul,A,ContinuousMap.evalCLM_apply]
  exact ((hd a).diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw).symm

omit [CompleteSpace F] in
theorem iter (A : E →L[ℂ] F) {g : ℂ → E} (hd : Differentiable ℂ g)
    (n : ℕ) (z : ℂ) : iteratedDeriv n (fun s => A (g s)) z = A (iteratedDeriv n g z) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,funext ih,iteratedDeriv_succ]
    exact (A.hasFDerivAt.comp_hasDerivAt z (JetSeries.diff hd n z).hasDerivAt).deriv

end FCI.Hol
