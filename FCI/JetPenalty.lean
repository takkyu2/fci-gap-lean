module

public import FCI.JetBoundary

/-!
# Unnormalised jet penalty

The coefficient on the boundary integral is independent of the number of
jet constraints. Only the additive error pays for interpolation.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Metric Finset
namespace FCI.Repair

theorem twice_sq {V : Type*} [SeminormedAddCommGroup V] {x y : V} {a : ℝ}
    (h : ‖x-y‖^2 ≤ a) : ‖x‖^2 ≤ 2*‖y‖^2 + 2*a := by
  have ht : ‖x‖ ≤ ‖x-y‖+‖y‖ := by simpa using norm_add_le (x-y) y
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) ht 2, sq_nonneg (‖x-y‖-‖y‖)]

theorem edge_error {c : ℂ} {R a : ℝ} {f g : ℂ → ℂ}
    (hr : 0 ≤ R) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ w ∈ closedBall c |R|, ‖f w - g w‖^2 ≤ a) :
    edge c R g ≤ 2 * edge c R f + 2*a := by
  have hi : CircleIntegrable (fun z => ‖f z‖^2) c R :=
    (hf.norm.pow 2).continuousOn.circleIntegrable hr
  have hu : edge c R g ≤ circleAverage
      ((2:ℝ) • (fun z => ‖f z‖^2) + fun _ : ℂ => 2*a) c R := by
    apply circleAverage_mono ((hg.norm.pow 2).continuousOn.circleIntegrable hr)
      (hi.const_smul.add (circleIntegrable_const ..))
    intro w hw
    exact twice_sq (by rw [norm_sub_rev]; exact h w (sphere_subset_closedBall hw))
  rw [circleAverage_add hi.const_smul (circleIntegrable_const ..),
    circleAverage_smul,smul_eq_mul,circleAverage_const] at hu
  exact hu

def cost (S : Finset ℂ) (m : ℂ → ℕ) (f : ℂ → ℂ) :=
  ∑ z ∈ S, ∑ j ∈ range (m z), ‖iteratedDeriv j f z‖^2

theorem cost_nn (S : Finset ℂ) (m : ℂ → ℕ) (f : ℂ → ℂ) :
    0 ≤ cost S m f :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem jet_penalty {c : ℂ} {R B : ℝ} {S : Finset ℂ}
    (hr : 0 < R) (hb : 1 ≤ B) (hs : ∀ z ∈ S, z ∈ closedBall c |R|)
    (m : ℂ → ℕ) :
    ∃ K ≥ (0:ℝ), ∀ f : ℂ → ℂ, Differentiable ℂ f →
      ((∑ z ∈ S, m z * logWeight c R z) - B) * ‖f c‖^2 ≤
        4 * exp (-(2*B)) * edge c R f + K * cost S m f := by
  classical
  let J := Σ z : S, Fin (m z)
  let Z : J → ℂ := fun t => t.1
  let k : J → ℕ := fun t => t.2
  obtain ⟨C,hC,h⟩ := fix_table Z k (isCompact_closedBall c |R|)
  let A := (∑ z ∈ S, m z * logWeight c R z) - B
  let e := exp (-(2*B))
  have he : 0 < e := exp_pos _
  refine ⟨(2 * |A| + 4*e)*C,by positivity,fun f hf => ?_⟩
  change A * _ ≤ 4 * e * _ + _
  rcases le_total A 0 with ha|ha
  · have := edge_nn (c := c) hf.continuous hr.le
    have := cost_nn S m f
    exact (mul_nonpos_of_nonpos_of_nonneg ha (sq_nonneg _)).trans (by positivity)
  obtain ⟨g,hg,hz,ht⟩ := h f hf
  have hj : ∑ j : J, ‖iteratedDeriv (k j) f (Z j)‖^2 = cost S m f := by
    rw [Fintype.sum_sigma,cost,← S.sum_attach]
    exact sum_congr rfl fun z _ => Fin.sum_univ_eq_sum_range
      (fun i => ‖iteratedDeriv i f z‖^2) _
  rw [hj] at ht
  have h₁ : A * ‖g c‖^2 ≤ e * edge c R g :=
    exact_jets hr hb hs hg fun z hzz j hjj => hz ⟨⟨z,hzz⟩,⟨j,hjj⟩⟩
  have h₂ := mul_le_mul_of_nonneg_left
    (twice_sq (ht c (mem_closedBall_self (abs_nonneg R)))) ha
  have h₃ := mul_le_mul_of_nonneg_left (edge_error hr.le hf.continuous hg.continuous ht) he.le
  rw [abs_of_nonneg ha]
  linarith only [h₁,h₂,h₃]

end FCI.Repair
