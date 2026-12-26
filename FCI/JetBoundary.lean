module

public import FCI.JetRepair
public import FCI.Wronskian

/-!
# A quadratic version of Jensen for small central amplitudes
-/

@[expose] public section
noncomputable section
open Real MeasureTheory MeromorphicOn Metric Finset
namespace FCI.Repair

def edge (c : ℂ) (R : ℝ) (f : ℂ → ℂ) :=
  circleAverage (fun z => ‖f z‖^2) c R

theorem edge_nn {f : ℂ → ℂ} (hf : Continuous f) {c : ℂ} {R : ℝ} (hr : 0 ≤ R) :
    0 ≤ edge c R f := by
  calc
    _ = circleAverage (fun _ : ℂ => (0:ℝ)) c R := (circleAverage_const ..).symm
    _ ≤ _ := circleAverage_mono (circleIntegrable_const ..)
      ((hf.norm.pow 2).continuousOn.circleIntegrable hr) (fun _ _ => sq_nonneg _)

theorem boundary_mul {x u B : ℝ} (hx : 0 ≤ x) (hu : 0 < u) (hb : 1 ≤ B) :
    u^2 * log (u⁻¹*x) ≤ u^2 * B + exp (-(2*B))*x^2 := by
  have h := mul_le_mul_of_nonneg_left (log_boundary (mul_nonneg (inv_pos.mpr hu).le hx) hb)
    (sq_nonneg u)
  rw [mul_sub,mul_add,mul_div_assoc',mul_pow,inv_pow,← mul_assoc _ _ (x^2),mul_inv_cancel₀ (pow_ne_zero _ hu.ne'),
    one_mul] at h
  rw [Real.exp_neg,← div_eq_inv_mul (x ^ 2)]
  linarith [sq_nonneg u,div_nonneg (sq_nonneg x) (Real.exp_pos (2*B)).le]

theorem exact_jets {c : ℂ} {R B : ℝ} {S : Finset ℂ} {m : ℂ → ℕ} {f : ℂ → ℂ}
    (hr : 0 < R) (hb : 1 ≤ B) (hs : ∀ z ∈ S, z ∈ closedBall c |R|)
    (hf : Differentiable ℂ f) (hm : ∀ z ∈ S, ∀ j < m z, iteratedDeriv j f z = 0) :
    ((∑ z ∈ S, m z * logWeight c R z) - B) * ‖f c‖^2 ≤ exp (-(2*B)) * edge c R f := by
  by_cases he : f c = 0
  · rw [he,norm_zero,zero_pow (by decide),mul_zero]
    exact mul_nonneg (exp_pos _).le (edge_nn hf.continuous hr.le)
  let l := (f c)⁻¹ • ContinuousLinearMap.id ℂ ℂ
  let g := fun z => l (f z)
  have hg : AnalyticOnNhd ℂ g (closedBall c |R|) :=
    fun z _ => (l.differentiable.comp hf).analyticAt z
  have hc : g c = 1 := inv_mul_cancel₀ he
  have hd (z) (hz : z ∈ S) : (m z:ℝ) ≤ (divisor g (closedBall c |R|) z : ℝ) := by
    apply Jets.observation_order hf l (hs z hz) (c := c) (by change g c ≠ 0; rw [hc]; exact one_ne_zero)
    exact fun j hj => by rw [hm z hz j hj,map_zero]
  have hj := mul_le_mul_of_nonneg_left (count_samples hr hs hg hc hd) (sq_nonneg ‖f c‖)
  have hi : CircleIntegrable (fun z => log ‖g z‖) c R :=
    (hg.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have hi' : CircleIntegrable (fun z => ‖f z‖^2) c R :=
    (hf.continuous.norm.pow 2).continuousOn.circleIntegrable hr.le
  have h₁ : circleAverage (‖f c‖^2 • (fun z => log ‖g z‖)) c R ≤
      circleAverage ((fun _ : ℂ => ‖f c‖^2 * B) + exp (-(2*B)) • (fun z => ‖f z‖^2)) c R := by
    apply circleAverage_mono hi.const_smul ((circleIntegrable_const ..).add hi'.const_smul)
    intro z _
    simp only [g,l,smul_apply,ContinuousLinearMap.id_apply,Pi.smul_apply,
      Pi.add_apply,smul_eq_mul,norm_mul,norm_inv]
    exact boundary_mul (norm_nonneg _) (norm_pos_iff.mpr he) hb
  rw [circleAverage_smul,circleAverage_add (circleIntegrable_const ..) hi'.const_smul,
    circleAverage_const,circleAverage_smul,smul_eq_mul,smul_eq_mul] at h₁
  unfold edge
  linarith only [hj,h₁]

end FCI.Repair
