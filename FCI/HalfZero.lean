module

public import FCI.Hex

/-!
# Uniqueness from the half lattice

An entire function of growth at most C exp(1.05 |z|²) vanishing at each
half site is zero. The constant C need not be uniform in a family of functions.
-/

@[expose] public section
noncomputable section
open Finset Real Metric MeromorphicOn
namespace FCI.Frame

theorem entire_order {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c : ℂ} (hc : f c ≠ 0)
    {z : ℂ} : analyticOrderAt f z ≠ ⊤ := by
  intro he
  have ha : AnalyticOnNhd ℂ f Set.univ := fun w _ => hf.analyticAt w
  have h₀ : AnalyticOnNhd ℂ (fun _ : ℂ => (0:ℂ)) Set.univ := fun _ _ => analyticAt_const
  exact hc (congrFun (ha.eq_of_eventuallyEq h₀ (analyticOrderAt_eq_top.mp he)) c)

theorem simple_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c : ℂ} (hc : f c ≠ 0)
    {z : ℂ} (hz : f z = 0) {U : Set ℂ} (hu : z ∈ U) :
    1 ≤ (divisor f U z : ℝ) := by
  have ha : AnalyticOnNhd ℂ f U := fun w _ => hf.analyticAt w
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp (entire_order hf hc (z := z))
  have hn' : 1 ≤ n := by
    by_contra! h
    have : analyticOrderAt f z = 0 := by rw [← hn, show n = 0 by omega]; rfl
    exact ((hf.analyticAt z).analyticOrderAt_eq_zero.mp this) hz
  rw [ha.divisor_apply hu, ← hn, ENat.map_natCast, WithTop.untop₀_coe]
  exact_mod_cast hn'

theorem patch_jensen {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c : ℂ} (hc : f c = 1)
    (hz : ∀ z : Site, f (Z z/2) = 0) {N : ℕ} (hN : 0 < N)
    {B : ℝ} (hb : ∀ z ∈ sphere c |radius N c|, Real.log ‖f z‖ ≤ B) :
    step * ((N:ℝ)^3-N) ≤ radius N c * B := by
  classical
  have hc' : f c ≠ 0 := by simp [hc]
  have ht (t : Edge) : f (halfNode t) = 0 := hz (node t)
  have hne (t : Edge) (_ : t ∈ patch N) : c ≠ halfNode t := by
    intro he
    exact hc' (he.symm ▸ ht t)
  apply (log_lower hN hne).trans
  apply mul_le_mul_of_nonneg_left _ (radius_pos hN c).le
  let S := (patch N).image halfNode
  have hS : ∀ z ∈ S, z ∈ closedBall c |radius N c| := by
    intro z h
    obtain ⟨t,ht',rfl⟩ := mem_image.mp h
    exact node_mem ht' c
  have ha : AnalyticOnNhd ℂ f (closedBall c |radius N c|) := fun z _ => hf.analyticAt z
  have hj := FCI.count_samples (radius_pos hN c) hS ha hc (m := fun _ => 1) (by
    intro z h
    obtain ⟨t,ht',rfl⟩ := mem_image.mp h
    exact simple_zero hf hc' (ht t) (node_mem ht' c))
  simp only [one_mul, S, sum_image (half_inj N)] at hj
  exact hj.trans (circleAverage_mono_on_of_le_circle
    ((ha.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm) hb)

theorem step_lb : 1/2 < step := by
  nlinarith [step_sq, g_bounds.1, step_pos]

theorem log_limit {c z : ℂ} {N : ℕ} {K : ℝ} (hp : 0 < K)
    (hc : 2000*‖c‖ ≤ (N:ℝ)) (hK : log K ≤ (N:ℝ)^2/100) (hN : 0 < N)
    (hz : z ∈ sphere c |radius N c|) {u : ℝ} (hu : 0 ≤ u)
    (hb : u ≤ K * exp (21/20 * ‖z‖^2)) :
    log u ≤ 99/100 * (N:ℝ)^2 := by
  rcases hu.eq_or_lt with h|h
  · rw [← h, log_zero]
    positivity
  have h' := log_le_log h hb
  rw [Real.log_mul hp.ne' (exp_pos _).ne', log_exp] at h'
  rw [mem_sphere, dist_eq_norm, abs_of_pos (radius_pos hN c), radius] at hz
  have hstep : ‖c‖ ≤ step * N / 1000 := by
    nlinarith [mul_le_mul_of_nonneg_right step_lb.le (Nat.cast_nonneg (α := ℝ) N)]
  have hzn : ‖z‖ ≤ 1002/1000 * (step * N) := by
    linarith [norm_le_norm_sub_add z c]
  have he := pow_le_pow_left₀ (norm_nonneg _) hzn 2
  rw [mul_pow, mul_pow, step_sq] at he
  linarith [sq_nonneg (N:ℝ), mul_le_mul_of_nonneg_right g_bounds.2.le (sq_nonneg (N:ℝ))]

theorem half_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) {C : ℝ} (hC : 0 < C)
    (hb : ∀ z, ‖f z‖ ≤ C * exp (21/20 * ‖z‖^2)) (hz : ∀ z : Site, f (Z z/2) = 0) :
    ∀ c, f c = 0 := by
  intro c
  by_contra h
  let K := C / ‖f c‖
  have hn := norm_pos_iff.mpr h
  have hK := div_pos hC hn
  obtain ⟨N,hN⟩ := exists_nat_gt (2000*‖c‖ + |log K| + 100)
  have hl : (100:ℝ) < N := by linarith [norm_nonneg c, abs_nonneg (log K)]
  have hn' : (0:ℝ) < N := by linarith
  have hn₀ : 0 < N := by exact_mod_cast hn'
  have hc : 2000*‖c‖ ≤ (N:ℝ) := by linarith [abs_nonneg (log K)]
  have hlog : log K ≤ (N:ℝ)^2/100 := by nlinarith [le_abs_self (log K), norm_nonneg c]
  let F' := fun z => f z / f c
  have hF' : Differentiable ℂ F' := hf.div_const _
  have h1 : F' c = 1 := div_self h
  have h0 (z : Site) : F' (Z z/2) = 0 := by simp [F', hz]
  have hl' := patch_jensen hF' h1 h0 hn₀ (B := 99/100 * (N:ℝ)^2) (by
    intro z hs
    apply log_limit hK hc hlog hn₀ hs (norm_nonneg _)
    rw [show ‖F' z‖ = ‖f z‖ / ‖f c‖ from norm_div _ _, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hb z) hn.le)
  have hR : radius N c ≤ 1001/1000 * (step * N) := by
    unfold radius
    nlinarith [mul_le_mul_of_nonneg_right step_lb.le hn'.le]
  have hu := hl'.trans (mul_le_mul_of_nonneg_right hR (by positivity))
  have he : 200 * (N:ℝ) < (N:ℝ)^3 := by
    have hh : 0 < (N:ℝ)^2-200 := by nlinarith
    linarith [mul_pos hh hn']
  linarith [mul_lt_mul_of_pos_left he step_pos, mul_pos step_pos hn']

end FCI.Frame
