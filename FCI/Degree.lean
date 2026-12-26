module

public import FCI.Layers

/-!
# The degree bound and Gaussian growth

The estimate uses no limit exchange in the state. First the function
and the observation are fixed. Then the counting radius tends to infinity.
-/

@[expose] public section
noncomputable section
open Finset Real Metric
namespace FCI.Box
open _root_.FCI.Frame

theorem quad_le {A B C : ℝ} (h : ∀ n : ℕ, 0 < n → A*(n:ℝ)^2 ≤ B*n+C) : A ≤ 0 := by
  by_contra! ha
  obtain ⟨n,hn⟩ := exists_nat_gt ((|B|+|C|)/A+1)
  have h1 : (1:ℝ) < n := by linarith [show 0 ≤ (|B|+|C|)/A by positivity]
  have h2 : |B|+|C| < n*A := (div_lt_iff₀ ha).mp (by linarith)
  have h3 : (0:ℝ) < n := by linarith
  have h4 := mul_lt_mul_of_pos_right h2 h3
  linarith [h n (by exact_mod_cast h3), mul_le_mul_of_nonneg_right (le_abs_self B) h3.le,
    le_abs_self C, le_mul_of_one_le_right (abs_nonneg C) h1.le]

theorem degree_calc {S M D p K u : ℝ} (hd : 0 < D)
    (h : ∀ n : ℕ, 0 < n → S * (((n:ℝ)^2-7*n)/2 * D^2) ≤
       (K + p/2 * (D*n+u)^2)*M) :
    S ≤ p*M := by
  have ht : (S-p*M)*D^2/2 ≤ 0 :=
    quad_le (B := S*7/2*D^2+p*D*u*M) (C := (K+p/2*u^2)*M)
      (fun n hn => by linarith [h n hn])
  by_contra! hs
  exact (not_lt_of_ge ht) (div_pos (mul_pos (sub_pos.mpr hs) (sq_pos_of_pos hd)) (by norm_num))

variable {L H : ℕ} [NeZero L] [NeZero H]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {f : ℂ → E} {l : E →L[ℂ] ℂ} {b : Cell L H → ℕ} {c : ℂ} {p : ℝ}

def Growth (p : ℝ) (f : ℂ → E) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ z, ‖f z‖ ≤ C * exp (p/2 * ‖z‖^2)

def CovariantNorm (L H : ℕ) (p : ℝ) (f : ℂ → E) : Prop :=
  ∀ z j, exp (-(p/2 * ‖z+Z (turn L H j)‖^2)) * ‖f (z+Z (turn L H j))‖ =
    exp (-(p/2 * ‖z‖^2)) * ‖f z‖

omit [NormedSpace ℂ E] [CompleteSpace E] in
theorem growth_of_periods (hf : Continuous f) (ht : CovariantNorm L H p f) :
    Growth p f := by
  let F := fun z => exp (-(p/2 * ‖z‖^2)) * ‖f z‖
  have hF : Continuous F := by unfold F; fun_prop
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) (span L H)).bddAbove_image hF.continuousOn
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun z => ?_⟩
  obtain ⟨j,hj⟩ := cover_tile L H 0 z
  rw [zero_add] at hj
  have hm : z-Z (turn L H j) ∈ closedBall (0:ℂ) (span L H) := by
    rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]
    exact tile_dist hj
  have he : F z = F (z-Z (turn L H j)) := by
    simpa only [sub_add_cancel] using ht (z-Z (turn L H j)) j
  have hl : F z ≤ max 1 C := he.le.trans ((hC ⟨_,hm,rfl⟩).trans (le_max_right _ _))
  unfold F at hl
  rw [exp_neg, inv_mul_eq_div] at hl
  exact (div_le_iff₀ (exp_pos _)).mp hl

omit [CompleteSpace E] in
theorem observation_growth (h : Growth p f) (l : E →L[ℂ] ℂ) :
    Growth p (fun z => l (f z)) := by
  obtain ⟨C,hC,hb⟩ := h
  refine ⟨(1+‖l‖)*C,by positivity,fun z => ?_⟩
  rw [mul_assoc]
  exact (l.le_opNorm _).trans (mul_le_mul (by linarith) (hb z) (norm_nonneg _) (by positivity))

theorem degree_marks {α : Type} [Fintype α] {t : α → ℂ} {b : α → ℕ}
    (heq : Distinct L H t) {p : ℝ} (hp : 0 ≤ p) (hf : Differentiable ℂ f) (hc : l (f c) ≠ 0)
    (henv : Growth p f) (hb : ∀ x, 0 < b x) (hz : AtMarks L H t f l b) :
    (∑ x, (b x:ℝ)) ≤ p * ((L:ℝ)*H) := by
  let l' := (l (f c))⁻¹ • l
  have hc' : l' (f c) = 1 := inv_mul_cancel₀ hc
  have hz' : AtMarks L H t f l' b := by
    intro x j n hn
    simp [l', hz x j n hn]
  obtain ⟨K,hK,hk⟩ := observation_growth henv l'
  apply degree_calc (K := |log K|) (u := ‖c‖) (span_pos L H)
  intro n hn
  apply mass_marks heq hf hc' hb hz' hn
  intro z h
  rcases (norm_nonneg (l' (f z))).eq_or_lt with he|he
  · rw [← he, log_zero]
    positivity
  have hl := log_le_log he (hk z)
  rw [log_mul hK.ne' (exp_pos _).ne', log_exp] at hl
  apply hl.trans
  apply add_le_add (le_abs_self _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [mem_sphere, dist_eq_norm, abs_of_pos (mul_pos (span_pos L H)
    (show (0:ℝ) < n by exact_mod_cast hn))] at h
  exact (norm_le_norm_sub_add z c).trans_eq (by rw [h])

theorem degree {p : ℝ} (hp : 0 ≤ p) (hf : Differentiable ℂ f) (hc : l (f c) ≠ 0)
    (henv : Growth p f) (hb : ∀ x, 0 < b x) (hz : Zeros f l b) :
    (∑ x, (b x:ℝ)) ≤ p * ((L:ℝ)*H) :=
  degree_marks cells_distinct hp hf hc henv hb hz

end FCI.Box
