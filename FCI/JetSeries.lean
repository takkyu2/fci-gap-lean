module

public import FCI.Images
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Termwise derivatives of normally summable entire series
-/

@[expose] public section
noncomputable section
open Real Metric
open scoped ComplexConjugate
namespace FCI.JetSeries

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem diff {f : ℂ → E} (hf : Differentiable ℂ f) (n : ℕ) :
    Differentiable ℂ (iteratedDeriv n f) := by
  induction n with
  | zero => simpa
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

def Normal (f : ι → ℂ → E) :=
  ∀ R : ℝ, 0 ≤ R → ∃ u : ι → ℝ, Summable u ∧ ∀ i z, ‖z‖ ≤ R → ‖f i z‖ ≤ u i

theorem Normal.iter {f : ι → ℂ → E} (h : Normal f) (hd : ∀ i, Differentiable ℂ (f i)) (n : ℕ) :
    Normal (fun i => iteratedDeriv n (f i)) := by
  intro R hR
  obtain ⟨u,hu,hb⟩ := h (R+1) (by positivity)
  refine ⟨_,hu.mul_left (n.factorial : ℝ),fun i z hz => ?_⟩
  have he (w : ℂ) (hw : w ∈ sphere z 1) : ‖f i w‖ ≤ u i := by
    have h' := mem_sphere.mp hw
    rw [dist_eq_norm] at h'
    exact hb _ _ (by linarith [norm_le_norm_sub_add w z])
  simpa only [one_pow,div_one] using
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n zero_lt_one
      (hd i).diffContOnCl he

theorem deriv_series {f : ι → ℂ → E} {g : ℂ → E} (h : Normal f)
    (hd : ∀ i, Differentiable ℂ (f i)) (hg : ∀ z, HasSum (fun i => f i z) (g z)) (n : ℕ) :
    ∀ z, HasSum (fun i => iteratedDeriv n (f i) z) (iteratedDeriv n g z) := by
  induction n with
  | zero => simpa using hg
  | succ n ih =>
    intro z
    obtain ⟨u,hu,hb⟩ := h.iter hd n (‖z‖+1) (by positivity)
    have he := Complex.hasSum_deriv_of_summable_norm (F := fun i => iteratedDeriv n (f i))
      hu (fun i => (diff (hd i) n).differentiableOn) isOpen_ball
      (fun i w hw => hb i w (mem_ball_zero_iff.mp hw).le)
      (by simp : z ∈ ball (0:ℂ) (‖z‖+1))
    have ht : (fun w => ∑' i, iteratedDeriv n (f i) w) = iteratedDeriv n g :=
      funext fun w => (ih w).tsum_eq
    rw [ht] at he
    simp only [iteratedDeriv_succ]
    exact he

def reflect (f : ℂ → ℂ) : ℂ → ℂ := conj ∘ f ∘ conj

theorem reflect_diff {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (reflect f) := by
  intro z
  have h := ((hf (conj z)).hasDerivAt.conj_conj).differentiableAt
  rwa [starRingEnd_self_apply] at h

theorem reflect_iter (f : ℂ → ℂ) (k : ℕ) :
    iteratedDeriv k (reflect f) = reflect (iteratedDeriv k f) := by
  induction k with
  | zero => simp
  | succ k ih => rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]; exact deriv_conj_conj

theorem exp_linear (x : ℂ) (n : ℕ) :
    iteratedDeriv n (fun z => Complex.exp (x*z)) 0 = x^n := by
  have h (j : ℕ) : iteratedDeriv j Complex.exp = Complex.exp := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iteratedDeriv_succ,ih]
      exact funext fun z => (Complex.hasDerivAt_exp z).deriv
  rw [iteratedDeriv_comp_const_mul Complex.contDiff_exp,h]
  simp

end FCI.JetSeries
