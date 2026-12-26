module

public import FCI.Signal
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# Square-summable family of readings and its Cauchy estimates
-/

@[expose] public section
noncomputable section
open Real Finset Metric
namespace FCI.Box
open _root_.FCI.Frame Fock

variable {L H : ℕ} (b : Scan) (t : Twist) (v : Space L H)

abbrev Bank (L H : ℕ) := PiLp 2 (fun _ : Cell L H => Space L H)

def bank (z : ℂ) : Bank L H := WithLp.toLp 2 (fun x => probe b t v x z)

theorem bank_diff : Differentiable ℂ (bank b t v) :=
  (differentiable_piLp 2).mpr fun x => probe_diff t x b v

theorem bank_norm (z : ℂ) :
    ‖bank b t v z‖^2 = exp ((b.p:ℝ)*‖z‖^2) * signal b t v z := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact probe_sum b t v z

theorem signal_le_bank (z : ℂ) : signal b t v z ≤ ‖bank b t v z‖^2 := by
  rw [bank_norm]
  exact le_mul_of_one_le_left (signal_nn ..) (one_le_exp_iff.mpr (by positivity))

def ceilingScale (R : ℝ) := exp (3*R^2)

theorem scale_one (R : ℝ) : 1 ≤ ceilingScale R :=
  one_le_exp_iff.mpr (by positivity)

theorem bank_ball {M R : ℝ} (hm : ∀ z, signal b t v z ≤ M)
    {w : ℂ} (hw : ‖w‖ ≤ R) : ‖bank b t v w‖^2 ≤ ceilingScale R * M := by
  rw [bank_norm]
  have hp : (b.p:ℝ) ≤ 3 := by cases b <;> norm_num [Scan.p]
  refine mul_le_mul (exp_le_exp.mpr ?_) (hm _) (signal_nn ..) (exp_pos _).le
  exact mul_le_mul hp (pow_le_pow_left₀ (norm_nonneg _) hw 2) (sq_nonneg _) (by norm_num)

theorem bank_jet (j : ℕ) (x : Cell L H) (z : ℂ) :
    iteratedDeriv j (bank b t v) z x = iteratedDeriv j (probe b t v x) z := by
  let πx := PiLp.proj (𝕜 := ℂ) 2 (fun _ : Cell L H => Space L H) x
  have h (k : ℕ) :
      iteratedDeriv k (probe b t v x) = fun w => πx (iteratedDeriv k (bank b t v) w) := by
    induction k with
    | zero => rw [iteratedDeriv_zero,iteratedDeriv_zero]; rfl
    | succ k ih =>
      rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]
      have hf := ContDiff.differentiable_iteratedDeriv k
        ((bank_diff b t v).contDiff (n := ⊤)) (by simp)
      exact funext fun w => (πx.hasFDerivAt.comp_hasDerivAt w (hf w).hasDerivAt).deriv
  exact (congrFun (h j) z).symm

theorem bank_derivatives {M : ℝ} (hm : ∀ z, signal b t v z ≤ M) (z : ℂ) (j : ℕ) :
    (∑ x, ‖iteratedDeriv j (probe b t v x) z‖^2) ≤
      ((j.factorial:ℝ)^2 * ceilingScale (1+‖z‖)) * M := by
  have hn : 0 ≤ M := (signal_nn b t v z).trans (hm z)
  have hc : 0 ≤ ceilingScale (1+‖z‖) := (exp_pos _).le
  have hh (w) (hw : w ∈ sphere z 1) :
      ‖bank b t v w‖ ≤ √(ceilingScale (1+‖z‖)*M) := by
    have h := mem_sphere.mp hw
    rw [dist_eq_norm] at h
    exact Real.le_sqrt_of_sq_le (bank_ball b t v hm (by linarith [norm_le_norm_sub_add w z]))
  have ht := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j
    (by norm_num : (0:ℝ) < 1) (bank_diff b t v).diffContOnCl hh
  rw [one_pow,div_one] at ht
  have hi := pow_le_pow_left₀ (norm_nonneg _) ht 2
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,Real.sq_sqrt (mul_nonneg hc hn),← mul_assoc] at hi
  simp_rw [bank_jet] at hi
  exact hi

end FCI.Box
