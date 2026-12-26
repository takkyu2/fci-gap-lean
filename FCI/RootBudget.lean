module

public import FCI.FrameInverse
public import FCI.BlochFrame

/-!
# The auxiliary square root in the exponentially weighted Fourier algebra
-/

@[expose] public section
noncomputable section
open Real Filter Topology Finset
namespace FCI.Harmonic
open Box _root_.FCI.Frame

variable {r : ℝ} {f : Twist → ℂ}

def iteration (f : Twist → ℂ) : ℕ → Twist → ℂ
  | 0 => fun _ => 0
  | n+1 => fun t => (f t + iteration f n t ^ 2) * (1/2)

theorem iterate_budget (hr : 0 ≤ r) (hf : Budget r (1/5) f) (n : ℕ) :
    Budget r (1/2) (iteration f n) := by
  induction n with
  | zero => exact (const r 0).mono (by norm_num)
  | succ n ih =>
    exact ((hf.add (ih.pow hr 2)).mul hr (const r (1/2))).mono (by norm_num)

theorem step_budget (hr : 0 ≤ r) (hf : Budget r (1/5) f) (n : ℕ) :
    Budget r ((1/2)^n) (fun t => iteration f (n+1) t - iteration f n t) := by
  induction n with
  | zero =>
    simpa only [iteration,sub_zero,pow_zero] using
      (iterate_budget hr hf 1).mono (by norm_num : (1/2:ℝ) ≤ 1)
  | succ n ih =>
    have hi := ((ih.mul hr ((iterate_budget hr hf (n+1)).add
      (iterate_budget hr hf n))).mul hr (const r (1/2)))
    have he (t) : iteration f (n+2) t - iteration f (n+1) t =
        (iteration f (n+1) t - iteration f n t) * (iteration f (n+1) t + iteration f n t) *
          (1/2) := by
      simp only [iteration]
      ring
    simp_rw [he]
    exact hi.mono (by rw [pow_succ]; norm_num)

theorem iterate_error (hr : 0 ≤ r) (hf : Budget r (1/5) f) (t : Twist)
    {z : ℂ} (hz : ‖z‖ ≤ 1/2) (he : (f t + z^2)*(1/2) = z) (n : ℕ) :
    ‖iteration f n t - z‖ ≤ (1/2)^n := by
  induction n with
  | zero => simpa [iteration] using hz.trans (by norm_num : (1/2:ℝ) ≤ 1)
  | succ n ih =>
    have hi := (norm_add_le (iteration f n t) z).trans
      (add_le_add ((iterate_budget hr hf n).bound hr t) hz)
    have hi' : ‖iteration f n t + z‖ ≤ 1 := by linarith
    rw [show iteration f (n+1) t - z =
      (iteration f n t - z) * (iteration f n t + z) * (1/2) by
        rw [iteration]; linear_combination he,norm_mul,norm_mul,pow_succ]
    have hu := mul_le_mul ih hi' (norm_nonneg _) (by positivity)
    rw [mul_one] at hu
    exact mul_le_mul hu (by norm_num) (norm_nonneg _) (by positivity)

theorem budget_fixed (hr : 0 ≤ r) (hf : Budget r (1/5) f)
    {g : Twist → ℂ} (hg : ∀ t, ‖g t‖ ≤ 1/2)
    (he : ∀ t, (f t + g t^2)*(1/2) = g t) : Budget r 2 g := by
  have hs := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [show (1-1/2:ℝ)⁻¹ = 2 by norm_num] at hs
  refine add_series (F := fun n t => iteration f (n+1) t - iteration f n t) hr hs
    (step_budget hr hf) fun t => ?_
  have hu : Summable (fun n => iteration f (n+1) t - iteration f n t) :=
    hs.summable.of_norm_bounded fun n => (step_budget hr hf n).bound hr t
  refine (hasSum_iff_tendsto_nat_of_summable_norm hu.norm).mpr ?_
  have hx (n : ℕ) := sum_range_sub (fun i => iteration f i t) n
  simp only [show iteration f 0 t = 0 from rfl, sub_zero] at hx
  simp only [hx]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (iterate_error hr hf t (hg t) (he t))
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))

theorem damping_pos (t : Twist) : 0 < damping t := by
  have h := positive t.1 t.2
  unfold damping frameRad frameFloor
  positivity

theorem damping_deficit (t : Twist) : ‖1-(damping t:ℂ)‖ ≤ 1/2 := by
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith [damping_pos t,(damping_sq t).1,(damping_sq t).2]

theorem damping_fixed (t : Twist) :
    (1-(frameFloor:ℂ)*(F t.1 t.2:ℂ)⁻¹ + (1-(damping t:ℂ))^2) * (1/2) = 1 - (damping t:ℂ) := by
  have he : (damping t:ℂ)^2 = (frameFloor:ℂ)*(F t.1 t.2:ℂ)⁻¹ := by
    rw [← Complex.ofReal_pow,damping,div_pow,Real.sq_sqrt (by norm_num [frameFloor]),frameRad,
      Real.sq_sqrt (positive ..).le,div_eq_mul_inv,Complex.ofReal_mul,Complex.ofReal_inv]
  linear_combination he / 2

theorem damping_budget :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1/8 ∧ Budget r 2 (fun t => 1-(damping t:ℂ)) := by
  obtain ⟨r,hr,hu,_,hf⟩ := inverse_budget
  exact ⟨r,hr,hu,budget_fixed hr.le (hf.mono (by norm_num)) damping_deficit damping_fixed⟩

end FCI.Harmonic
