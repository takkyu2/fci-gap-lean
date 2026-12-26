module

public import FCI.RadialMask

/-!
# Cost of tapering on the first 73 Gaussian moments
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set Metric Finset
namespace FCI.Radial
open Hol

def lowerShell (n : ℕ) (r : ℝ) := moment 2 n r - moment 2 (n+1) r / 4096

theorem lowerShell_eq (n : ℕ) (r : ℝ) : lowerShell n r =
    (1-r^2/4096) * r * exp (-2*r^2) * r^(2*n) := by
  simp only [lowerShell,moment,Nat.mul_add,pow_add,pow_one,Nat.mul_one]
  ring

theorem lowerShell_int (n : ℕ) : IntegrableOn (lowerShell n) (Ioi 0) :=
  (moment_int (by norm_num : (0:ℝ) < 2) n).sub
    ((moment_int (by norm_num : (0:ℝ) < 2) (n+1)).div_const _)

theorem lowerShell_sum (n : ℕ) :
    4 * ∫ r in Ioi (0:ℝ), lowerShell n r =
      (1-((n:ℝ)+1)/8192) * (n.factorial:ℝ) / 2^n := by
  have hp : (0:ℝ) < 2 := by norm_num
  unfold lowerShell
  rw [integral_sub (moment_int hp n) ((moment_int hp (n+1)).div_const _),
    integral_div,moment_eq hp,moment_eq hp,amount_up hp,amount,pow_succ]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def partialRadial (F : ℂ → E) (n : ℕ) (r : ℝ) :=
  4 * lowerShell n r * ‖tay F n‖^2

theorem partialRadial_int (F : ℂ → E) (n : ℕ) :
    IntegrableOn (partialRadial F n) (Ioi 0) :=
  ((lowerShell_int n).const_mul _).mul_const _

theorem partialRadial_lower (F : ℂ → E) {n : ℕ} (hn : n ≤ 72) :
    99/100 * mass 2 F n ≤ ∫ r in Ioi (0:ℝ), partialRadial F n r := by
  have hh : (n:ℝ) ≤ 72 := by exact_mod_cast hn
  unfold partialRadial
  rw [integral_mul_const,integral_const_mul,lowerShell_sum,mass,← mul_assoc,
    ← mul_div_assoc]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
      (by positivity)) (by positivity)) (by positivity)

omit [InnerProductSpace ℂ E]

def sample (F : ℂ → E) (z : ℂ) := mask z * (exp (-2*‖z‖^2) * ‖F z‖^2)

theorem sample_cont {F : ℂ → E} (hc : Continuous F) : Continuous (sample F) :=
  mask_cont.mul ((bell_cont 2).mul (hc.norm.pow 2))

theorem sample_int {F : ℂ → E} (hc : Continuous F) : Integrable (sample F) :=
  mask_int ((bell_cont 2).mul (hc.norm.pow 2))

theorem sample_average (F : ℂ → E) {r : ℝ} (hr : 0 < r) :
    circleAverage (sample F) 0 r =
      (taper r * exp (-2*r^2)) * circleAverage (fun z => ‖F z‖^2) 0 r := by
  have he : circleAverage (sample F) 0 r = circleAverage
      (fun z => (taper r * exp (-2*r^2)) • ‖F z‖^2) 0 r := by
    apply circleAverage_congr_sphere
    intro z hz
    simp only [sample,mask,(mem_sphere_zero_iff_norm.mp hz).trans (abs_of_pos hr),
      smul_eq_mul,mul_assoc]
  rw [he,circleAverage_fun_smul,smul_eq_mul]

end FCI.Radial
