module

public import FCI.AbsoluteMoment
public import FCI.AntiAngle

/-!
# The complete signed relative angular momentum series
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Hol
open Radial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem shell_int (F : ℂ → E) (n : ℕ) : IntegrableOn (shellTerm F n) (Ioi 0) :=
  (combination_int n).const_mul _

theorem shell_abs (F : ℂ → E) (n : ℕ) :
    ∫ r in Ioi (0:ℝ), ‖(shellTerm F n r:ℂ)‖ ≤
      2*π * ((2 + 3*(n:ℝ))*‖tay F n‖^2 * amount (4/3) n) := by
  simp only [shellTerm,Complex.norm_real,norm_mul,norm_pow,norm_neg,norm_one,one_pow,
    Real.norm_eq_abs,abs_norm,abs_of_pos pi_pos,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [mul_one,integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (combination_abs n) (by positivity)).trans_eq ?_
  ring

def signedCoeff (n : ℕ) : ℝ := 3/2 * (3*(n:ℝ)-1) * (-1/2)^n

theorem shell_value (F : ℂ → E) (n : ℕ) :
    -((2/π:ℝ)^2 * ∫ r in Ioi (0:ℝ), shellTerm F n r) =
      2/π * signedCoeff n * mass (2/3) F n := by
  unfold shellTerm
  rw [integral_const_mul,combination_eq]
  have h := amount_mass F n
  rw [signedCoeff,show (-1/2:ℝ)^n = (-1)^n * (1/2:ℝ)^n by rw [← mul_pow]; congr 1; ring]
  have hp := pi_pos.ne'
  field_simp
  linear_combination (-8 * (1-3*n)) * h

variable [CompleteSpace E] {F : ℂ → E} {C : ℝ}

theorem plane_series (h : Growth F C) (hf : Differentiable ℂ F)
    (hc : Continuous (exchangeForm F)) (hi : Integrable (exchangeForm F)) :
    HasSum (fun n => ∫ r in Ioi (0:ℝ), (shellTerm F n r:ℂ)) (∫ z, exchangeForm F z) := by
  have hu := hasSum_integral_of_summable_integral_norm
    (F := fun n r => (shellTerm F n r:ℂ)) (μ := volume.restrict (Ioi (0:ℝ)))
    (fun n => (shell_int F n).ofReal)
    ((h.summable hf).mul_left (2*π) |>.of_nonneg_of_le
      (fun _ => integral_nonneg fun _ => norm_nonneg _) (shell_abs F))
  rw [plane hc hi]
  convert hu using 1
  symm
  exact setIntegral_congr_fun measurableSet_Ioi fun r hr => (shell_series hf hr).tsum_eq

theorem exchange_series (h : Growth F C) (hf : Differentiable ℂ F)
    (hc : Continuous (exchangeForm F)) (hi : Integrable (exchangeForm F)) :
    HasSum (fun n => 2/π * signedCoeff n * mass (2/3) F n)
      (-(((2/π:ℝ):ℂ)^2 * ∫ z, exchangeForm F z).re) := by
  have he := ((Complex.reCLM.hasSum (plane_series h hf hc hi)).mul_left ((2/π:ℝ)^2)).neg
  rw [← Complex.ofReal_pow,Complex.re_ofReal_mul]
  simp only [Complex.reCLM_apply,integral_complex_ofReal,Complex.ofReal_re,shell_value] at he
  exact he

end FCI.Hol

namespace FCI.Box
open _root_.FCI.Frame Hol

variable {L H m : ℕ} [NeZero L] [NeZero H] (t : Deformation) (v : Space L H)

def threeMass (n : ℕ) := pairWeight * mass (2/3) (fThree t v) n

theorem growth_three (hl : m ≤ L) (hh : m ≤ H) :
    Hol.Growth (fThree t v) ((1+windingError m 0 0) * ∫ x in tile L H 0, mDensity t v x) := by
  refine ⟨mul_nonneg (add_nonneg zero_le_one (windingError_nn ..))
    (integral_nonneg (mDensity_nonneg t v)),fun u => ?_⟩
  rw [← mul_assoc]
  exact fThree_bound t v hl hh u

theorem singleCost_series :
    HasSum (fun n => signedCoeff n * threeMass t v n) (singleCost t v) := by
  have hc := averagedSingle_cont t v
  have hi := averagedSingle_int t v
  rw [funext (exchange_relative t v)] at hc hi
  rw [singleCost_relative]
  refine (Hol.exchange_series (growth_three t v (Nat.zero_le L) (Nat.zero_le H))
    (fThree_diff t v) hc hi).congr_fun fun n => ?_
  unfold threeMass pairWeight
  ring

end FCI.Box
