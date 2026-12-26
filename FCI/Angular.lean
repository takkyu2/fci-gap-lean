module

public import FCI.MapHolomorphic
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Complex.MeanValue

/-!
# Extracting a relative Taylor coefficient by circular averaging
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Metric
open scoped ComplexConjugate
namespace FCI.Hol

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {F : ℂ → E} {R : ℝ}

def tay (F : ℂ → E) (n : ℕ) := (n.factorial:ℂ)⁻¹ • iteratedDeriv n F 0

theorem expansion (hf : Differentiable ℂ F) (z : ℂ) :
    HasSum (fun n => z ^ n • tay F n) (F z) := by
  refine (Complex.hasSum_taylorSeries_of_entire hf 0 z).congr_fun fun n => ?_
  rw [sub_zero,tay,smul_comm]

theorem tay_le (hf : Differentiable ℂ F) (hR : 0 < R) {B : ℝ}
    (hb : ∀ z ∈ sphere (0:ℂ) R, ‖F z‖ ≤ B) (n : ℕ) : ‖tay F n‖ ≤ B / R^n := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR hf.diffContOnCl hb
  rw [tay,norm_smul,norm_inv,Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by
    have hh : (n.factorial:ℝ) ≠ 0 := by positivity
    field_simp)

theorem tay_sum (hf : Differentiable ℂ F) (hR : 0 < R) :
    Summable (fun n => R ^ n * ‖tay F n‖) := by
  obtain ⟨B,hB⟩ := (isCompact_sphere (0:ℂ) (2*R)).bddAbove_image hf.continuous.norm.continuousOn
  apply ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left B).of_nonneg_of_le (fun n => by positivity)
  intro n
  refine (mul_le_mul_of_nonneg_left (tay_le hf (by positivity : 0 < 2*R)
    (fun z hz => hB ⟨z,hz,rfl⟩) n) (by positivity : 0 ≤ R^n)).trans_eq ?_
  rw [div_pow,mul_pow,one_pow]
  field_simp

theorem pick (hf : Differentiable ℂ F) (hR : 0 < R) (n : ℕ) :
    circleAverage (fun z => conj z ^ n • F z) 0 R = (R:ℂ)^(2*n) • tay F n := by
  have hs : (∮ z in C(0,R), (z-0)⁻¹ • (conj z ^ n • F z)) =
      ∮ z in C(0,R), (R:ℂ)^(2*n) • ((1/(z-0)^(n+1)) • F z) := by
    apply circleIntegral.integral_congr hR.le
    intro z hz
    have he : (R:ℂ)^2 = z * conj z := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,mem_sphere_zero_iff_norm.mp hz,Complex.ofReal_pow]
    have hn : z ≠ 0 := norm_pos_iff.mp (by rwa [mem_sphere_zero_iff_norm.mp hz])
    dsimp only
    rw [sub_zero,pow_mul,he,mul_pow,pow_succ,← mul_smul,← mul_smul]
    congr 1
    field_simp
  rw [circleAverage_eq_circleIntegral hR.ne',hs,circleIntegral.integral_smul,
    hf.diffContOnCl.circleIntegral_one_div_sub_center_pow_smul hR n,tay,
    ← mul_smul,← mul_smul,← mul_smul]
  congr 1
  have hh : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  field_simp

theorem euler_step (hf : Differentiable ℂ F) (n : ℕ) (z : ℂ) :
    iteratedDeriv n (fun u => u • deriv F u) z =
      z • iteratedDeriv (n+1) F z + (n:ℂ) • iteratedDeriv n F z := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    have hd := JetSeries.diff hf
    rw [iteratedDeriv_succ,funext ih]
    have hk := ((hasDerivAt_id' z).smul (hd (n+1) z).hasDerivAt).add
      ((hd n z).hasDerivAt.const_smul (n:ℂ))
    simp only [one_smul] at hk
    refine hk.deriv.trans ?_
    simp only [iteratedDeriv_succ,Nat.cast_add,Nat.cast_one,add_smul,one_smul]
    abel

def euler (F : ℂ → E) (t : ℝ) (z : ℂ) := z • deriv F z + (t:ℂ) • F z

theorem euler_diff (hf : Differentiable ℂ F) (t : ℝ) :
    Differentiable ℂ (euler F t) :=
  (differentiable_id.smul hf.deriv).add (hf.const_smul (t:ℂ))

theorem euler_tay (hf : Differentiable ℂ F) (t : ℝ) (n : ℕ) :
    tay (euler F t) n = ((n:ℂ) + t) • tay F n := by
  unfold tay euler
  rw [iteratedDeriv_fun_add (f := fun z => z • deriv F z) (g := fun z => (t:ℂ) • F z)
    (differentiable_id.smul hf.deriv).contDiff.contDiffAt
    (hf.const_smul (t:ℂ)).contDiff.contDiffAt,
    iteratedDeriv_fun_const_smul hf.contDiff.contDiffAt,euler_step hf,
    zero_smul,zero_add,← add_smul,smul_comm]

end FCI.Hol
