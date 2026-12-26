module

public import FCI.Spread

/-!
# Polynomial amplification of the weak part of a signed test

The fifth order term makes the loss chargeable to the fourth moment.
At every iteration the map is contractive on the self-adjoint unit ball.
-/

@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace FCI.Signal
open Cooling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {A : Obs E}

def fifth (A : Obs E) := A*((A*A)*(A*A))
def amp (A : Obs E) := (((1/8:ℝ):ℂ)) • ((((9:ℝ):ℂ)) • A - fifth A)

omit [FiniteDimensional ℂ E] in
theorem norm_succ (h : ‖A‖ ≤ 1) (v : E) : ‖A v‖ ≤ ‖v‖ :=
  (A.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) h)

theorem bend (h : star A = A) (v : E) :
    2 * ‖A v‖^2 ≤ ‖v‖^2 + ‖A (A v)‖^2 := by
  have hf := square_val A v
  rw [h,val,mul_apply_eq_comp] at hf
  have he := sq_nonneg ‖v-A (A v)‖
  rw [norm_sub_sq (𝕜 := ℂ)] at he
  change 0 ≤ ‖v‖^2-2*(⟪v,A (A v)⟫_ℂ).re+‖A (A v)‖^2 at he
  linarith only [he,hf]

theorem amp_norm (hs : star A = A) (h : ‖A‖ ≤ 1) : ‖amp A‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hi : (⟪A v,fifth A v⟫_ℂ).re = ‖A (A (A v))‖^2 := by
    simp only [fifth,mul_apply_eq_comp,← symmetric_of_star hs (A v) (A (A (A (A v)))),
      ← symmetric_of_star hs (A (A v)) (A (A (A v)))]
    exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  have hn : ‖fifth A v‖^2 ≤ ‖A (A (A v))‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_succ h _).trans (norm_succ h _)) _
  simp only [amp,smul_apply,sub_apply,norm_smul,mul_pow,norm_sub_sq (𝕜 := ℂ),
    inner_smul_left,Complex.conj_ofReal,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ)<9),abs_of_pos (by norm_num : (0:ℝ)<1/8)]
  change (1/8:ℝ)^2*(9^2*‖A v‖^2 - 2*(((9:ℝ):ℂ)*⟪A v,fifth A v⟫_ℂ).re + ‖fifth A v‖^2) ≤ _
  rw [Complex.re_ofReal_mul]
  linarith only [hn,hi,bend hs v,bend hs (A v),pow_le_pow_left₀ (norm_nonneg _) (norm_succ h v) 2]

theorem amp_value (hs : star A = A) (h : ‖A‖ ≤ 1) (v : E) :
    val A v ≤ 8/9 * val (amp A) v + 1/9 * ‖A (A v)‖^2 := by
  have he : val (fifth A) v = val A (A (A v)) := by
    simp only [val,fifth,mul_apply_eq_comp,← symmetric_of_star hs v (A (A (A (A v)))),
      ← symmetric_of_star hs (A v) (A (A (A v)))]
  rw [amp,val_smul,val_sub,val_smul,he]
  linarith only [(le_abs_self _).trans ((val_bound A (A (A v))).trans
      (mul_le_of_le_one_left (sq_nonneg _) h))]

omit [FiniteDimensional ℂ E] in
theorem amp_vec (h : ‖A‖ ≤ 1) (v : E) : ‖amp A v‖ ≤ 2 * ‖A v‖ := by
  have hn : ‖fifth A v‖ ≤ ‖A v‖ :=
    (norm_succ h _).trans ((norm_succ h _).trans ((norm_succ h _).trans (norm_succ h _)))
  rw [amp,smul_apply,norm_smul,sub_apply,smul_apply]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le ..) (norm_nonneg _)).trans ?_
  rw [norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ)<9),abs_of_pos (by norm_num : (0:ℝ)<1/8)]
  linarith only [hn,norm_nonneg (A v)]

omit [FiniteDimensional ℂ E] in
theorem amp_fourth (h : ‖A‖ ≤ 1) (v : E) :
    ‖amp A (amp A v)‖^2 ≤ 16 * ‖A (A v)‖^2 := by
  have he : A (amp A v) = amp A (A v) := by
    simp only [amp,smul_apply,sub_apply,map_smul,map_sub,fifth,mul_apply_eq_comp]
  have hh := amp_vec h (amp A v)
  rw [he] at hh
  have ht : ‖amp A (amp A v)‖ ≤ 4*‖A (A v)‖ := by linarith only [hh,amp_vec h (A v)]
  exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans_eq (by ring)

def boost (n : ℕ) (A : Obs E) := amp^[n] A

theorem boost_value (hs : star A = A) (h : ‖A‖ ≤ 1) (n : ℕ) (v : E) :
    val A v ≤ (8/9)^n * val (boost n A) v + 16^n * ‖A (A v)‖^2 := by
  induction n generalizing A with
  | zero =>
    simp only [boost,Function.iterate_zero_apply,pow_zero,one_mul]
    exact le_add_of_nonneg_right (sq_nonneg _)
  | succ n ih =>
    have ha : star (amp A) = amp A := by
      simp only [amp,star_smul,star_sub,Complex.star_def,Complex.conj_ofReal,
        fifth,star_mul,hs,mul_assoc]
    have he := ih ha (amp_norm hs h)
    have hu := mul_le_mul_of_nonneg_left (amp_fourth h v) (show (0:ℝ) ≤ 16^n by positivity)
    rw [pow_succ,pow_succ,show boost (n+1) A = boost n (amp A) from Function.iterate_succ_apply ..]
    linarith only [he,hu,amp_value hs h v,sq_nonneg ‖A (A v)‖,mul_le_mul_of_nonneg_right
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 16) (n := n)) (sq_nonneg ‖A (A v)‖)]

end FCI.Signal
