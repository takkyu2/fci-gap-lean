module

public import FCI.JetSeries

/-!
# Majorants for the two complex increments of a coherent image

The second increment is the conjugate local coordinate. Thus both
variables below can be differentiated over the complex numbers.
-/

@[expose] public section
noncomputable section
open Real Metric
open scoped ComplexConjugate
namespace FCI.JetSeries

def kernelTerm (c r u s : ℂ) :=
  c * Complex.exp (-r*u) * Complex.exp ((u+conj r)*s)

def coefficient (r : ℂ) (n : ℕ) (u : ℂ) := Complex.exp (-r*u) * (u+conj r)^n

def imageCoeff (r : ℂ) (n k : ℕ) := iteratedDeriv k (coefficient r n) 0

theorem term_diff (c r u : ℂ) : Differentiable ℂ (kernelTerm c r u) := by
  unfold kernelTerm; fun_prop

theorem coeff_diff (r : ℂ) (n : ℕ) : Differentiable ℂ (coefficient r n) := by
  unfold coefficient; fun_prop

theorem term_iter (c r u : ℂ) (n : ℕ) :
    iteratedDeriv n (kernelTerm c r u) 0 = c * coefficient r n u := by
  unfold kernelTerm coefficient
  rw [iteratedDeriv_const_mul _ (by fun_prop),exp_linear,mul_assoc]

theorem coeff_zero (n k : ℕ) :
    imageCoeff 0 n k = if n=k then n.factorial else 0 := by
  have h : coefficient 0 n = fun z => z^n := by funext z; simp [coefficient]
  rw [imageCoeff,h,iteratedDeriv_pow]
  rcases lt_trichotomy n k with h'|rfl|h'
  · rw [ite_eq_right h'.ne,Nat.descFactorial_eq_zero_iff_lt.mpr h',Nat.cast_zero,zero_mul]
  · simp [Nat.descFactorial_self]
  · simp [h'.ne',zero_pow (Nat.sub_ne_zero_of_lt h')]

theorem coeff_base (r : ℂ) (n : ℕ) : imageCoeff r n 0 = (conj r)^n := by
  simp [imageCoeff,coefficient]

theorem coeff_01 (r : ℂ) : imageCoeff r 0 1 = -r := by
  have h : coefficient r 0 = fun z => Complex.exp (-r*z) := by funext z; simp [coefficient]
  rw [imageCoeff,h,exp_linear,pow_one]

theorem coeff_11 (r : ℂ) : imageCoeff r 1 1 = 1-((‖r‖^2:ℝ):ℂ) := by
  have h := ((((hasDerivAt_id' (0:ℂ)).const_mul (-r)).cexp).mul
    ((hasDerivAt_id' (0:ℂ)).add_const (conj r))).deriv
  have e : coefficient r 1 = (fun u => Complex.exp (-r*u)) * (fun u => u+conj r) := by
    funext u; simp [coefficient]
  rw [imageCoeff,iteratedDeriv_one,e,h]
  simp only [mul_zero,Complex.exp_zero,one_mul,mul_one,zero_add,neg_mul,Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  ring

def price (R S : ℝ) := exp ((R+S)^2+R*S)

theorem bound_term {c r s u : ℂ} (hc : ‖c‖ = exp (-‖r‖^2/2))
    {S : ℝ} (hs : ‖s‖ ≤ S) :
    ‖kernelTerm c r u s‖ ≤ price ‖u‖ S * exp (-‖r‖^2/4) := by
  have h : ‖u+conj r‖ ≤ ‖u‖+‖r‖ := by simpa using norm_add_le u (conj r)
  have h' := mul_le_mul h hs (norm_nonneg _) (by positivity)
  rw [kernelTerm,norm_mul,norm_mul,hc,price]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (Complex.norm_exp_le_exp_norm _) (exp_pos _).le)
    (Complex.norm_exp_le_exp_norm _) (norm_nonneg _) (by positivity)).trans
  rw [norm_mul,norm_neg,norm_mul,← exp_add,← exp_add,← exp_add,exp_le_exp]
  linarith only [h',sq_nonneg (‖r‖/2-(‖u‖+S))]

theorem bound_coeff {c r u : ℂ} (hc : ‖c‖ = exp (-‖r‖^2/2))
    {R : ℝ} (hu : ‖u‖ ≤ R) (n : ℕ) :
    ‖c * coefficient r n u‖ ≤ price R n * exp (-‖r‖^2/4) := by
  have h : ‖u+conj r‖ ≤ exp (R+‖r‖) := calc
    _ ≤ ‖u‖ + ‖r‖ := by simpa using norm_add_le u (conj r)
    _ ≤ R + ‖r‖ + 1 := by linarith
    _ ≤ _ := add_one_le_exp _
  rw [coefficient,norm_mul,norm_mul,norm_pow,hc,price]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul (Complex.norm_exp_le_exp_norm _)
    (pow_le_pow_left₀ (norm_nonneg _) h n) (by positivity) (by positivity)) (exp_pos _).le).trans
  rw [norm_mul,norm_neg,← exp_nat_mul,← exp_add,← exp_add,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hu (norm_nonneg r),sq_nonneg (‖r‖/2-(R+n))]

theorem bound_image {c r : ℂ} (hc : ‖c‖ = exp (-‖r‖^2/2)) (n k : ℕ) :
    ‖c * imageCoeff r n k‖ ≤ k.factorial * price 1 n * exp (-‖r‖^2/4) := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k zero_lt_one
    ((coeff_diff r n).const_mul c).diffContOnCl
    (fun u hu => bound_coeff hc (mem_sphere_zero_iff_norm.mp hu).le n)
  rw [iteratedDeriv_const_mul _ (coeff_diff r n).contDiff.contDiffAt,one_pow,div_one,
    ← mul_assoc] at h
  exact h

end FCI.JetSeries
