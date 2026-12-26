module

public import FCI.Angular

/-!
# Homogeneous extraction for translated annihilator products

All coefficients are ordinary Taylor coefficients. In particular
a differentiated one-body line has a factorial in its denominator.
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Hol

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G]

theorem pascal (n : ℕ) (v : ℕ → E) :
    ∑ i ∈ range (n+1), (n.choose i:ℂ) • v (i+1) +
      ∑ i ∈ range (n+1), (n.choose i:ℂ) • v i =
    ∑ i ∈ range (n+2), ((n+1).choose i:ℂ) • v i := by
  rw [sum_range_succ' _ (n+1),sum_range_succ' (fun i => (n.choose i:ℂ) • v i) n,
    ← add_assoc,Nat.choose_zero_right,Nat.choose_zero_right]
  congr 1
  rw [sum_range_succ _ n,sum_range_succ _ n]
  simp only [Nat.choose_self]
  conv_rhs => lhs; arg 2; ext i; rw [Nat.choose_succ_succ,Nat.cast_add,add_smul]
  rw [sum_add_distrib]
  ac_rfl

variable [CompleteSpace E] [CompleteSpace G]

theorem iter_apply {f : ℂ → E →L[ℂ] G} {g : ℂ → E}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (n : ℕ) (z : ℂ) :
    iteratedDeriv n (fun s => f s (g s)) z =
      ∑ i ∈ range (n+1), (n.choose i:ℂ) • (iteratedDeriv i f z) (iteratedDeriv (n-i) g z) := by
  induction n generalizing f g with
  | zero => simp
  | succ n ih =>
    have h : deriv (fun s => f s (g s)) =
        fun s => deriv f s (g s) + f s (deriv g s) :=
      funext fun s => (((hf s).hasDerivAt).clm_apply (hg s).hasDerivAt).deriv
    have ha : Differentiable ℂ (fun s => deriv f s (g s)) := hf.deriv.clm_apply hg
    have hb : Differentiable ℂ (fun s => f s (deriv g s)) := hf.clm_apply hg.deriv
    rw [iteratedDeriv_succ',h,iteratedDeriv_fun_add ha.contDiff.contDiffAt hb.contDiff.contDiffAt,
      ih hf.deriv hg,ih hf hg.deriv,← pascal n
        (fun i => iteratedDeriv i f z (iteratedDeriv (n+1-i) g z))]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      rw [← iteratedDeriv_succ',Nat.add_sub_add_right]
    · refine sum_congr rfl fun i hi => ?_
      rw [← iteratedDeriv_succ',show n+1-i=n-i+1 by have := mem_range.mp hi; omega]

theorem tay_apply {f : ℂ → E →L[ℂ] G} {g : ℂ → E}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (n : ℕ) :
    tay (fun s => f s (g s)) n =
      ∑ i ∈ range (n+1), (tay f i) (tay g (n-i)) := by
  rw [tay,iter_apply hf hg,smul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [tay,tay,smul_apply,map_smul,← mul_smul,← mul_smul,
    Nat.cast_choose ℂ (Nat.le_of_lt_succ (mem_range.mp hi))]
  congr 1
  have fac (r : ℕ) : (r.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  field_simp [fac]

omit [CompleteSpace G] in
theorem tay_map (A : E →L[ℂ] G) {f : ℂ → E} (hf : Differentiable ℂ f)
    (n : ℕ) : tay (fun s => A (f s)) n = A (tay f n) := by
  rw [tay,tay,iter A hf,map_smul]

theorem tay_sum_fin {ι : Type*} {f : ι → ℂ → E} {s : Finset ι}
    (hf : ∀ i ∈ s, Differentiable ℂ (f i)) (n : ℕ) :
    tay (fun z => ∑ i ∈ s, f i z) n = ∑ i ∈ s, tay (f i) n := by
  simp only [tay,iteratedDeriv_fun_sum (f := f) (fun i hi => (hf i hi).contDiff.contDiffAt),
    smul_sum]

theorem tay_const {f : ℂ → E} (hf : Differentiable ℂ f) (a : ℂ)
    (n : ℕ) : tay (fun z => a • f z) n = a • tay f n := by
  rw [tay,tay,iteratedDeriv_fun_const_smul hf.contDiff.contDiffAt,smul_comm]

theorem tay_scale {f : ℂ → E} (hf : Differentiable ℂ f) (a : ℂ)
    (n : ℕ) : tay (fun z => f (a*z)) n = a^n • tay f n := by
  rw [tay,tay,iteratedDeriv_comp_const_smul hf.contDiff]
  simp only [mul_zero,smul_comm (a^n)]

theorem tay_mul {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (n : ℕ) : tay (fun z => f z * g z) n =
      ∑ i ∈ range (n+1), tay f i * tay g (n-i) := by
  rw [tay,iteratedDeriv_fun_mul hf.contDiff.contDiffAt hg.contDiff.contDiffAt,smul_sum]
  refine sum_congr rfl fun i hi => ?_
  simp only [tay,smul_eq_mul,Nat.cast_choose ℂ (Nat.le_of_lt_succ (mem_range.mp hi))]
  have fac (r : ℕ) : (r.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  field_simp [fac]

theorem tay_pow (m n : ℕ) : tay (fun z : ℂ => z^m) n = if n=m then 1 else 0 := by
  rw [tay,iteratedDeriv_pow]
  rcases lt_trichotomy n m with h|rfl|h
  · simp [h.ne,zero_pow (Nat.sub_ne_zero_of_lt h)]
  · simp [Nat.descFactorial_self,smul_eq_mul, show (n.factorial:ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero n]
  · simp [h.ne',Nat.descFactorial_eq_zero_iff_lt.mpr h]

theorem tay_monomial {f : ℂ → ℂ} (hf : Differentiable ℂ f) {k n : ℕ}
    (hk : k ≤ n) : tay (fun z => z^k * f z) n = tay f (n-k) := by
  rw [tay_mul (by fun_prop : Differentiable ℂ (fun z : ℂ => z^k)) hf]
  simp only [tay_pow,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_range,
    ite_eq_left (Nat.lt_succ_of_le hk)]

end FCI.Hol
