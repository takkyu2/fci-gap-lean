module

public import FCI.TaylorRules
public import FCI.CenterMass

/-!
# Diagonal coefficient of a polarized center-of-mass factor
-/

@[expose] public section
noncomputable section
open Finset
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Hol

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem fac_ne (n : ℕ) : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n

theorem tay_inner {f : ℂ → E} (hf : Differentiable ℂ f) (v : E) (n : ℕ) :
    tay (fun z => ⟪v,f z⟫_ℂ) n = ⟪v,tay f n⟫_ℂ :=
  tay_map (innerSL ℂ v) hf n

theorem exp_right {f g : ℂ → E} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (v w : E) {c : ℂ} (h : ∀ z, ⟪v,f z⟫_ℂ = Complex.exp (c*z) * ⟪w,g z⟫_ℂ) (n : ℕ) :
    ⟪v,tay f n⟫_ℂ = ∑ i ∈ range (n+1),
      (c^(n-i) / ((n-i).factorial:ℂ)) * ⟪w,tay g i⟫_ℂ := by
  have hd : Differentiable ℂ (fun z => ⟪w,g z⟫_ℂ) := (innerSL ℂ w).differentiable.comp hg
  rw [← tay_inner hf,funext h]
  simp_rw [mul_comm (Complex.exp _)]
  rw [tay_mul hd (by fun_prop : Differentiable ℂ (fun z => Complex.exp (c*z)))]
  refine sum_congr rfl fun i hi => ?_
  rw [tay_inner hg,tay,tay,JetSeries.exp_linear,smul_eq_mul,div_eq_mul_inv]
  ring

theorem diagonal_tay {P Q F G : ℂ → E} (hp : Differentiable ℂ P)
    (hq : Differentiable ℂ Q) (hf : Differentiable ℂ F) (hg : Differentiable ℂ G)
    (c : ℂ) (h : ∀ x y, ⟪P x,Q y⟫_ℂ =
      Complex.exp (c*conj x*y) * ⟪F x,G y⟫_ℂ) (n : ℕ) :
    ⟪tay P n,tay Q n⟫_ℂ = ∑ i ∈ range (n+1),
      c^(n-i) / ((n-i).factorial:ℂ) * ⟪tay F i,tay G i⟫_ℂ := by
  let b (i : ℕ) := conj c ^ (n-i) / ((n-i).factorial:ℂ)
  let f (i : ℕ) (x : ℂ) := ⟪tay G i,F x⟫_ℂ
  have hd (i : ℕ) : Differentiable ℂ (f i) :=
    (innerSL ℂ (tay G i)).differentiable.comp hf
  have hh (x : ℂ) : ⟪tay Q n,P x⟫_ℂ =
      ∑ i ∈ range (n+1), b i • (x^(n-i) * f i x) := by
    rw [← inner_conj_symm,exp_right hq hg (P x) (F x) (h x),map_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [map_mul,map_div₀,map_pow,starRingEnd_self_apply,map_natCast,inner_conj_symm,
      b,f,mul_pow,smul_eq_mul]
    ring
  rw [← inner_conj_symm,← tay_inner hp,funext hh,
    tay_sum_fin (f := fun i x => b i • (x^(n-i) * f i x))
      (fun i _ => ((differentiable_id.pow (n-i)).mul (hd i)).const_smul (b i)),map_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [tay_const (f := fun x => x^(n-i)*f i x) ((differentiable_id.pow (n-i)).mul (hd i)),tay_monomial (hd i) (Nat.sub_le _ _),
    Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp hi))]
  unfold f b
  rw [tay_inner hf,smul_eq_mul,map_mul,map_div₀,map_pow,starRingEnd_self_apply,map_natCast,
    inner_conj_symm]

omit [CompleteSpace E] in
theorem tay_fixed (w : E) (n : ℕ) : tay (fun _ => w) n = if n=0 then w else 0 := by
  cases n <;> simp [tay,iteratedDeriv_succ']

theorem fixed_diag {P : ℂ → E} (hp : Differentiable ℂ P) (c : ℝ)
    (h : ∀ x y, ⟪P x,P y⟫_ℂ =
      Complex.exp (c*conj x*y) * ⟪P 0,P 0⟫_ℂ) (n : ℕ) :
    ‖tay P n‖^2 = c^n / n.factorial * ‖P 0‖^2 := by
  have hd := diagonal_tay hp hp (differentiable_const (P 0)) (differentiable_const (P 0))
    c h n
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos n))] at hd
  · simp only [tay_fixed,ite_true,Nat.sub_zero,inner_self_eq_norm_sq_to_K] at hd
    apply Complex.ofReal_injective
    push_cast
    exact hd
  · intro i _ hi
    simp [tay_fixed,hi]

end FCI.Hol
