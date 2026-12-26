module

public import FCI.GibbsOverlap

/-!
# Noncommuting exponential estimates by a two-basis calculation
-/

@[expose] public section
noncomputable section
open Finset Module Real
open scoped InnerProductSpace
namespace FCI.Signal
open Cooling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {A B C : Obs E}

theorem exp_edge (x y : ℝ) : exp x - exp y ≤ exp x * (x-y) := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (y-x)) (exp_pos x).le
  rw [← exp_add,show x+(y-x)=y by ring] at h
  linarith only [h]

theorem exp_variance (x y : ℝ) :
    exp x * (x-y) + exp y * (y-x) ≤ exp x * (x-y)^2 + exp y * (y-x)^2 := by
  rcases le_total x y with h|h
  · linarith only [mul_le_mul_of_nonneg_right (exp_edge y x) (sub_nonneg.mpr h),
      mul_nonneg (exp_pos x).le (sq_nonneg (x-y))]
  · linarith only [mul_le_mul_of_nonneg_right (exp_edge x y) (sub_nonneg.mpr h),
      mul_nonneg (exp_pos y).le (sq_nonneg (y-x))]

theorem part_diff (h : Symmetric A) (k : Symmetric C) : part h - part k ≤ price h (A-C) := by
  rw [part_joint h k,part_joint k h,overlap_rev h k,overlap_sub,price_joint h k]
  exact overlap_mono h k exp_edge

theorem price_diff (h : Symmetric A) (k : Symmetric C) :
    price h (A-C) + price k (C-A) ≤ spread h (A-C) + spread k (C-A) := by
  rw [price_joint h k,price_joint k h,overlap_rev h k,overlap_add,
      spread_joint h k,spread_joint k h,overlap_rev h k,overlap_add]
  exact overlap_mono h k exp_variance

structure Effect (B : Obs E) : Prop where
  symm : Symmetric B
  bound : ∀ v, ‖B v‖^2 ≤ Cooling.val B v

omit [FiniteDimensional ℂ E] in
theorem Effect.nn (b : Effect B) (v : E) : 0 ≤ Cooling.val B v :=
  (sq_nonneg _).trans (b.bound v)

theorem Effect.price_nn (b : Effect B) (h : Symmetric A) : 0 ≤ price h B :=
  sum_nonneg fun _ _ => mul_nonneg (exp_pos _).le (b.nn _)

theorem Effect.spread_le (b : Effect B) (h : Symmetric A) :
    spread h B ≤ price h B :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (b.bound _) (exp_pos _).le

theorem price_scale (h : Symmetric A) (t : ℝ) :
    price h ((t:ℂ) • B) = t * price h B := by
  simp only [price,val_smul,mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem spread_scale (h : Symmetric A) (t : ℝ) :
    spread h ((t:ℂ) • B) = t^2 * spread h B := by
  simp only [spread,smul_apply,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

def third (B : Obs E) := ((1/3:ℝ):ℂ) • B

theorem Effect.step (b : Effect B) (h : Symmetric A) (k : Symmetric C)
    (he : C = A + third B) :
    price k B ≤ 2 * price h B ∧ part k ≤ part h + price h B := by
  have hu := part_diff k h
  have hv := price_diff k h
  have hh : C-A = ((1/3:ℝ):ℂ) • B := by rw [he,third,add_sub_cancel_left]
  have hj : A-C = ((-(1/3):ℝ):ℂ) • B := by rw [← neg_sub,hh,Complex.ofReal_neg,neg_smul]
  rw [hh,price_scale] at hu
  rw [hh,hj,price_scale,price_scale,spread_scale,spread_scale] at hv
  have hd := b.spread_le h
  have hc := b.spread_le k
  exact ⟨by linarith only [hd,hc,hv],by linarith only [hd,hc,hv,hu,b.price_nn h]⟩

def upgrade (A B : Obs E) (n : ℕ) := A + ((n/3:ℝ):ℂ) • B

omit [FiniteDimensional ℂ E] in
theorem Effect.update (b : Effect B) (h : Symmetric A) (n : ℕ) :
    Symmetric (upgrade A B n) := by
  intro v w
  change ⟪upgrade A B n v,w⟫_ℂ = ⟪v,upgrade A B n w⟫_ℂ
  have he : ⟪A v,w⟫_ℂ = ⟪v,A w⟫_ℂ := h v w
  have hf : ⟪B v,w⟫_ℂ = ⟪v,B w⟫_ℂ := b.symm v w
  simp only [upgrade,add_apply,smul_apply,inner_add_left,inner_add_right,inner_smul_left,
    inner_smul_right,Complex.conj_ofReal,he,hf]

theorem Effect.iterate (b : Effect B) (h : Symmetric A) (n : ℕ) :
    price (b.update h n) B ≤ 2^n * price h B ∧
    part (b.update h n) ≤ part h + (2^n-1)*price h B := by
  induction n with
  | zero =>
    simp only [upgrade,Nat.cast_zero,zero_div,Complex.ofReal_zero,zero_smul,add_zero,
      pow_zero,one_mul,sub_self,zero_mul,le_refl,and_self]
  | succ n ih =>
    have he : upgrade A B (n+1) = upgrade A B n + third B := by
      rw [upgrade,upgrade,third,Nat.cast_succ,add_div,Complex.ofReal_add,add_smul,add_assoc]
    have hj := b.step (b.update h n) (b.update h (n+1)) he
    rw [pow_succ]
    exact ⟨by linarith only [ih.1,hj.1],by linarith only [ih.1,ih.2,hj.2]⟩

end FCI.Signal
