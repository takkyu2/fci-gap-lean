module

public import FCI.GibbsStep

/-!
# Offsetting false signals before choosing a label
-/

@[expose] public section
noncomputable section
open Finset Module Real
open scoped InnerProductSpace
namespace FCI.Signal
open Cooling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {A B C : Obs E}

variable {J : Type} [Fintype J] [Nonempty J] {X : J → Obs E}

/-- Cost of all candidate labels, expressed in the same units as the update. -/
def fee (n : ℕ) (J : Type) [Fintype J] := (2^n-1:ℝ) / Fintype.card J

def reserve (X : J → Obs E) (n : ℕ) := ((fee n J:ℝ):ℂ) • ∑ a, X a

omit [FiniteDimensional ℂ E] [Nonempty J] in
theorem reserve_val (X : J → Obs E) (n : ℕ) (v : E) :
    Cooling.val (reserve X n) v = fee n J * ∑ a, Cooling.val (X a) v := by
  rw [reserve,val_smul]
  simp only [Cooling.val,sum_apply,inner_sum,Complex.re_sum]

omit [FiniteDimensional ℂ E] [Nonempty J] in
theorem reserve_sub (h : Symmetric A) (hx : ∀ a, Effect (X a)) (n : ℕ) :
    Symmetric (A-reserve X n) := by
  intro v w
  change ⟪(A-reserve X n) v,w⟫_ℂ = ⟪v,(A-reserve X n) w⟫_ℂ
  have he : ⟪A v,w⟫_ℂ = ⟪v,A w⟫_ℂ := h v w
  have hf (a) : ⟪X a v,w⟫_ℂ = ⟪v,X a w⟫_ℂ := (hx a).symm v w
  simp only [reserve,sub_apply,smul_apply,sum_apply,inner_sub_left,inner_sub_right,inner_smul_left,
    inner_smul_right,Complex.conj_ofReal,he,inner_sum,sum_inner,hf]

omit [Nonempty J] in
theorem reserve_price (h : Symmetric A) (X : J → Obs E) (n : ℕ) :
    price h (reserve X n) = fee n J * ∑ a, price h (X a) := by
  rw [reserve,price_scale]
  simp only [price,Cooling.val,sum_apply,inner_sum,Complex.re_sum,mul_sum]
  rw [sum_comm]

def bet (X : J → Obs E) (a : J) (n : ℕ) :=
  ((n/3:ℝ):ℂ) • X a - reserve X n

omit [FiniteDimensional ℂ E] [Nonempty J] in
theorem bet_val (X : J → Obs E) (a : J) (n : ℕ) (v : E) :
    Cooling.val (bet X a n) v =
      n/3 * Cooling.val (X a) v - fee n J * ∑ j, Cooling.val (X j) v := by
  rw [bet,val_sub,val_smul,reserve_val]

theorem cheap_label (h : Symmetric A) (hx : ∀ a, Effect (X a)) (n : ℕ) :
    ∃ a, ∃ k : Symmetric (A+bet X a n), part k ≤ part h := by
  have hk := reserve_sub h hx n
  obtain ⟨a,_,ha⟩ := exists_min_image univ (fun b => price hk (X b)) univ_nonempty
  have hg : Fintype.card J * price hk (X a) ≤ ∑ j, price hk (X j) := by
    simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum ha
  have hi : (2^n-1) * price hk (X a) ≤ price hk (reserve X n) := by
    rw [reserve_price,fee]
    have hu : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hg
      (div_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) hu.le))
    rw [← mul_assoc,div_mul_cancel₀ _ hu.ne']
  have he := part_diff hk h
  rw [sub_right_comm,sub_self,zero_sub,← neg_one_smul ℂ (reserve X n),
    show (-1:ℂ) = ((-1:ℝ):ℂ) by norm_num,price_scale] at he
  refine ⟨a,?_⟩
  rw [show A+bet X a n = upgrade (A-reserve X n) (X a) n by unfold upgrade bet; abel]
  exact ⟨(hx a).update hk n,((hx a).iterate hk n).2.trans (by linarith only [hi,he])⟩

end FCI.Signal
