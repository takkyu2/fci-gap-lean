module

public import FCI.Encoding

/-!
# Dimension cost of independent squared signals on a subspace
-/

@[expose] public section
noncomputable section
open Finset Module Real
open scoped InnerProductSpace
namespace FCI.Signal
open Cooling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {A B C : Obs E}

variable {I J : Type} [Fintype J] [Nonempty J] {X : I → J → Obs E} {s : Finset I}
  {W : Submodule ℂ E}

def measure (W : Submodule ℂ E) (A : Obs E) : Obs W :=
  W.orthogonalProjectionOnto.comp ((star A*A).comp W.subtypeL)

theorem measure_inner (A : Obs E) (v w : W) :
    ⟪v,measure W A w⟫_ℂ = ⟪A v.val,A w.val⟫_ℂ := by
  exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left v ((star A*A) w.val)).trans
    (square_inner A v.val w.val)

theorem measure_val (A : Obs E) (v : W) : Cooling.val (measure W A) v = ‖A v.val‖^2 := by
  rw [Cooling.val,measure_inner]
  exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

theorem measure_effect (W : Submodule ℂ E) (ha : ‖A‖ ≤ 1) : Effect (measure W A) := by
  constructor
  · intro v w
    change ⟪measure W A v,w⟫_ℂ = ⟪v,measure W A w⟫_ℂ
    rw [← inner_conj_symm,measure_inner,measure_inner,inner_conj_symm]
  · intro v
    rw [measure_val]
    have hh := measure_inner A (measure W A v) v
    have he := norm_inner_le_norm (𝕜 := ℂ) (A (measure W A v).val) (A v.val)
    rw [← hh,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm] at he
    have hu : ‖A (measure W A v).val‖ ≤ ‖measure W A v‖ := norm_succ ha _
    rcases (norm_nonneg (measure W A v)).eq_or_lt with h|h
    · rw [← h,zero_pow (by decide : 2 ≠ 0)]; exact sq_nonneg _
    have ht := he.trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
    rw [sq] at ht
    exact pow_le_pow_left₀ h.le (le_of_mul_le_mul_left ht h) _

theorem dimension_sq {p S : ℝ} (n : ℕ) (hx : ∀ i ∈ s, ∀ a, ‖X i a‖ ≤ 1)
    (hs : ∀ f : I → J, ∃ v ∈ W, ‖v‖ = 1 ∧
      p ≤ ∑ i ∈ s, ‖X i (f i) v‖^2 ∧ (∑ i ∈ s, ∑ j, ‖X i j v‖^2) ≤ S) :
    exp (n/3 * p - fee n J * S) ≤ finrank ℂ W := by
  refine dimension (X := fun i a => measure W (X i a))
    (fun i hi a => measure_effect W (hx i hi a)) n fun f => ?_
  obtain ⟨v,hv,hn,hp,hS⟩ := hs f
  refine ⟨⟨v,hv⟩,hn,?_⟩
  have hf : 0 ≤ fee n J := div_nonneg
    (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (by positivity)
  simp only [yieldValue,measure_val]
  exact sub_le_sub (mul_le_mul_of_nonneg_left hp (by positivity))
    (mul_le_mul_of_nonneg_left hS hf)

end FCI.Signal
