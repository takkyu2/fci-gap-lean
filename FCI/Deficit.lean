module

public import FCI.CompactForm

/-!
# The positive part of the missing charge on the full physical space
-/

@[expose] public section
noncomputable section
open Finset
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Fock
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem deficit_nonneg (N : ℕ) (ψ : State ι) : 0 ≤ deficit N ψ :=
  sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

theorem deficit_cont (N : ℕ) : Continuous (deficit (ι := ι) N) := by
  apply continuous_finsetSum
  intro s _
  exact continuous_const.mul ((observe s).continuous.norm.pow 2)

theorem deficit_smul (N : ℕ) (a : ℂ) (ψ : State ι) :
    deficit N (a • ψ) = ‖a‖^2*deficit N ψ := by
  simp only [deficit, PiLp.smul_apply, norm_smul, mul_pow, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem deficit_zero {N : ℕ} {ψ : State ι} : deficit N ψ = 0 ↔ AtLeast N ψ := by
  unfold deficit
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))]
  simp only [mem_univ, forall_true_left, mul_eq_zero, Nat.cast_eq_zero,
    Nat.sub_eq_zero_iff_le, pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0), norm_eq_zero]
  exact ⟨fun h s hs => (h s).resolve_right hs, fun h s => or_iff_not_imp_right.mpr (h s)⟩

theorem deficit_add {N : ℕ} {φ : State ι} (h : AtLeast N φ) (ψ : State ι) :
    deficit N (φ+ψ) = deficit N ψ := by
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : φ s = 0
  · simp [hs]
  · simp [Nat.sub_eq_zero_of_le (h s hs)]

theorem Sector.deficit_eq {n : ℕ} {ψ : State ι} (h : Sector n ψ) (N : ℕ) :
    deficit N ψ = ((N-n:ℕ):ℝ) * ‖ψ‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2, mul_sum, deficit]
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : ψ s = 0
  · simp [hs]
  · rw [h s hs]

theorem energy_smul (A : Op ι) (a : ℂ) (ψ : State ι) :
    energy A (a • ψ) = ‖a‖^2 * energy A ψ := by
  rw [energy, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul, energy]

theorem energy_cont (A : Op ι) : Continuous (energy A) :=
  Complex.continuous_re.comp (continuous_id.inner (𝕜 := ℂ) A.continuous_of_finiteDimensional)

theorem energy_add {A : Op ι} (ha : LinearMap.adjoint A = A)
    {φ : State ι} (h : A φ = 0) (ψ : State ι) : energy A (φ+ψ) = energy A ψ := by
  have hh : ⟪φ,A ψ⟫_ℂ = 0 := by
    rw [← LinearMap.adjoint_inner_left, ha, h, inner_zero_left]
  rw [energy, map_add, h, zero_add, inner_add_left, hh, zero_add, energy]

def denseSubspace (N : ℕ) : Submodule ℂ (State ι) where
  carrier := {ψ | AtLeast N ψ}
  add_mem' := by
    intro ψ φ h k s hs
    by_cases hv : ψ s = 0
    · exact k s (by simpa [hv] using hs)
    · exact h s hv
  zero_mem' := fun s hs => False.elim (hs rfl)
  smul_mem' := by
    intro a ψ h s hs
    apply h s
    intro hv
    exact hs (by simp [hv])

end FCI.Fock
