module

public import FCI.Outside

/-!
# Extensive form bounds in the physical Fock space

Rotating the annihilation modes first avoids a second power of the
volume when estimating the effect of the cutoff.
-/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped InnerProductSpace ComplexConjugate

namespace FCI.Fock

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
theorem exchange_pairs (a : ι → ι → κ → κ → ℂ) :
    (∑ i, ∑ j, ∑ q, ∑ p, a i j q p) = ∑ p, ∑ q, ∑ i, ∑ j, a i j q p := by
  let b := fun (x : ι × ι) (y : κ × κ) => a x.1 x.2 y.1 y.2
  have hh : (∑ x, ∑ y, b x y) = ∑ y, ∑ x, b x y := sum_comm
  simp only [Fintype.sum_prod_type,b] at hh
  rw [hh,sum_comm]

omit [DecidableEq κ] in
theorem rotated (V : Matrix κ ι ℂ) (A : Matrix κ κ ℂ) (ψ : State ι) :
    ⟪ψ, dΓ (Vᴴ * A * V) ψ⟫_ℂ =
      ∑ p, ∑ q, A p q * ⟪mode (V p) ψ,mode (V q) ψ⟫_ℂ := by
  simp only [dΓ_expect,Matrix.mul_apply,conjTranspose_apply,← starRingEnd_apply,
    sum_mul,mode_apply,sum_inner,inner_sum,inner_smul_left,inner_smul_right,mul_sum]
  rw [exchange_pairs]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  ring

omit [DecidableEq ι] [Fintype κ] in
theorem unit_weight {V : Matrix κ ι ℂ} (hv : V * Vᴴ = 1) (p : κ) :
    weight (V p) = 1 := by
  apply Complex.ofReal_injective
  have h : (V * Vᴴ) p p = 1 := by rw [hv,Matrix.one_apply_eq]
  simp only [Matrix.mul_apply,conjTranspose_apply,← starRingEnd_apply,Complex.mul_conj,
    Complex.normSq_eq_norm_sq] at h
  simpa only [weight,Complex.ofReal_sum,Complex.ofReal_one] using h

omit [Fintype κ] in
theorem unit_bound {V : Matrix κ ι ℂ} (hv : V * Vᴴ = 1) (p q : κ) (ψ : State ι) :
    ‖⟪mode (V p) ψ,mode (V q) ψ⟫_ℂ‖ ≤ ‖ψ‖^2 := by
  rw [sq]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul (contract _ (unit_weight hv p).le _)
    (contract _ (unit_weight hv q).le _) (norm_nonneg _) (norm_nonneg _))

end FCI.Fock

namespace FCI.Box
open _root_.FCI.Frame Fock

variable {L H : ℕ}

theorem rotated_fold (A : ℝ → ℝ → Two) (t : Twist) (ψ : Space L H) :
    ⟪ψ,dΓ (fold L H t A) ψ⟫_ℂ =
    ∑ k : Cell L H, ∑ i : Fin 2, ∑ j : Fin 2, fibre t A k i j *
      ⟪mode ((U L H t)ᴴ (k,i)) ψ,mode ((U L H t)ᴴ (k,j)) ψ⟫_ℂ := by
  have he := rotated (U L H t)ᴴ (blocks (fibre t A)) ψ
  rw [conjTranspose_conjTranspose] at he
  rw [fold,he,Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type,sum_eq_single k]
  · simp [blocks]
  · intro x _ hx
    simp [blocks,Ne.symm hx]
  · simp

variable [NeZero L] [NeZero H]

theorem fold_bound {A : ℝ → ℝ → Two} {ε : ℝ}
    (ha : ∀ x y i j, ‖A x y i j‖ ≤ ε) (t : Twist) (ψ : Space L H) :
    ‖⟪ψ,dΓ (fold L H t A) ψ⟫_ℂ‖ ≤ 4 * (L:ℝ)*H*ε * ‖ψ‖^2 := by
  have hv : (U L H t)ᴴ * ((U L H t)ᴴ)ᴴ = 1 := by
    rw [conjTranspose_conjTranspose,unitary']
  have hu (k : Cell L H) (i j : Fin 2) :
      ‖fibre t A k i j * ⟪mode ((U L H t)ᴴ (k,i)) ψ,mode ((U L H t)ᴴ (k,j)) ψ⟫_ℂ‖ ≤
        ε * ‖ψ‖^2 := by
    rw [norm_mul]
    exact mul_le_mul (ha _ _ _ _) (unit_bound hv _ _ ψ) (norm_nonneg _)
      ((norm_nonneg _).trans (ha 0 0 0 0))
  rw [rotated_fold]
  calc
    _ ≤ ∑ _ : Cell L H, ∑ _ : Fin 2, ∑ _ : Fin 2, ε * ‖ψ‖^2 := by
      exact (norm_sum_le _ _).trans (sum_le_sum fun k _ =>
        (norm_sum_le _ _).trans (sum_le_sum fun i _ =>
          (norm_sum_le _ _).trans (sum_le_sum fun j _ => hu k i j)))
    _ = _ := by simp [Cell]; ring

end FCI.Box
