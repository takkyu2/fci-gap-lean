module

public import FCI.Bose.Short.Tail
public import FCI.Bose.Mode
public import FCI.Bose.Kinetic

/-!
# An extensive form estimate from the sum of occupations of the rotated modes
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Short

open Fock Box Harmonic Matrix _root_.FCI.Frame Berry
variable {L H R N : ℕ} {θ : Twist} {r μ ε δ : ℝ}

section
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
omit [DecidableEq κ] in
theorem rotated (V : Matrix κ ι ℂ) (A : Matrix κ κ ℂ) (ψ : State ι) :
    ⟪ψ, Bose.hop (Vᴴ * A * V) ψ⟫_ℂ =
      ∑ p, ∑ q, A p q * ⟪Bose.row (V p) ψ,Bose.row (V q) ψ⟫_ℂ := by
  simp only [hop_expect,Matrix.mul_apply,conjTranspose_apply,← starRingEnd_apply,
    sum_mul,row_apply,sum_inner,inner_sum,inner_smul_left,inner_smul_right,mul_sum]
  rw [exchange_pairs]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  ring


end

theorem rotated_fold (A : ℝ → ℝ → Two) (t : Twist) (ψ : Space L H) :
    ⟪ψ,Bose.hop (fold L H t A) ψ⟫_ℂ =
    ∑ k : Cell L H, ∑ i : Fin 2, ∑ j : Fin 2, fibre t A k i j *
      ⟪Bose.row ((U L H t)ᴴ (k,i)) ψ,Bose.row ((U L H t)ᴴ (k,j)) ψ⟫_ℂ := by
  have he := rotated (U L H t)ᴴ (blocks (fibre t A)) ψ
  rw [conjTranspose_conjTranspose] at he
  rw [Box.fold,he,Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type,sum_eq_single k]
  · simp [blocks]
  · intro x _ hx
    simp [blocks,Ne.symm hx]
  · simp


variable [NeZero L] [NeZero H]

theorem all_rows (t : Twist) (ψ : Space L H) :
    ∑ k : Cell L H, ∑ i, ‖Bose.row ((U L H t)ᴴ (k,i)) ψ‖^2 ≤
      2*(L:ℝ)*H * ‖ψ‖^2 := by
  have he := count_rows (U L H t)ᴴ ψ
  rw [conjTranspose_conjTranspose,Box.unitary,Fintype.sum_prod_type] at he
  rw [← he]
  have hd := count_rows (1 : Hopping (Cell L H)) ψ
  rw [conjTranspose_one,one_mul] at hd
  rw [hd]
  calc
    _ ≤ ∑ _ : Orb (Cell L H), ‖ψ‖^2 := by
      refine sum_le_sum fun i _ => ?_
      have hx : Bose.row ((1 : Hopping (Cell L H)) i) ψ = Bose.lower i ψ := by
        simp [row_apply,Matrix.one_apply,ite_smul]
      rw [hx]
      exact pow_le_pow_left₀ (norm_nonneg _) (lower_contract i ψ) 2
    _ = _ := by simp only [sum_const,card_univ,Orb,Cell,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_mul,Nat.cast_ofNat]; ring

theorem form_bound {A : ℝ → ℝ → Two}
    (ha : ∀ x y i j, ‖A x y i j‖ ≤ ε) (t : Twist) (ψ : Space L H) :
    ‖⟪ψ,Bose.hop (fold L H t A) ψ⟫_ℂ‖ ≤ 4 * (L:ℝ)*H*ε * ‖ψ‖^2 := by
  have he := (norm_nonneg _).trans (ha 0 0 0 0)
  let V := fun k i => Bose.row ((U L H t)ᴴ (k,i)) ψ
  have hu (k : Cell L H) (i j : Fin 2) :
      ‖fibre t A k i j * ⟪V k i,V k j⟫_ℂ‖ ≤
        ε/2 * (‖V k i‖^2+‖V k j‖^2) := by
    rw [norm_mul]
    refine (mul_le_mul (ha _ _ _ _) (norm_inner_le_norm _ _) (norm_nonneg _) he).trans ?_
    nlinarith only [mul_nonneg he (sq_nonneg (‖V k i‖ - ‖V k j‖))]
  rw [rotated_fold]
  calc
    _ ≤ ∑ k : Cell L H, ∑ i : Fin 2, ∑ j : Fin 2,
          ε/2 * (‖V k i‖^2+‖V k j‖^2) := by
      exact (norm_sum_le _ _).trans (sum_le_sum fun k _ =>
        (norm_sum_le _ _).trans (sum_le_sum fun i _ =>
          (norm_sum_le _ _).trans (sum_le_sum fun j _ => hu k i j)))
    _ = 2*ε * (∑ k : Cell L H, ∑ i, ‖V k i‖^2) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      simp only [Fin.sum_univ_two]
      ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left (all_rows t ψ) (by positivity : 0 ≤ 2*ε)).trans_eq ?_
      ring


end FCI.Bose.Short
