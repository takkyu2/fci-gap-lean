module

public import FCI.ClosedMesh

/-!
# Matching the eigenvalues on an edge without a unitary hypothesis
-/

@[expose] public section
noncomputable section
open Finset Matrix
namespace FCI.Box.Mesh
abbrev M₃ := Matrix (Fin 3) (Fin 3) ℂ

variable {T S : M₃}

theorem det_bound {b : ℝ} (h : ∀ σ : Equiv.Perm (Fin 3), (∏ i, ‖T (σ i) i‖) ≤ b) :
    ‖T.det‖ ≤ 6*b := by
  rw [Matrix.det_apply']
  refine (norm_sum_le ..).trans ((sum_le_card_nsmul _ _ b fun σ _ => ?_).trans_eq ?_)
  · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with ha|ha
    · simp only [ha,Units.val_one,Int.cast_one,one_mul,norm_prod]
      exact h σ
    · simp only [ha,Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one,neg_one_mul,norm_neg,norm_prod]
      exact h σ
  · rw [card_univ,Fintype.card_perm,Fintype.card_fin]
    norm_num [Nat.factorial]

theorem det_upper (h : ∀ i j, ‖T i j‖ ≤ 2) : ‖T.det‖ ≤ 48 := by
  rw [show (48:ℝ) = 6*8 by norm_num]
  refine det_bound fun σ => ?_
  rw [Fin.prod_univ_three]
  exact (mul_le_mul (mul_le_mul (h ..) (h ..) (norm_nonneg _) (by norm_num)) (h ..)
    (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem match_edge (ht : ∀ i j, ‖T i j‖ ≤ 2) (hs : ∀ i j, ‖S i j‖ ≤ 2)
    (he : S*T = 1) : ∃ σ : Equiv.Perm (Fin 3), ∀ i, 1/2048 ≤ ‖T (σ i) i‖ := by
  have hd : 1 ≤ 48*‖T.det‖ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (det_upper hs) (norm_nonneg _))
    rw [← norm_mul,← Matrix.det_mul,he,Matrix.det_one,norm_one]
  by_contra! hn
  have hi : ‖T.det‖ ≤ 6*(4*(1/2048)) := by
    refine det_bound fun σ => ?_
    obtain ⟨i,hi⟩ := hn σ
    rw [← prod_erase_mul _ _ (mem_univ i)]
    refine mul_le_mul ?_ hi.le (norm_nonneg _) (by norm_num)
    refine (prod_le_prod₀ (g := fun _ => (2:ℝ)) (fun _ _ => norm_nonneg _) (fun _ _ => ht ..)).trans ?_
    rw [prod_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
    norm_num
  linarith

end FCI.Box.Mesh
