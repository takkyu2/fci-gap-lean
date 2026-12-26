module

public import FCI.EdgeSpectrum

/-!
# A putative isolated level and the second-order error on a face
-/

@[expose] public section
noncomputable section
open Finset Matrix
namespace FCI.Box.Mesh

def Off (T : M₃) (i : Fin 3) (d : ℝ) :=
  ∀ j ≠ i, ‖T i j‖ ≤ d ∧ ‖T j i‖ ≤ d

variable {A B C D : M₃} {i : Fin 3} {d a b ε : ℝ} {ω : ℂ} {x y : Levels}

theorem skip_line (ha : ∀ j ≠ i, ‖A i j‖ ≤ a) (hb : ∀ j ≠ i, ‖B j i‖ ≤ b) :
    ‖(A*B) i i-A i i*B i i‖ ≤ 2*(a*b) := by
  rw [Matrix.mul_apply,← sum_erase_eq_sub (mem_univ i)]
  refine (norm_sum_le ..).trans ((sum_le_card_nsmul _ _ (a*b) fun j hj => ?_).trans_eq ?_)
  · have hn := (mem_erase.mp hj).1
    rw [norm_mul]
    exact mul_le_mul (ha j hn) (hb j hn) (norm_nonneg _) ((norm_nonneg _).trans (ha j hn))
  · rw [nsmul_eq_mul,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
    norm_num

theorem Edge.diagonal (h : Edge x y A ε) (ha : Off A i d) (hd : d ≤ 1/8) : 1/4 ≤ ‖A i i‖ := by
  obtain ⟨S,he,hs⟩ := h.inverse
  have hi := skip_line (fun j _ => hs i j) (fun j hj => (ha j hj).2)
  rw [he,Matrix.one_apply_eq] at hi
  have hh := norm_le_norm_sub_add (1:ℂ) (S i i*A i i)
  rw [norm_one,norm_mul] at hh
  linarith only [hh,hi,hd,mul_le_mul_of_nonneg_right (hs i i) (norm_nonneg (A i i))]

theorem face (ha : Off A i d) (hb : Off B i d) (hc : Off C i d) (hd : Off D i d)
    (hw : ‖ω‖ = 1) (he : A*B = ω • (C*D)) :
    ‖A i i*B i i-ω*(C i i*D i i)‖ ≤ 4*(d*d) := by
  have hu := skip_line (fun j hj => (ha j hj).1) (fun j hj => (hb j hj).2)
  have hv := skip_line (fun j hj => (hc j hj).1) (fun j hj => (hd j hj).2)
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((A*B) i i) _).trans ?_
  rw [norm_sub_rev (A i i*B i i),he,Matrix.smul_apply,smul_eq_mul,← mul_sub,norm_mul,hw,one_mul]
  rw [he,Matrix.smul_apply,smul_eq_mul] at hu
  linarith only [hu,hv]

end FCI.Box.Mesh
