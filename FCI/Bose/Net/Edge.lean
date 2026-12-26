module

public import FCI.ClosedMesh

/-!
# Matching a split rank-two spectrum on a nonunitary mesh
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Net

open Box Matrix
abbrev M₂ := Matrix (Fin 2) (Fin 2) ℂ

variable {T S : M₂}

theorem det_bound {b : ℝ} (h : ∀ σ : Equiv.Perm (Fin 2), (∏ i, ‖T (σ i) i‖) ≤ b) :
    ‖T.det‖ ≤ 2*b := by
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
  rw [show (48:ℝ) = 2*24 by norm_num]
  refine det_bound fun σ => ?_
  rw [Fin.prod_univ_two]
  exact (mul_le_mul (h ..) (h ..) (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem match_edge (ht : ∀ i j, ‖T i j‖ ≤ 2) (hs : ∀ i j, ‖S i j‖ ≤ 2)
    (he : S*T = 1) : ∃ σ : Equiv.Perm (Fin 2), ∀ i, 1/2048 ≤ ‖T (σ i) i‖ := by
  have hd : 1 ≤ 48*‖T.det‖ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (det_upper hs) (norm_nonneg _))
    rw [← norm_mul,← Matrix.det_mul,he,Matrix.det_one,norm_one]
  by_contra! hn
  have hi : ‖T.det‖ ≤ 2*(4*(1/2048)) := by
    refine det_bound fun σ => ?_
    obtain ⟨i,hi⟩ := hn σ
    rw [← prod_erase_mul _ _ (mem_univ i)]
    refine mul_le_mul ?_ hi.le (norm_nonneg _) (by norm_num)
    refine (prod_le_prod₀ (g := fun _ => (2:ℝ)) (fun _ _ => norm_nonneg _) (fun _ _ => ht ..)).trans ?_
    rw [prod_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
    norm_num
  linarith

abbrev Levels := Fin 2 → ℝ

structure Edge (x y : Levels) (T : M₂) (ε : ℝ) : Prop where
  norm : ∀ i j, ‖T i j‖ ≤ 2
  inverse : ∃ S : M₂, S*T = 1 ∧ ∀ i j, ‖S i j‖ ≤ 2
  error : ∀ i j, |y i-x j| * ‖T i j‖ ≤ ε

variable {x y : Levels} {T : M₂} {ε : ℝ}

theorem sorted (hx : Antitone x) (hy : Antitone y) (σ : Equiv.Perm (Fin 2))
    (h : ∀ i, x i - y (σ i) ≤ ε) (i : Fin 2) : x i - y i ≤ ε := by
  by_contra! hn
  have hs : (Iic i).image σ ⊆ Iio i := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    apply mem_Iio.mpr
    by_contra! he
    linarith only [hx (mem_Iic.mp hk),hy he,h k,hn]
  have := card_le_card hs
  rw [card_image_of_injective _ σ.injective,Fin.card_Iic,Fin.card_Iio] at this
  omega

theorem Edge.spectrum (h : Edge x y T ε) (hx : Antitone x) (hy : Antitone y) (i : Fin 2) :
    |y i-x i| ≤ 2048*ε := by
  obtain ⟨S,he,hs⟩ := h.inverse
  obtain ⟨σ,hσ⟩ := match_edge h.norm hs he
  have ha (j) : |y (σ j)-x j| ≤ 2048*ε := by
    linarith only [h.error (σ j) j,
      mul_le_mul_of_nonneg_left (hσ j) (abs_nonneg (y (σ j)-x j))]
  rw [abs_le]
  constructor
  · linarith only [sorted hx hy σ (ε := 2048*ε) (fun j => by
      linarith only [(abs_le.mp (ha j)).1]) i]
  exact sorted hy hx σ.symm (fun j => by simpa using (abs_le.mp (ha (σ.symm j))).2) i

def Off (T : M₂) (i : Fin 2) (d : ℝ) :=
  ∀ j ≠ i, ‖T i j‖ ≤ d ∧ ‖T j i‖ ≤ d

variable {A B C D : M₂} {i : Fin 2} {d a b ε : ℝ} {ω : ℂ} {x y : Levels}

theorem skip_line (ha : ∀ j ≠ i, ‖A i j‖ ≤ a) (hb : ∀ j ≠ i, ‖B j i‖ ≤ b) :
    ‖(A*B) i i-A i i*B i i‖ ≤ a*b := by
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
    ‖A i i*B i i-ω*(C i i*D i i)‖ ≤ 2*(d*d) := by
  have hu := skip_line (fun j hj => (ha j hj).1) (fun j hj => (hb j hj).2)
  have hv := skip_line (fun j hj => (hc j hj).1) (fun j hj => (hd j hj).2)
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((A*B) i i) _).trans ?_
  rw [norm_sub_rev (A i i*B i i),he,Matrix.smul_apply,smul_eq_mul,← mul_sub,norm_mul,hw,one_mul]
  rw [he,Matrix.smul_apply,smul_eq_mul] at hu
  linarith only [hu,hv]


end FCI.Bose.Net
