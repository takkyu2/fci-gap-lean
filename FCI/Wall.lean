module

public import FCI.Crossing

/-!
# An averaged exchange boundary of order R²/n
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Box.Envelope
open Grid

variable {L H n : ℕ} [NeZero L] [NeZero H] (P : Envelope)
    {S F : Finset (Cell L H)} {c : ℂ} {U : Finset ℂ}

theorem wall_sum (hs : S ⊆ F) :
    (∑ x, P.wall x S) = 4 * ∑ p ∈ F, ∑ q,
      if p ∈ S ∧ q ∉ S then decay P.r p q else 0 := by
  have ht (x : Cell L H) (S : Finset (Cell L H)) :
      P.tail x x S = 2 * ∑ y ∈ S, decay P.r x y := by
    rw [tail,mul_sum]
    exact sum_congr rfl fun y _ => (two_mul _).symm
  have he (p : Cell L H) : (∑ q, if p ∈ S ∧ q ∉ S then decay P.r p q else 0) =
      if p ∈ S then ∑ q ∈ Sᶜ, decay P.r p q else 0 := by
    by_cases hp : p ∈ S
    · simp only [hp,true_and,ite_true,← sum_filter]
      rw [show univ.filter (· ∉ S) = Sᶜ by ext; simp]
    · simp [hp]
  have hi : F.filter (· ∈ S) = S := by ext; rw [mem_filter]; exact and_iff_right_of_imp (@hs _)
  have hm : ∑ q ∈ Sᶜ, ∑ p ∈ S, decay P.r q p = ∑ p ∈ S, ∑ q ∈ Sᶜ, decay P.r p q := by
    rw [sum_comm]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by rw [decay,sep_symm,decay]
  simp_rw [he]
  rw [← sum_filter,hi,← sum_add_sum_compl S (fun x => P.wall x S)]
  have ha : ∑ x ∈ S, P.wall x S = 2 * ∑ x ∈ S, ∑ y ∈ Sᶜ, decay P.r x y := by
    rw [mul_sum]
    exact sum_congr rfl fun x hx => by simp only [wall,hx,ite_true,ht]
  have hb : ∑ x ∈ Sᶜ, P.wall x S = 2 * ∑ x ∈ Sᶜ, ∑ y ∈ S, decay P.r x y := by
    rw [mul_sum]
    exact sum_congr rfl fun x hx => by simp only [wall,mem_compl.mp hx,ite_false,ht]
  rw [ha,hb,hm]
  ring

def edgeCost := (1+2/P.r) * volumeSum (P.r/2)
def wallCost := 4 * (49 * P.edgeCost)

theorem edge_nn : 0 ≤ P.edgeCost :=
  mul_nonneg (add_nonneg zero_le_one (div_nonneg (by norm_num) P.pos.le)) (volumeSum_pos _)

theorem wall_nn : 0 ≤ P.wallCost :=
  mul_nonneg (by norm_num) (mul_nonneg (by norm_num) P.edge_nn)

theorem edge (p q : Cell L H) :
    (1+sep p q)*decay P.r p q ≤ (1+2/P.r)*decay (P.r/2) p q := by
  have he : 1+sep p q ≤ (1+2/P.r)*exp (P.r/2*sep p q) := by
    have hp := P.pos
    have hs := sep_nn p q
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity))
    field_simp
    nlinarith [mul_nonneg (sq_nonneg P.r) hs]
  apply (mul_le_mul_of_nonneg_right he (decay_pos _ _ _).le).trans
  rw [mul_assoc,decay,decay,← exp_add,show P.r/2*sep p q + -P.r*sep p q = -(P.r/2)*sep p q by ring]

theorem total_edge (hn : 0 < n) (u p : Cell L H) (c : ℂ) :
    ∑ j ∈ shells n, Grid.factor j * ∑ q,
      (if p ∈ patch c (land u) j ∧ q ∉ patch c (land u) j then decay P.r p q else 0)
    ≤ P.edgeCost * (n:ℝ)⁻¹ := by
  simp only [mul_sum]
  rw [sum_comm,edgeCost]
  have hr := P.pos
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (decay_sum (show 0 < P.r/2 by positivity) p) (by positivity)) (by positivity))
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun q _ => ?_
  simp only [mul_ite,mul_zero,← sum_filter,← sum_mul]
  apply (mul_le_mul_of_nonneg_right (crossing_cost hn u p q c) (decay_pos ..).le).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (P.edge p q) (by positivity)

theorem averaged_wall (hn : Large U n) (hc : c ∈ U) (u : Cell L H) :
    ∑ j ∈ shells n, Grid.factor j * ∑ x, P.wall x (patch c (land u) j) ≤
      P.wallCost * (radius n)^2 * (n:ℝ)⁻¹ := by
  have he : ∑ j ∈ shells n, Grid.factor j * ∑ x, P.wall x (patch c (land u) j) =
      4 * ∑ p ∈ fullDisk u c n, ∑ j ∈ shells n, Grid.factor j * ∑ q,
        (if p ∈ patch c (land u) j ∧ q ∉ patch c (land u) j then decay P.r p q else 0) := by
    rw [sum_comm (s := fullDisk u c n),mul_sum]
    exact sum_congr rfl fun j hj => by
      rw [P.wall_sum (patch_sub u c hj),mul_left_comm]
      simp only [mul_sum]
  rw [he]
  have ht := sum_le_card_nsmul (fullDisk u c n) _ _ fun p _ =>
    P.total_edge (show 0 < n by have := hn.floor; omega) u p c
  rw [nsmul_eq_mul] at ht
  apply (mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_right (hn.full hc u)
    (mul_nonneg P.edge_nn (by positivity)))) (by norm_num : (0:ℝ) ≤ 4)).trans
  unfold wallCost
  exact le_of_eq (by ring)

end FCI.Box.Envelope
