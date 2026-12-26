module

public import FCI.Bose.Spin.Bounds

/-!
# Mixed spin row factorizations for the derivative between two twists
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Cooling Screen
open Box.Mesh (Clear readout CrossTest)
variable {L H N n : ℕ} [NeZero L] [NeZero H] {t s : Twist} {x : Cell L H}
    {A B : EndC L H} {r C μ m R ε δ : ℝ}
    {i j : Orb (Cell L H)} {u v w : Space L H}

open Matrix

omit [NeZero L] [NeZero H] in
theorem paired_rows (X Y : Hopping (Cell L H)) (v w : Space L H) :
    ⟪v,hop (Xᴴ*Y) w⟫_ℂ = ∑ i, ⟪Bose.row (X i) v,Bose.row (Y i) w⟫_ℂ := by
  rw [Net.hop_matrix]
  simp only [row_apply, sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right,
    Matrix.mul_apply, conjTranspose_apply, starRingEnd_apply, sum_mul, mul_assoc]
  trans ∑ i, ∑ k, ∑ j, star (X k i) * (Y k j * ⟪Bose.lower i v, Bose.lower j w⟫_ℂ)
  · exact sum_congr rfl fun i _ => sum_comm
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun i _ =>
    sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem factor (hv : Sector N v) (t : Twist) (μ : ℝ) (w : Space L H) :
    ⟪v,hard L H t μ N w⟫_ℂ =
      ∑ i, ⟪Bose.row ((1-plane L H t) i) v,Bose.row (kin L H t i) w⟫_ℂ := by
  have hp := congrArg Matrix.conjTranspose (kin_project (L := L) (H := H) t)
  rw [conjTranspose_mul,(kin_hermitian t).eq,(plane_proj t).symm,conjTranspose_zero] at hp
  rw [← paired_rows,(plane_proj t).compl.symm, Matrix.sub_mul,one_mul,hp,sub_zero]
  rw [← hard_hermitian t μ N,LinearMap.adjoint_inner_right]
  rw [hard,spin_fixed hv,← LinearMap.adjoint_inner_right,hop_adj,(kin_hermitian t).eq]

theorem kin_kills (h : Low (plane L H t) u) (i : Orb (Cell L H)) :
    Bose.row (kin L H t i) u = 0 := by
  have he : kin L H t * (1-plane L H t) = kin L H t := by
    rw [Matrix.mul_sub,mul_one,kin_project,sub_zero]
  rw [← he,row_mul]
  exact sum_eq_zero fun j _ => by rw [h j,smul_zero]

omit [NeZero L] [NeZero H] in
theorem mode_norm {f : Orb (Cell L H) → ℂ} (hc : ∀ j, ‖f j‖ ≤ C)
    (hu : ‖u‖ ≤ 1) : ‖Bose.row f u‖ ≤ orbitals L H*C := by
  rw [row_apply]
  refine (norm_sum_le ..).trans ((sum_le_sum (fun j _ => ?_ : ∀ j ∈ univ,
    ‖f j • Bose.lower j u‖ ≤ C)).trans_eq ?_)
  · rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((lower_contract _ _).trans hu)).trans (hc _)
  · rw [sum_const,card_univ,nsmul_eq_mul,orbitals]

omit [NeZero L] [NeZero H] in
theorem upper_norm (h : Low (plane L H s) v) (hv : ‖v‖ ≤ 1)
    (he : ∀ j, ‖plane L H s i j - plane L H t i j‖ ≤ C) :
    ‖Bose.row ((1-plane L H t) i) v‖ ≤ orbitals L H*C := by
  have hh : Bose.row ((1-plane L H t) i) v = Bose.row (fun j =>
      plane L H s i j - plane L H t i j) v := by
    rw [← sub_zero (Bose.row ((1-plane L H t) i) v),← h i,row_apply,row_apply,row_apply,
      ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [← sub_smul,Matrix.sub_apply,Matrix.sub_apply,sub_sub_sub_cancel_left]
  rw [hh]
  exact mode_norm he hv

end FCI.Bose.Spin
