module

public import FCI.Bose.Net.Core
public import FCI.EdgeCost

/-!
# Short displacements of the two-dimensional physical ground space
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Net

open Box Fock
variable {L H n : ℕ} {t s : Twist} {u : ℂ} {v : Space L H}

open Box.Mesh (CloseMap stepSize)
variable [NeZero L] [NeZero H] {C a : ℝ}

structure EntryStep (L H : ℕ) (t : Twist) (u : ℂ) (a : ℝ) : Prop where
  nn : 0 ≤ a
  entry : ∀ i j : Orb (Cell L H), ‖matrix t u i j‖ ≤ a

omit [NeZero L] [NeZero H] in
theorem EntryStep.rows {a : ℝ} (h : EntryStep L H t u a) :
    RowStep L H t u (orbitals L H*a) := by
  refine ⟨mul_nonneg (orbitals_nn ..) h.nn,fun i v => ?_⟩
  rw [row_apply]
  refine (norm_sum_le ..).trans ((sum_le_card_nsmul _ _ (a*‖v‖) fun j _ => ?_).trans_eq ?_)
  · rw [norm_smul]
    exact mul_le_mul (h.entry _ _) (lower_contract _ _) (norm_nonneg _) h.nn
  · rw [nsmul_eq_mul,card_univ,← mul_assoc]
    rfl

theorem Control.short {k : ℕ} (h : Control C) (hc : 0 ≤ C)
    (hk : 4 ≤ k) (hu : ‖u‖ ≤ 4/k) :
    EntryStep L H t u (C*(8*((L:ℝ)+H)+6)*(4/k)) := by
  have hh : (4:ℝ)/k ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hk)
  exact ⟨by positivity,fun _ _ => (h.matrix (hu.trans hh) _ _).trans
    (mul_le_mul_of_nonneg_left hu (by positivity))⟩


theorem dx_size (L H k : ℕ) [NeZero L] [NeZero H] [NeZero k] :
    ‖dx L H k‖ ≤ 4/k := by
  change ‖(2:ℂ) * Mesh.dx (2*L) H k‖ ≤ _
  rw [norm_mul,Complex.norm_ofNat]
  exact (mul_le_mul_of_nonneg_left (Mesh.dx_size (2*L) H k) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring)

theorem dy_size (L H k : ℕ) [NeZero L] [NeZero H] [NeZero k] :
    ‖dy L H k‖ ≤ 4/k := by
  change ‖(2:ℂ) * Mesh.dy (2*L) H k‖ ≤ _
  rw [norm_mul,Complex.norm_ofNat]
  exact (mul_le_mul_of_nonneg_left (Mesh.dy_size (2*L) H k) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring)

variable {N : ℕ}

theorem short_map (hm : L*H = 2*N) (h : Sends L H t s u) (ha : EntryStep L H t u a)
    (hb : stepSize L H N a ≤ 1/4) : CloseMap (advance h N) (stepSize L H N a) := by
  have ht := mul_nonneg (orbitals_nn L H) ha.rows.nn
  refine ⟨mul_nonneg (Nat.cast_nonneg _) ht,hb,(ground_two hm _).trans
    (ground_two hm _).symm,fun v => ?_⟩
  rw [← slideOp_at]
  exact ha.rows.linear h (show Dark t N v.val from v.property)
    (hb.trans (by norm_num))


end FCI.Bose.Net
