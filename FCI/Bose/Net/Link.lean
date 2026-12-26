module

public import FCI.Bose.Net.Steps

/-!
# First-order matrix elements for the spin hopping correction
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Net

open Box Fock
open Box.Mesh (Central self_test firstCost stepSize readout)

variable {L H : ℕ} {t : Twist} {u : ℂ} {a C : ℝ}

theorem hop_matrix (D : Hopping (Cell L H)) (v w : Space L H) :
    ⟪v,hop D w⟫_ℂ = ∑ i, ∑ j, D i j * ⟪Bose.lower i v,Bose.lower j w⟫_ℂ := by
  simp only [hop,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    inner_sum,inner_smul_right,← lower_inner]

theorem hop_sum (h : EntryStep L H t u a) (f : Orb (Cell L H) → Orb (Cell L H) → ℂ)
    (hf : ∀ i j, ‖f i j‖ ≤ C) :
    ‖∑ i, ∑ j, matrix t u i j * f i j‖ ≤ orbitals L H * (orbitals L H*a)*C := by
  have h₀ (i j) : ‖matrix t u i j * f i j‖ ≤ a*C := by
    rw [norm_mul]
    exact mul_le_mul (h.entry i j) (hf i j) (norm_nonneg _) h.nn
  refine (norm_sum_le ..).trans ((sum_le_sum (fun i _ =>
    (norm_sum_le ..).trans (sum_le_sum fun j _ => h₀ i j))).trans_eq ?_)
  simp only [sum_const,card_univ,nsmul_eq_mul,orbitals,mul_assoc]

theorem hop_norm (h : EntryStep L H t u a) (w : Space L H) :
    ‖hop (matrix t u) w‖ ≤ orbitals L H * (orbitals L H*a)*‖w‖ := by
  have := h.nn
  have := orbitals_nn L H
  let v := hop (matrix t u) w
  apply self_test (by positivity)
  rw [hop_matrix]
  refine (hop_sum h _ (C := ‖v‖*‖w‖) (fun i j => ?_)).trans_eq (by dsimp [v]; ring)
  exact (norm_inner_le_norm ..).trans
    (mul_le_mul (lower_contract _ _) (lower_contract _ _) (norm_nonneg _) (norm_nonneg _))


variable {N : ℕ} {A : EndC L H} {η ε : ℝ}

def CommutesAt (V : Submodule ℂ (Space L H)) (A : EndC L H) (ε : ℝ) :=
  ∀ i j : Orb (Cell L H), ∀ v w : V,
    ‖⟪Bose.lower i (readout V A v).val,Bose.lower j w.val⟫_ℂ -
      ⟪Bose.lower i v.val,Bose.lower j (readout V A w).val⟫_ℂ‖ ≤ ε*‖v.val‖*‖w.val‖

theorem central (h : EntryStep L H t u a) (hc : CommutesAt (ground L H t N) A ε) :
    Central (ground L H t N) A (hop (matrix t u)) (ε*firstCost L H a) := by
  intro v w
  rw [hop_matrix,hop_matrix,← sum_sub_distrib]
  simp only [← sum_sub_distrib,← mul_sub]
  exact (hop_sum h _ (fun i j => hc i j v w)).trans_eq (by unfold firstCost; ring)

variable [NeZero L] [NeZero H] {s : Twist}

theorem link (hm : L*H = 2*N) (h : Sends L H t s u) (ha : EntryStep L H t u a)
    (ht : ‖A‖ ≤ 1) (hs : star A = A)
    (hx : Mesh.CrossTest (ground L H t N) (ground L H s N) A η)
    (hy : Mesh.CrossTest (ground L H s N) (ground L H t N) A η)
    (hc : CommutesAt (ground L H t N) A ε) (he : 0 ≤ ε)
    (hb : stepSize L H N a ≤ 1/4) :
    Carries h N A (2*η + 24*(stepSize L H N a)^2 + 2*ε) := by
  have hn : 1 ≤ (N:ℝ) := by
    have hp := Nat.mul_pos (NeZero.pos L) (NeZero.pos H)
    exact_mod_cast (show 1 ≤ N by omega)
  have hf : 0 ≤ firstCost L H a := mul_nonneg (orbitals_nn L H) ha.rows.nn
  have hj : firstCost L H a ≤ stepSize L H N a := le_mul_of_one_le_left hf hn
  have h' := (short_map hm h ha hb).link ht hs hx hy (central ha hc)
    (mul_nonneg he hf)
    (fun v => (hop_norm ha v).trans (mul_le_mul_of_nonneg_right hj (norm_nonneg v)))
    (fun v => by
      rw [← slideOp_at]
      exact ha.rows.quadratic h (show Dark t N v.val from v.property) (hb.trans (by norm_num)))
  refine ⟨h'.upper,h'.lower,fun v w hv hw => (h'.matrix v w hv hw).trans ?_⟩
  gcongr
  exact mul_le_of_le_one_right he (hj.trans (hb.trans (by norm_num)))


end FCI.Bose.Net
