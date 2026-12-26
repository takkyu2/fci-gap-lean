module

public import FCI.SlideHop

/-!
# Summation over an arbitrary displacement matrix
-/

@[expose] public section
noncomputable section
open Finset
open scoped InnerProductSpace
namespace FCI.Box.Mesh
open Fock

variable {L H : ℕ} {t : Twist} {u : ℂ} {a C : ℝ}

theorem self_test {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (hc : 0 ≤ C)
    {v : E} (h : ‖⟪v,v⟫_ℂ‖ ≤ ‖v‖*C) : ‖v‖ ≤ C := by
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm,pow_two] at h
  rcases (norm_nonneg v).eq_or_lt with hv|hv
  · exact hv.symm.le.trans hc
  exact le_of_mul_le_mul_left h hv

theorem dΓ_matrix (D : Hopping (Cell L H)) (v w : Space L H) :
    ⟪v,dΓ D w⟫_ℂ = ∑ i, ∑ j, D i j * ⟪ann i v,ann j w⟫_ℂ := by
  simp only [dΓ,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    inner_sum,inner_smul_right,← ann_inner]

theorem hop_sum (h : EntryStep L H t u a) (f : Orb (Cell L H) → Orb (Cell L H) → ℂ)
    (hf : ∀ i j, ‖f i j‖ ≤ C) :
    ‖∑ i, ∑ j, slideMatrix t u i j * f i j‖ ≤ orbitals L H * (orbitals L H*a)*C := by
  have h₀ (i j) : ‖slideMatrix t u i j * f i j‖ ≤ a*C := by
    rw [norm_mul]
    exact mul_le_mul (h.entry i j) (hf i j) (norm_nonneg _) h.nn
  refine (norm_sum_le ..).trans ((sum_le_sum (fun i _ =>
    (norm_sum_le ..).trans (sum_le_sum fun j _ => h₀ i j))).trans_eq ?_)
  simp only [sum_const,card_univ,nsmul_eq_mul,orbitals,mul_assoc]

theorem hop_norm (h : EntryStep L H t u a) (w : Space L H) :
    ‖dΓ (slideMatrix t u) w‖ ≤ orbitals L H * (orbitals L H*a)*‖w‖ := by
  have := h.nn
  have := orbitals_nn L H
  let v := dΓ (slideMatrix t u) w
  apply self_test (by positivity)
  rw [dΓ_matrix]
  refine (hop_sum h _ (C := ‖v‖*‖w‖) (fun i j => ?_)).trans_eq (by dsimp [v]; ring)
  exact (norm_inner_le_norm ..).trans
    (mul_le_mul (ann_contract _ _) (ann_contract _ _) (norm_nonneg _) (norm_nonneg _))

def Central (V : Submodule ℂ (Space L H)) (A : EndC L H) (D : Op (Orb (Cell L H))) (δ : ℝ) :=
  ∀ v w : V, ‖⟪(readout V A v).val,D w.val⟫_ℂ - ⟪v.val,D (readout V A w).val⟫_ℂ‖ ≤
    δ*‖v.val‖*‖w.val‖

variable [NeZero L] [NeZero H] {N : ℕ} {x : Cell L H} {A : EndC L H}
    {P : LocalRates} {r c m ε : ℝ}

theorem Shield.central (b : Shield P r C c L H t) (ha : Test x m A)
    (he : Precision P r C m ε) (hm : L*H = 3*N)
    (hl : 30*(P.reach*m) ≤ L) (hh : 30*(P.reach*m) ≤ H) (h : EntryStep L H t u a) :
    Central (ground L H t N) A (dΓ (slideMatrix t u)) (4*ε*(orbitals L H*(orbitals L H*a))) := by
  obtain ⟨E,B,hs,hd,hB,hE⟩ := b.lift ha he N
  have hc (v : ground L H t N) : E v.val ∈ ground L H t N :=
    (hd v).symm ▸ (readout _ A v).property
  intro v w
  rw [← hd,← hd,dΓ_matrix,dΓ_matrix,← sum_sub_distrib]
  simp only [← sum_sub_distrib,← mul_sub]
  exact (hop_sum h _ (fun i j => all_hops hm hl hh
    (one_le_mul_of_one_le_of_one_le P.reach_ge ha.size) hB hE hs hc i j v w)).trans_eq (by ring)

end FCI.Box.Mesh
