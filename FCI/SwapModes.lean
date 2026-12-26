module

public import FCI.PatchCharge

/-!
# Implementing a one-particle permutation on all charge sectors
-/

@[expose] public section
noncomputable section
open Finset Module
open scoped InnerProductSpace
namespace FCI.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def diffMode (i j : ι) := ann i - ann j
def reflectMode (i j : ι) := miss (diffMode i j) 1

theorem ann_diff (i j k : ι) (v : State ι) :
    ann k (diffMode i j v) = -diffMode i j (ann k v) := by
  rw [diffMode,LinearMap.sub_apply,map_sub,ann_ann k i,ann_ann k j,LinearMap.sub_apply]
  abel

theorem ann_diff_adj (i j k : ι) (v : State ι) :
    ann k (LinearMap.adjoint (diffMode i j) v) =
      (if k=i then v else 0) - (if k=j then v else 0) -
      LinearMap.adjoint (diffMode i j) (ann k v) := by
  rw [diffMode,map_sub,ann_adj,ann_adj,LinearMap.sub_apply,LinearMap.sub_apply,map_sub,
    ← ann_create k i,← ann_create k j]
  abel

theorem diff_sq (i j : ι) (v : State ι) : diffMode i j (diffMode i j v) = 0 := by
  have hh : diffMode i j (diffMode i j v) = -diffMode i j (diffMode i j v) := by
    have e (w : State ι) : diffMode i j w = ann i w - ann j w := rfl
    conv_lhs => rw [e (diffMode i j v),ann_diff,ann_diff]
    conv_rhs => rw [e v,map_sub]
    abel
  have he : (2:ℂ) • diffMode i j (diffMode i j v) = 0 := by
    rw [two_smul,← neg_eq_iff_add_eq_zero]
    exact hh.symm
  exact (smul_eq_zero.mp he).resolve_left (by norm_num)

theorem reflect_at (i j : ι) (v : State ι) :
    reflectMode i j v = v - LinearMap.adjoint (diffMode i j) (diffMode i j v) := by
  simp [reflectMode,miss_at]

theorem reflect_diff {i j : ι} (h : i ≠ j) (v : State ι) :
    diffMode i j (reflectMode i j v) = -diffMode i j v := by
  rw [reflect_at,map_sub]
  have he : ∀ x, diffMode i j x = ann i x - ann j x := fun _ => rfl
  rw [he (LinearMap.adjoint _ _),ann_diff_adj,ann_diff_adj]
  have hh : ann i (diffMode i j v) = ann j (diffMode i j v) :=
    sub_eq_zero.mp (diff_sq i j v)
  simp only [ite_eq_right h,ite_eq_right h.symm,ite_true,hh,sub_zero,zero_sub]
  rw [sub_sub_sub_cancel_right,sub_sub_cancel]

theorem reflect_ann (i j k : ι) (v : State ι) :
    ann k (reflectMode i j v) = reflectMode i j (ann (Equiv.swap i j k) v) := by
  rw [reflect_at,map_sub,ann_diff_adj,Equiv.swap_apply_def]
  have e (w : State ι) : diffMode i j w = ann i w - ann j w := rfl
  by_cases hi : k = i
  · subst k
    by_cases hj : i = j
    · subst j; simp [reflect_at,diffMode]
    rw [ite_eq_left rfl,ite_eq_right hj,ite_eq_left rfl,reflect_at,ann_diff,map_neg]
    have h0 := diff_sq i j v
    have hp : diffMode i j (ann i v) = diffMode i j (ann j v) := by
      rw [← sub_eq_zero,← map_sub,← e,h0]
    rw [hp,e v]
    abel
  rw [ite_eq_right hi,ite_eq_right hi,ann_diff,map_neg,reflect_at]
  by_cases hj : k = j
  · subst k
    rw [ite_eq_left rfl,ite_eq_left rfl]
    have hp : diffMode i j (ann i v) = diffMode i j (ann j v) := by
      rw [← sub_eq_zero,← map_sub,← e,diff_sq]
    rw [hp,e v]
    abel
  rw [ite_eq_right hj,ite_eq_right hj]
  abel

theorem reflect_norm {i j : ι} (h : i ≠ j) (v : State ι) :
    ‖reflectMode i j v‖ = ‖v‖ := by
  have hs : LinearMap.adjoint (reflectMode i j) = reflectMode i j := miss_symm _ _
  have hi : reflectMode i j (reflectMode i j v) = v := by
    rw [reflect_at,reflect_diff h,map_neg,reflect_at]
    abel
  have he := LinearMap.adjoint_inner_right (reflectMode i j) v (reflectMode i j v)
  rw [hs,hi] at he
  have hh := congrArg Complex.re he
  have hn (x : State ι) : (⟪x,x⟫_ℂ).re = ‖x‖^2 :=
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  rw [hn,hn] at hh
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh.symm

theorem implement (σ : Equiv.Perm ι) :
    ∃ T : Op ι, (∀ v, ‖T v‖ = ‖v‖) ∧ ∀ i v, ann i (T v) = T (ann (σ i) v) := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => exact ⟨LinearMap.id,fun _ => rfl,fun _ _ => rfl⟩
  | mul_swap f i j hij ih =>
    obtain ⟨T,ht,ha⟩ := ih
    refine ⟨(reflectMode i j).comp T,fun v => ?_,fun k v => ?_⟩
    · rw [LinearMap.comp_apply,reflect_norm hij,ht]
    · rw [LinearMap.comp_apply,reflect_ann,ha,LinearMap.comp_apply,Equiv.Perm.mul_apply]

end FCI.Fock
