module

public import FCI.Jensen
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Uniform repair of a finite jet table

No compatibility or surjectivity of the interpolation conditions is assumed.
We only lift the image of the evaluation map. Its dimension is independent
of the size of the many-body Hilbert space.
-/

@[expose] public section
noncomputable section
open Module Finset
namespace FCI.Repair

def entire : Submodule ℂ (ℂ → ℂ) where
  carrier := {f | Differentiable ℂ f}
  zero_mem' := differentiable_const _
  add_mem' := fun {_ _} hf hg => Differentiable.add hf hg
  smul_mem' := fun c _ hf => Differentiable.const_smul hf c

theorem diff (f : entire) : Differentiable ℂ f.val := f.property

variable {J : Type}

def table (z : J → ℂ) (k : J → ℕ) : entire →ₗ[ℂ] (J → ℂ) where
  toFun f j := iteratedDeriv (k j) f.val (z j)
  map_add' f g := funext fun _ =>
    iteratedDeriv_add (diff f).contDiff.contDiffAt (diff g).contDiff.contDiffAt
  map_smul' c f := funext fun _ => iteratedDeriv_const_smul (diff f).contDiff.contDiffAt c

theorem table_at (z : J → ℂ) (k : J → ℕ) (f : entire) (j : J) :
    table z k f j = iteratedDeriv (k j) f.val (z j) := rfl

theorem section_exists (T : entire →ₗ[ℂ] (J → ℂ)) :
    ∃ R : (J → ℂ) →ₗ[ℂ] entire, ∀ f, T (R (T f)) = T f := by
  obtain ⟨g,hg⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  obtain ⟨R,hR⟩ := g.exists_extend
  refine ⟨R,fun f => ?_⟩
  have h : R (T f) = g (T.rangeRestrict f) := LinearMap.congr_fun hR (T.rangeRestrict f)
  rw [h]
  exact congrArg Subtype.val (LinearMap.congr_fun hg (T.rangeRestrict f))

variable [Fintype J]

theorem apply_basis (R : (J → ℂ) →ₗ[ℂ] entire) (v : J → ℂ) (w : ℂ) :
    (R v).val w = ∑ j, v j * (R (Pi.basisFun ℂ J j)).val w := by
  have he := congrArg (fun x => (R x).val w) ((Pi.basisFun ℂ J).sum_repr v)
  simpa only [map_sum,map_smul,Pi.basisFun_repr,Submodule.coe_sum,Submodule.coe_smul_of_tower,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using he.symm

theorem bound (R : (J → ℂ) →ₗ[ℂ] entire) {D : Set ℂ} (hd : IsCompact D) :
    ∃ C ≥ (0:ℝ), ∀ (v : J → ℂ) w, w ∈ D →
      ‖(R v).val w‖^2 ≤ C * ∑ j, ‖v j‖^2 := by
  let g := fun w => ∑ j, ‖(R (Pi.basisFun ℂ J j)).val w‖^2
  have hg : Continuous g :=
    continuous_finsetSum _ fun j _ => (diff _).continuous.norm.pow _
  obtain ⟨C,hC⟩ := hd.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max 0 C,le_max_left _ _,fun v w hw => ?_⟩
  rw [apply_basis]
  have hu : g w ≤ max 0 C :=
    (le_abs_self _).trans ((hC w hw).trans (le_max_right _ _))
  have he := norm_sum_le univ (fun j => v j * (R (Pi.basisFun ℂ J j)).val w)
  simp only [norm_mul] at he
  exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans
    ((sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (by rw [mul_comm (max _ _)]; exact mul_le_mul_of_nonneg_left hu (sum_nonneg fun _ _ => sq_nonneg _)))

theorem fix_table (z : J → ℂ) (k : J → ℕ) {D : Set ℂ} (hd : IsCompact D) :
    ∃ C ≥ (0:ℝ), ∀ f : ℂ → ℂ, Differentiable ℂ f →
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
        (∀ j, iteratedDeriv (k j) g (z j) = 0) ∧
        ∀ w ∈ D, ‖f w - g w‖^2 ≤ C * ∑ j, ‖iteratedDeriv (k j) f (z j)‖^2 := by
  let T := table z k
  obtain ⟨R,hR⟩ := section_exists T
  obtain ⟨C,hC,h⟩ := bound R hd
  refine ⟨C,hC,fun f hf => ?_⟩
  let x : entire := ⟨f,hf⟩
  let y := x - R (T x)
  have he : T y = 0 := by rw [show y = x - _ from rfl,map_sub,hR,sub_self]
  refine ⟨y.val,diff _,fun j => congrFun he j,fun w hw => ?_⟩
  change ‖x.val w - (x.val w - (R (T x)).val w)‖^2 ≤ _
  rw [sub_sub_cancel]
  exact h _ w hw

end FCI.Repair
